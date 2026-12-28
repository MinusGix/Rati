/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MixedStability
import RatiSLT.PosteriorCut
import RatiSLT.SignalRecords

/-! # Sharp tradeoffs for the signal and the underlying reward

At a fixed retained share b of non-null mass, the least retained
signal share tends to b^(p+1). For the reward the curve is its
mixture with b, with weight given by the missed fraction of risk.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem signal_lorenz (hp : 0 ≤ p) (hpq : p ≤ q) :
    PowerLorenz P atTop (signalReport D Y R S p) (signalReport D Y R S q)
      (scorePosition D Y (atomSize D (adjustedAtom D R S))) ((p + 1) / 2) ((q + 1) / 2) := by
  refine ⟨?_, signal_score_law hx hd ht h hs hp,
    signal_score_law hx hd ht h hs (hp.trans hpq)⟩
  have hm := (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable
  filter_upwards [original_pos h hs, hs, (h.window ht).basic] with n hr hi hn
  refine ⟨signal_weight (hx n) hr.le hi hp, signal_weight (hx n) hr.le hi (hp.trans hpq), hm n,
    fun ω ω' he => ?_⟩
  rcases hpq.eq_or_lt with heq | hl
  · rw [heq]
  apply (ranked_signal (hx n) hr.le hi hp hl).ordered.ordered
  unfold scorePosition statistic tilt at he
  rw [div_le_div_iff_of_pos_right (mul_pos zero_lt_two (Real.log_pos hn.1)), sq_le_sq,
    abs_div, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr (root_pos _).ne')] at he
  exact he

theorem mixed_lorenz (hp : 0 < p) :
    MixedLorenz P atTop (signalReport D Y R S 0) (signalReport D Y R S p)
      (fullReport D Y R S p) (scorePosition D Y (atomSize D (adjustedAtom D R S)))
      (1 / 2) ((p + 1) / 2) (signalGap P D Y R S p) := by
  refine ⟨by simpa only [zero_add] using signal_lorenz hx hd ht h hs le_rfl hp.le,
    ?_, fun he => signal_reward_link hx hd ht h hs hp he⟩
  filter_upwards [original_pos h hs, hs] with n hr hi
  exact signal_gap_mem (hx n) hr.le hi hp.le

theorem reward_bounds (hp : 0 < p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      let b := weightedMean P u (signalReport D Y R S 0 n)
      let a := weightedMean P u (fullReport D Y R S p n)
      let z := signalGap P D Y R S p n
      mixedPower (p + 1) z b - ε ≤ a ∧ a ≤ 1 - mixedPower (p + 1) z (1 - b) + ε := by
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), div_one] using
    (mixed_lorenz hx hd ht h hs hp).bounds he

theorem reward_attainable (hp : 0 < p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ Icc (0 : ℝ) 1,
      let z := signalGap P D Y R S p n
      ∀ a ∈ Icc (mixedPower (p + 1) z b) (1 - mixedPower (p + 1) z (1 - b)),
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧
          let G := scorePosition D Y (atomSize D (adjustedAtom D R S)) n ⁻¹' Ioc x y
          |massShare P (signalReport D Y R S 0 n) G - b| < ε ∧
          |massShare P (fullReport D Y R S p n) G - a| < ε := by
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), div_one] using
    (mixed_lorenz hx hd ht h hs hp).attainable he

theorem reward_optimal_iff (hp : 0 < p) {B : ℕ → ℝ} (hb : ∀ᶠ n in atTop, B n ∈ Icc (0 : ℝ) 1)
    {U : ℕ → Ω → ℝ} (hu : ∀ᶠ n in atTop, Retention (U n))
    (hf : Tendsto (fun n => weightedMean P (U n) (signalReport D Y R S 0 n) - B n)
      atTop (𝓝 0)) :
    Tendsto (fun n => weightedMean P (U n) (fullReport D Y R S p n) -
      mixedPower (p + 1) (signalGap P D Y R S p n) (B n)) atTop (𝓝 0) ↔
    Tendsto (fun n => (1 - signalGap P D Y R S p n) * weightedMean P
      (fun ω => |U n ω - belowScore (scorePosition D Y (atomSize D (adjustedAtom D R S)) n)
        (B n ^ 2) ω|) (signalReport D Y R S 0 n)) atTop (𝓝 0) := by
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), div_one,
    inv_div, Real.rpow_two] using
    (mixed_lorenz hx hd ht h hs hp).optimal_iff hb hu hf (by linarith)

end Rati.SLT.DiscountProbe.Local
