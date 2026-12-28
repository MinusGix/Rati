/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LorenzTV
import RatiSLT.SignalLorenz

/-! # How well can a rule separate reward risk from signal risk?

The missed fraction splits the total variation between the non-null
and signal-weighted laws into two parts. The split is valid without
convergence of the latent odds.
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

theorem record_variations (hp : 0 < p) :
    let B := signalReport D Y R S 0
    let G := signalReport D Y R S p
    let A := fullReport D Y R S p
    let z := signalGap P D Y R S p
    Tendsto (fun n => reportTV P (B n) (G n)) atTop (𝓝 (powerTV (p + 1))) ∧
    Tendsto (fun n => reportTV P (B n) (A n) - (1 - z n) * powerTV (p + 1)) atTop (𝓝 0) ∧
    Tendsto (fun n => reportTV P (A n) (G n) - z n * powerTV (p + 1)) atTop (𝓝 0) := by
  intro B G A z
  have hm := mixed_lorenz hx hd ht h hs hp
  have hr : ∀ᶠ n in atTop, SamplingWeight P (A n) := by
    filter_upwards [original_pos h hs, hs] with n hr hi
    exact reward_weight (hx n) hr.le hi hp.le
  have hh : 1 / 2 < (p + 1) / 2 := by linarith
  simpa only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), div_one] using
    And.intro (hm.source.tv hh) (hm.tv hh hr)

theorem reward_signal_tv_iff (hp : 0 < p) (hc : 0 ≤ c) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => reportTV P (fullReport D Y R S p n) (signalReport D Y R S p n))
      atTop (𝓝 (c / (1 + c) * powerTV (p + 1))) ↔
    Tendsto (fun n => S n / criticalOdds (w n) p) atTop (𝓝 c) := by
  intro w
  have he := (record_variations hx hd ht h hs hp).2.2
  refine Iff.trans ?_ (signal_gap_limit_iff hx hd ht h hs hp hc)
  constructor
  · intro hv
    have hh := (hv.sub he).div_const (powerTV (p + 1))
    simpa only [sub_sub_cancel, sub_zero,
      mul_div_cancel_right₀ _ (powerTV_pos (show 1 < p + 1 by linarith)).ne'] using hh
  intro hv
  simpa only [sub_add_cancel, zero_add] using he.add (hv.mul_const (powerTV (p + 1)))

theorem nonnull_reward_tv_zero_iff (hp : 0 < p) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => reportTV P (signalReport D Y R S 0 n) (fullReport D Y R S p n))
      atTop (𝓝 0) ↔
    Tendsto (fun n => S n / criticalOdds (w n) p) atTop atTop := by
  intro w
  have he := (record_variations hx hd ht h hs hp).2.1
  refine Iff.trans ?_ (signal_gap_one_iff hx hd ht h hs hp)
  constructor
  · intro hv
    have hh := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((hv.sub he).div_const (powerTV (p + 1)))
    simpa only [sub_sub_cancel, sub_zero, zero_div,
      mul_div_cancel_right₀ _ (powerTV_pos (show 1 < p + 1 by linarith)).ne'] using hh
  intro hv
  simpa only [sub_add_cancel, sub_self, zero_mul, zero_add] using
    he.add ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hv).mul_const (powerTV (p + 1)))

end Rati.SLT.DiscountProbe.Local
