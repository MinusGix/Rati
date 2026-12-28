/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalPrice
import RatiSLT.SignalConditional

/-! # How much reward risk is missed by measuring signal risk?

The answer is determined by the same mixing share as the score
distribution. Every limiting gap, including zero and one, identifies
the scale of the prior odds of the latent model.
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

def signalGap (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  1 - (∫ ω, signalReport D Y R S p n ω ∂P) / (∫ ω, fullReport D Y R S p n ω ∂P)

private theorem track_gap {f z b : ℕ → ℝ}
    (hr : Tendsto (fun n => f n / (1 - z n + z n * b n)) atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 0)) (hz : ∀ᶠ n in atTop, z n ∈ Ico (0 : ℝ) 1)
    (hp : ∀ᶠ n in atTop, 0 ≤ b n) :
    Tendsto (fun n => 1 - f n - z n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hz, hp, hb.eventually (gt_mem_nhds (lt_min zero_lt_one (half_pos he))),
    Metric.tendsto_nhds.mp hr _ (half_pos he)] with n hn hi hh hm
  rw [Real.dist_eq] at hm
  have h₁ : 0 < 1 - z n + z n * b n :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hn.2) (mul_nonneg hn.1 hi)
  have h₂ : 1 - z n + z n * b n ≤ 1 := by
    linarith only [mul_le_of_le_one_right hn.1 (lt_min_iff.mp hh).1.le]
  have h₃ := (mul_lt_mul_of_pos_right hm h₁).trans_le
    (mul_le_of_le_one_right (half_pos he).le h₂)
  rw [← abs_of_pos h₁, ← abs_mul, abs_of_pos h₁, sub_mul, div_mul_cancel₀ _ h₁.ne',
    one_mul] at h₃
  have h₄ := (mul_le_of_le_one_left hi hn.2.le).trans_lt (lt_min_iff.mp hh).2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith only [(abs_lt.mp h₃).1, (abs_lt.mp h₃).2, h₄, mul_nonneg hn.1 hi]

theorem signal_gap_profile (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    let V := adjustedAtom D R S
    Tendsto (fun n => signalGap P D Y R S p n - combinedShare (atomPrecision D V n) (S n) p)
      atTop (𝓝 0) := by
  intro V
  have hh := (signal_equivalent hx hd ht h hs hp.le).div
    (full_equivalent hx hd ht h hs hp) one_ne_zero
  rw [div_one] at hh
  unfold signalGap
  refine track_gap ?_ (price_log_zero ht h hs hp) ?_ ?_
  · refine hh.congr' ?_
    filter_upwards [original_pos h hs, (h.window ht).basic, hs] with n hr hn hi
    rw [Pi.div_apply, div_div_div_comm, mul_div_mul_left _ _ hr.ne']
    simp only [cutoffWidth, price_ratio (zero_lt_one.trans hn.2.1) hi hp, V]
  · filter_upwards [(h.window ht).basic, hs] with n hn hi
    have hj := zero_lt_one.trans hn.2.1
    have hw : 0 < rewardRadius (atomPrecision D V n) := by unfold rewardRadius; positivity
    refine ⟨(combinedShare_mem hj hi hp).1, ?_⟩
    rw [combinedShare_eq hj]
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ (by positivity))
  filter_upwards [cutoff_valid ht h hs] with n hn
  exact mul_nonneg (criticalOdds_pos hn.1.1 hp).le
    (neg_nonneg.mpr (Real.log_nonpos hn.1.1.le hn.1.2))

theorem signal_gap_limit_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    (hc : 0 ≤ c) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (signalGap P D Y R S p) atTop (𝓝 (c / (1 + c))) ↔
      Tendsto (fun n => S n / criticalOdds (w n) p) atTop (𝓝 c) := by
  intro w
  have hh := signal_gap_profile hx hd ht h hs hp
  refine Iff.trans ?_ (combinedShare_limit_iff ht h hs hp hc)
  constructor
  · intro he
    simpa only [sub_sub_cancel, sub_zero] using he.sub hh
  intro he
  have h' := hh.add he
  simpa only [sub_add_cancel, zero_add] using h'

theorem signal_gap_one_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (signalGap P D Y R S p) atTop (𝓝 1) ↔
      Tendsto (fun n => S n / criticalOdds (w n) p) atTop atTop := by
  intro w
  have hh := signal_gap_profile hx hd ht h hs hp
  refine Iff.trans ?_ (combinedShare_one_iff ht h hs hp)
  constructor
  · intro he
    simpa only [sub_sub_cancel, sub_zero] using he.sub hh
  intro he
  have h' := hh.add he
  simpa only [sub_add_cancel, zero_add] using h'

end Rati.SLT.DiscountProbe.Local
