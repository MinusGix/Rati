/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportAdjusted

/-!
# The sharp private seed threshold at every relative weight

On the grid boundary the estimator works uniformly over all
populations. Necessity only requires consistency at every fixed
population. The choice of question may change without restriction
between successive panels.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N M : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {b : ℝ}
    {Q : ℕ → Question} {R : Rule (fun i => Fin (N i) → Y i) ℝ}

open Rounding

theorem adjusted_suffices (hb : b ≠ 0) (hs : Vanishing (design N d))
    (hm : ∀ i, 0 < M i) (hp : GridEnough M d b) (he : LinkEnough (design N d) L 2) :
    Estimable (changing L d (fun i => adjusted (hm i) b (d i))) (weightedMoments b) := by
  let r (i : ℕ) := d i / |b|
  have hab := abs_pos.mpr hb
  have hd : Tendsto d atTop (𝓝 0) := hs.limit
  have hr : Tendsto r atTop (𝓝 0) := by simpa using hd.div_const |b|
  have hv : ∀ᶠ i in atTop, 0 < r i := hs.positive.mono fun _ hi => div_pos hi hab
  have ha : Tendsto (fun i => Rounding.scale (M i) (r i)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hr.div_const 2)
    · filter_upwards [hv] with i hi
      unfold Rounding.scale
      positivity
    exact hv.mono fun i hi => Rounding.scale_le (hm i) hi
  have hs' := ha.const_mul b
  rw [mul_zero] at hs'
  have hp' : Tendsto (fun i => min 1 (M i * r i)) atTop (𝓝 1) := hp.rescale hb
  have ht := (hd.pow 2).add
    ((((hp'.const_sub 1).add hr).add ((hd.pow 2).const_mul 2)).const_mul |b|)
  norm_num at ht
  refine ⟨_, estimate_scaled (L := L) (p := fun i => yes (adjusted (hm i) b (d i)) (d i))
    (b := fun i => base (M i) (r i)) hs' ht ?_
    (hs.positive.mono fun i hi => adjusted_error hb (hm i) hi)⟩
  refine tendsto_atTop_mono' _ ?_
    ((budget_iff.mp he).2.atTop_div_const (show 0 < (4 * |b|) ^ 2 by positivity))
  filter_upwards [hv, hr.eventually_le_const zero_lt_one] with i hi hi'
  rw [mul_div_assoc, ← div_pow]
  apply mul_le_mul_of_nonneg_left _ (total_nonneg _)
  have hl := Rounding.scale_ge (hm i) hi hi'
  have hu : d i ^ 2 / (4 * |b|) ≤ |b * Rounding.scale (M i) (r i)| := by
    rw [abs_mul, abs_of_nonneg ((by positivity : 0 ≤ r i ^ 2 / 4).trans hl)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hab.le)
    unfold r
    field_simp
  exact (pow_le_pow_left₀ (by positivity) hu 2).trans_eq (sq_abs _)

/-- The order drops from two to one for a pure mean. -/
theorem weighted_grid_uniform (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i)
    (hp : GridEnough M d b) (he : LinkEnough (design N d) L (if b = 0 then 1 else 2)) :
    ∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      Estimable (changing L d Q) (weightedMoments b) := by
  by_cases hb : b = 0
  · subst b
    simp only [ite_true] at he
    refine ⟨fun _ => Channel.ofDet gate, fun i w => ?_, ?_⟩
    · refine ⟨if gate w then M i else 0, ?_⟩
      cases h : gate w <;> simp [Channel.ofDet, ProbDist.dirac_apply, h]
    rw [show weightedMoments 0 = moment 1 by funext μ; simp [weightedMoments]]
    exact (tracks_mean gate_mixed.1).estimable hs (by decide) he
  rw [ite_eq_right hb] at he
  exact ⟨_, fun i => adjusted_grid (hm i) b (d i), adjusted_suffices hb hs hm hp he⟩

theorem weighted_grid_iff (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i) :
    (∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      ∃ R, Consistent (changing L d Q) (weightedMoments b) R) ↔
      GridEnough M d b ∧ LinkEnough (design N d) L (if b = 0 then 1 else 2) := by
  constructor
  · rintro ⟨Q, hg, R, h⟩
    have hc : OneQuestion L (design N d).individual (weightedMoments b) := ⟨Q, R, h⟩
    refine ⟨grid_needed hs hm hg h, ?_⟩
    split
    · rename_i hb
      subst b
      rw [show weightedMoments 0 = moment 1 by funext μ; simp [weightedMoments]] at hc
      exact ((adaptive_moment_iff hs (by decide : 0 < 1)).mp hc.adaptive).2
    exact weighted_needs_second ‹b ≠ 0› hs hc.adaptive
  rintro ⟨hp, he⟩
  obtain ⟨Q, hg, R, hr⟩ := weighted_grid_uniform hs hm hp he
  exact ⟨Q, hg, R, hr.consistent⟩

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
