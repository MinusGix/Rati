/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdErrors
import RatiSLT.ResolutionIntegral

/-! # Removing the weight on mistakes near a cutoff

The part of the error not already paid for by weighted
regret is supported within a resolution of the boundary.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

theorem cutRisk_miss_left (P : unitInterval → ProbDist A ℝ) (f : A → Bool)
    (x : unitInterval) (ht : x.val ≤ t) :
    cutRisk P f t x = (t - x.val) * miss (P x) f := by
  rw [cutRisk_affine, max_eq_left (sub_nonneg.mpr ht)]
  change t - x.val + (x.val - t) * accept (P x) f = _
  linear_combination -(t - x.val) * accept_add_miss (P x) f

theorem leftError_le (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool) (ht : 0 ≤ t) :
    leftError P f t ≤ t := by
  refine (intervalIntegral.integral_mono_on ht ((miss_at hc f).intervalIntegrable _ _)
    intervalIntegrable_const (fun _ _ => miss_le_one _ _)).trans_eq ?_
  simp

theorem leftError_weight (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (ht : t ∈ Icc (0 : ℝ) 1) (hT : 0 < T) :
    T * leftError P f t ≤ 4 + T ^ 2 * slab P f t := by
  let m y := miss (atFraction P y) f
  let r y := cutRisk P f t (projIcc (0 : ℝ) 1 zero_le_one y)
  let g y := max (m y - T * r y) 0
  have hm : Continuous m := miss_at hc f
  have hr : Continuous r := (cutRisk_continuous hc t f).comp continuous_projIcc
  have hg : Continuous g := (hm.sub (continuous_const.mul hr)).max continuous_const
  have hn (y) : 0 ≤ r y := cutRisk_nonneg _ _ _ _
  have hv (y) (_ : y ∈ Icc 0 t) : g y ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le ((sub_le_self _ (mul_nonneg hT.le (hn y))).trans
      (miss_le_one _ _)) zero_le_one⟩
  have hh (y) (hy : y ∈ Icc 0 t) : g y * (T * (t - y)) ^ 2 ≤ 1 := by
    rcases le_total (T * (t - y)) 1 with hl|hl
    · exact (mul_le_of_le_one_left (sq_nonneg _) (hv _ hy).2).trans
        (pow_le_one₀ (mul_nonneg hT.le (sub_nonneg.mpr hy.2)) hl)
    have he : r y = (t - y) * m y := by
      unfold r m atFraction
      rw [projIcc_of_mem _ (show y ∈ Icc (0 : ℝ) 1 from ⟨hy.1, hy.2.trans ht.2⟩)]
      exact cutRisk_miss_left _ _ _ hy.2
    have h : m y ≤ T * r y := by
      rw [he, ← mul_assoc]
      exact le_mul_of_one_le_left (miss_nonneg _ _) hl
    rw [show g y = 0 from max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact zero_le_one
  have h₁ := reciprocal_integral ht.1 hT g hg hv hh zero_le_one
  have h₂ := intervalIntegral.integral_mono_interval (μ := volume) (f := r)
    le_rfl ht.1 ht.2 (.of_forall hn) (hr.intervalIntegrable _ _)
  have h₃ : leftError P f t ≤ (∫ y in (0 : ℝ)..t, g y) + T * slab P f t := by
    rw [slab, integral_unit]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hT.le))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hg.intervalIntegrable _ _) ((hr.intervalIntegrable _ _).const_mul T)]
    exact intervalIntegral.integral_mono_on ht.1 (hm.intervalIntegrable _ _)
      ((hg.add (continuous_const.mul hr)).intervalIntegrable _ _)
      fun y _ => sub_le_iff_le_add.mp (le_max_left (m y - T * r y) 0)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₃ hT.le]

end Rati.SLT.Switch
