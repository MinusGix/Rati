/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuarticKernel
import RatiSLT.ObservableBound
import RatiSLT.LocalLog

/-! # Precise posterior reports under weak probes

At the exact information scale each observable has error of order
(1 + ∑ dᵢ⁴) / (∑ dᵢ²)² on compact sets of standardized scores.
This includes the singular log moment in the latent cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u v t r : ℝ}
  {g : ℝ → ℝ} {D : Design} {a : ι → Bool}

open ProductModel Observable

def exactTilt (d : ι → ℝ) (a : ι → Bool) := score d 0 a / √(strength d)

def exactCorrection (d : ι → ℝ) (a : ι → Bool) :=
  Real.log (strength d) - 2 * factor (likelihood d a)

def exactReport (d : ι → ℝ) (z : ℝ) (g : ℝ → ℝ) :=
  momentAtScale d √(strength d) z g / momentAtScale d √(strength d) z 1

theorem exact_report_eq (ht : 0 < strength d) (a : ι → Bool) (g : ℝ → ℝ) :
    exactReport d (exactTilt d a) g =
      direct (likelihood d a) (fun x => g (√(strength d) * x)) / direct (likelihood d a) 1 := by
  have hr := Real.sqrt_pos.mpr ht
  have hp := div_pos (mul_pos zero_lt_two hr) (likelihood_pos d a 0)
  rw [exactReport, exactTilt, scaled_moment_eq _ _ _ hr, scaled_moment_eq _ _ _ hr,
    mul_div_mul_left _ _ hp.ne']
  rfl

theorem exact_square (ht : 0 < strength d) (a : ι → Bool) :
    exactReport d (exactTilt d a) (fun u => u ^ 2) =
      strength d * directCost (likelihood d a) := by
  rw [exact_report_eq ht, directCost]
  simp only [direct, mul_pow, Real.sq_sqrt ht.le, mul_assoc (strength d), integral_const_mul]
  ring

theorem exact_log (ht : 0 < strength d) (a : ι → Bool) :
    exactCorrection d a = 2 * exactReport d (exactTilt d a) Real.log := by
  have hc := continuous_likelihood d a
  have hp := direct_pos hc (likelihood_pos d a)
  rw [exactCorrection, exact_report_eq ht, direct_log hc (Real.sqrt_pos.mpr ht), sub_div,
    mul_div_cancel_right₀ _ hp.ne', Real.log_sqrt ht.le, factor]
  ring

theorem exact_moment_error (hg : Observable g) (hd : ∀ i, |d i| ≤ 1)
    (ht : 0 < strength d) (z : ℝ) :
    |momentAtScale d √(strength d) z g - mass z * ∫ u, g u ∂gaussianReal z 1| ≤
      size g * stretch z / precision d := by
  rw [← size_eq]
  refine hg.integral_error le_rfl (precision_pos ht) ?_ (exact_weight_error hd ht le_rfl)
  have hm := measurable_divergence (f := fun u => u / √(strength d)) (by fun_prop) d 0
  exact (Real.measurable_exp.comp ((measurable_const.mul measurable_id').sub hm)).indicator
    (measurableSet_le measurable_id'.abs measurable_const)

theorem exact_report_error (hg : Observable g) (hd : ∀ i, |d i| ≤ 1)
    (ht : 0 < strength d) (hm : size 1 * stretch z / precision d ≤ 1 / 2) :
    |exactReport d z g - ∫ u, g u ∂gaussianReal z 1| ≤ coeff g * stretch z ^ 2 / precision d := by
  refine ratio_error hg hg.measurable (fun _ => le_rfl) (precision_pos ht) hm ?_
    (exact_moment_error hg hd ht z)
  simpa only [Pi.one_apply, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] using
    exact_moment_error Observable.one hd ht z

theorem exact_decision_errors (hd : ∀ i, |d i| ≤ 1)
    (ht : 0 < strength d) (hm : size 1 * stretch (exactTilt d a) / precision d ≤ 1 / 2) :
    |strength d * directCost (likelihood d a) - (1 + exactTilt d a ^ 2)| ≤
      coeff (fun u => u ^ 2) * stretch (exactTilt d a) ^ 2 / precision d ∧
    |exactCorrection d a - logShift (exactTilt d a)| ≤
      2 * (coeff Real.log * stretch (exactTilt d a) ^ 2 / precision d) := by
  constructor
  · simpa only [exact_square ht, normal_second] using exact_report_error Observable.square hd ht hm
  rw [exact_log ht, logShift, ← mul_sub, abs_mul, abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left (exact_report_error log_observable hd ht hm) zero_le_two

end Rati.SLT.DiscountProbe.Local
