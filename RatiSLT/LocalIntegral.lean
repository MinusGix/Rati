/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalGaussian

/-! # Uniform comparison of local integrals with normal tilts -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u : ℝ}
variable {g : ℝ → ℝ}

def majorant (M u : ℝ) :=
  (1 + u ^ 2) * ((u ^ 2 + u ^ 4) * LogScale.envelope (curvature / 2) M u)

def errorConstant (M : ℝ) := ∫ u, majorant M u

theorem envelope_power (M : ℝ) (k : ℕ) :
    Integrable fun u => u ^ k * LogScale.envelope (curvature / 2) M u := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (half_pos (half_pos curvature_pos))
    (show (-1 : ℝ) < k by linarith [(Nat.cast_nonneg (α := ℝ) k)])
  simp only [Real.rpow_natCast] at h
  simp_rw [LogScale.envelope, mul_left_comm (_ ^ k) (Real.exp _)]
  exact h.const_mul _

theorem majorant_integrable (M : ℝ) : Integrable (majorant M) := by
  have h := ((envelope_power M 2).add ((envelope_power M 4).const_mul 2)).add
    (envelope_power M 6)
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [Pi.add_apply, majorant]
  ring

theorem errorConstant_nonneg (M : ℝ) : 0 ≤ errorConstant M := by
  unfold errorConstant majorant LogScale.envelope
  exact integral_nonneg fun _ => by positivity

theorem kernel_integrable (hz : |z| ≤ M) (hg : Measurable g)
    (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    Integrable fun u => g u * LogScale.kernel z u := by
  have hi := (LogScale.integrable_envelope (half_pos curvature_pos) M).add (envelope_power M 2)
  refine hi.mono' (hg.mul (LogScale.continuous_kernel _).measurable).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, ← one_add_mul]
  exact mul_le_mul (hb u) (kernel_envelope hz u) (abs_nonneg _) (by positivity)

theorem integrated_error (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d)
    (hz : |z| ≤ M) (hg : Measurable g) (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    |(∫ u, g u * weight d z u) - (∫ u, g u * LogScale.kernel z u)| ≤
      errorConstant M / time d := by
  have hp := time_pos d
  let A := fun u => g u * (weight d z u - LogScale.kernel z u)
  have he (u : ℝ) : ‖A u‖ ≤ majorant M u / time d := by
    unfold A
    rw [Real.norm_eq_abs, abs_mul, le_div_iff₀ hp, mul_assoc, mul_comm _ (time d)]
    exact mul_le_mul (hb u) (weight_error hd ht hz u) (by positivity) (by positivity)
  have hi := (majorant_integrable M).div_const (time d)
  have hj : Integrable A := hi.mono' (hg.mul
    ((measurable_weight d z).sub (LogScale.continuous_kernel _).measurable)).aestronglyMeasurable
      (ae_of_all _ he)
  have hk := kernel_integrable hz hg hb
  have hl : Integrable (fun u => g u * weight d z u) := by
    refine (hj.add hk).congr (ae_of_all _ fun u => ?_)
    simp only [A, Pi.add_apply, mul_sub, sub_add_cancel]
  rw [← integral_sub hl hk, errorConstant, ← integral_div]
  simp_rw [← mul_sub]
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm A).trans (integral_mono hj.norm hi he)

end Rati.SLT.DiscountProbe.Local
