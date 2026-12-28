/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductModel

/-! # The logarithmic density of the product signal

For independent uniform x and y on [-1,1], the signal xy has density
-log|u| / 2 on [-1,1]. The identity below allows any continuous test
function. Lean's Real.log on nonzero reals is the log of the absolute value.
-/

noncomputable section
namespace Rati.SLT.ProductModel

open MeasureTheory Set Filter ScaleIdentity

variable {F : ℝ → ℝ}

private def logBoundary (F : ℝ → ℝ) (x : ℝ) := Real.log x * primitive F x

private def logDifference (F : ℝ → ℝ) (x : ℝ) :=
  slice F x + Real.log x * (F x + F (-x))

private theorem logBoundary_deriv (hF : Continuous F) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (logBoundary F) (logDifference F x) x := by
  have h := (Real.hasDerivAt_log hx).mul (primitive_deriv hF x)
  rw [show x⁻¹ * primitive F x = slice F x from inv_mul_cancel_left₀ hx _] at h
  exact h

private theorem logDifference_zero (hF : Continuous F) :
    (∫ x in unitInterval, logDifference F x) = 0 := by
  have hb : Continuous (logBoundary F) := by
    have he : logBoundary F = fun x => (x * Real.log x) * slice F x := by
      ext x
      rw [logBoundary, primitive]
      ring
    rw [he]
    exact Real.continuous_mul_log.mul (continuous_slice hF)
  have hi (a b : ℝ) : IntervalIntegrable (logDifference F) volume a b :=
    ((continuous_slice hF).intervalIntegrable a b).add
      (intervalIntegral.intervalIntegrable_log'.mul_continuousOn
        (hF.add (hF.comp continuous_neg)).continuousOn)
  have h₁ : (∫ x in (-1 : ℝ)..0, logDifference F x) =
      logBoundary F 0 - logBoundary F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hb.continuousOn (fun _ hx => logBoundary_deriv hF hx.2.ne) (hi _ _)
  have h₂ : (∫ x in (0 : ℝ)..1, logDifference F x) =
      logBoundary F 1 - logBoundary F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      hb.continuousOn (fun _ hx => logBoundary_deriv hF hx.1.ne') (hi _ _)
  rw [unitInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _), h₁, h₂]
  simp [logBoundary]

theorem log_mul_integrable (hF : Continuous F) :
    IntegrableOn (fun x => Real.log x * F x) unitInterval :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (intervalIntegral.intervalIntegrable_log'.mul_continuousOn hF.continuousOn)

/-- Exact marginalization, before taking any asymptotic limit. -/
theorem latent_eq_log (hF : Continuous F) : latent F 1 = -direct F Real.log := by
  let H (x : ℝ) := Real.log x * F x
  have he : (∫ x in unitInterval, H (-x)) = ∫ x in unitInterval, H x := by
    rw [unitInterval, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_neg, neg_neg]
  have hf : IntegrableOn (fun x => H (-x)) unitInterval := by
    simp only [H, Real.log_neg_eq_log]
    exact log_mul_integrable (hF.comp continuous_neg)
  have hd : logDifference F = fun x => slice F x + (H x + H (-x)) := by
    ext x
    simp only [logDifference, H, Real.log_neg_eq_log, mul_add]
  have hj : IntegrableOn H unitInterval := log_mul_integrable hF
  have hi : IntegrableOn (fun x => H x + H (-x)) unitInterval := hj.add hf
  have h := logDifference_zero hF
  rw [hd, integral_add (continuous_slice hF).integrableOn_Icc hi,
    integral_add hj hf, he] at h
  simp only [latent, Pi.one_apply, one_mul, direct]
  unfold H at h
  linarith only [h]

end Rati.SLT.ProductModel
