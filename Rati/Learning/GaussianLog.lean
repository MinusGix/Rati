/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! # The logarithm of a Gaussian after a random Gaussian shift

A log absolute moment is a derivative of the Gamma integral.
Variance two cancels the log 2 term, leaving just Euler's constant.
-/

noncomputable section
namespace Rati.Learning.GaussianLog
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

private def integrand (x : ℝ) := log x * exp (-(x ^ 2))

private theorem half_integral :
    4 * (∫ x in Ioi 0, integrand x) = -√π * (eulerMascheroniConstant + 2 * log 2) := by
  rw [← hasDerivAt_Gamma_one_half.deriv, (hasDerivAt_Gamma_of_pos one_half_pos).deriv]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  have he : (x ^ (2 : ℝ)) ^ (1 / (2 : ℝ) - 1) = x⁻¹ := by
    rw [← rpow_mul hx'.le]
    norm_num
    rw [rpow_neg hx'.le, rpow_one]
  rw [smul_eq_mul, he, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, Real.rpow_two, log_pow]
  unfold integrand
  norm_num
  field_simp
  ring

private theorem full_integral :
    Integrable integrand ∧
    2 * (∫ x, integrand x) = -√π * (eulerMascheroniConstant + 2 * log 2) := by
  have he : (∫ x in Iic 0, integrand x) = ∫ x in Ioi 0, integrand x := by
    rw [← neg_zero (G := ℝ), ← integral_comp_neg_Ioi, neg_zero]
    simp [integrand]
  have hn : (∫ x in Ioi 0, integrand x) ≠ 0 := by
    have hp : 0 < eulerMascheroniConstant := one_half_pos.trans one_half_lt_eulerMascheroniConstant
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h := half_integral
    intro hz
    rw [hz, mul_zero, neg_mul] at h
    exact (neg_neg_of_pos (by positivity)).ne h.symm
  have hi : IntegrableOn integrand (Ioi 0) :=
    Classical.byContradiction fun h => hn (integral_undef h)
  have hj : IntegrableOn integrand (Iic 0) :=
    Classical.byContradiction fun h => hn (he.symm.trans (integral_undef h))
  have hh := hj.union hi
  rw [Iic_union_Ioi, integrableOn_univ] at hh
  refine ⟨hh, ?_⟩
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hh, compl_Ioi, he]
  linarith only [half_integral]


private theorem scale {x : ℝ} (hx : x ≠ 0) :
    gaussianPDFReal 0 2 (2 * x) * log (2 * x) =
      (2 * √π)⁻¹ * (log 2 * exp (-1 * x ^ 2) + integrand x) := by
  rw [gaussianPDFReal, NNReal.coe_ofNat, sub_zero, log_mul two_ne_zero hx,
    show (2 * π * 2) = (2 : ℝ) ^ 2 * π by ring, sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num),
    show -((2 * x) ^ 2) / (2 * 2) = -(x ^ 2) by ring, neg_one_mul, integrand]
  ring

theorem variance_two : 2 * (∫ x, log x ∂gaussianReal 0 2) = -eulerMascheroniConstant := by
  let f := fun x => gaussianPDFReal 0 2 x * log x
  have he : (∫ x, f (2 * x)) =
      (2 * √π)⁻¹ * (log 2 * √π + ∫ x, integrand x) := by
    have hh : (∫ x : ℝ, exp (-1 * x ^ 2)) = √π := by simpa using integral_gaussian 1
    rw [integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun _ hx => scale hx),
      integral_const_mul, integral_add ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul _)
        full_integral.1, integral_const_mul, hh]
  rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity), smul_eq_mul] at he
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (2 : ℝ≥0) ≠ 0)]
  change 2 * (∫ x, f x) = -eulerMascheroniConstant
  have hp : 0 < √π := by positivity
  field_simp at he
  apply mul_left_cancel₀ hp.ne'
  linarith only [he, full_integral.2]

theorem integrable_two : Integrable log (gaussianReal 0 2) := by
  by_contra h
  have hh := variance_two
  rw [integral_undef h, mul_zero] at hh
  exact (neg_neg_of_pos (one_half_pos.trans one_half_lt_eulerMascheroniConstant)).ne hh.symm

/-- Expectation over the random center adds the two variances. -/
theorem average {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f (gaussianReal 0 2)) :
    (∫ z, ∫ u, f u ∂gaussianReal z 1 ∂gaussianReal 0 1) =
      ∫ u, f u ∂gaussianReal 0 2 := by
  have h (z : ℝ) : (∫ u, f u ∂gaussianReal z 1) = ∫ u, f (z + u) ∂gaussianReal 0 1 := by
    have he := gaussianReal_map_const_add (μ := 0) (v := 1) z
    rw [zero_add] at he
    rw [← he, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have he := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := 1)
  norm_num at he
  simp_rw [h]
  rw [← he] at hi ⊢
  exact (integral_conv hi).symm

theorem shifted : (∫ z, 2 * (∫ u, log u ∂gaussianReal z 1) ∂gaussianReal 0 1) =
    -eulerMascheroniConstant := by
  rw [integral_const_mul, average Real.measurable_log integrable_two, variance_two]


theorem variance_one : 2 * (∫ x, log x ∂gaussianReal 0 1) =
    -eulerMascheroniConstant - log 2 := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hp : 0 < √(2 : ℝ) := by positivity
  have he : (gaussianReal 0 1).map (fun x => √2 * x) = gaussianReal 0 2 := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hi := integrable_two
  have hm := variance_two
  rw [← he] at hi hm
  have hu := hi.comp_measurable (by fun_prop)
  change Integrable (fun x => log (√2 * x)) (gaussianReal 0 1) at hu
  rw [integral_map (by fun_prop) measurable_log.aestronglyMeasurable] at hm
  have hh : (∫ x, log x ∂gaussianReal 0 1) =
      ∫ x, log (√2 * x) - log (√2) ∂gaussianReal 0 1 := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne _ 0] with x hx
    rw [log_mul hp.ne' hx, add_sub_cancel_left]
  rw [hh, integral_sub hu (integrable_const _), integral_const, probReal_univ, one_smul,
    log_sqrt zero_le_two]
  linarith only [hm]

end Rati.Learning.GaussianLog
