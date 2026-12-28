/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GaussianTilt
import Mathlib.Probability.Moments.SubGaussian

/-! # Integrating a sub-Gaussian square

The bound holds for real observations on a general measure space. Integrate
the moment generating function against a Gaussian and use the same
completion of the square as for the finite experiments.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]

theorem subgaussian_exp_square {X : Ω → ℝ} {b : ℝ≥0} (hb : 0 < b)
    (hm : Measurable X) (h : HasSubgaussianMGF X b P) :
    Integrable (fun ω => Real.exp (X ω ^ 2 / (4 * b))) P ∧
    (∫ ω, Real.exp (X ω ^ 2 / (4 * b)) ∂P) ≤ Real.sqrt 2 := by
  have hb' : (0 : ℝ) < b := hb
  let F (ω : Ω) (s : ℝ) := Real.exp (s * X ω - 2 * b * s ^ 2 / 2)
  have hF : StronglyMeasurable (Function.uncurry F) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry F
    fun_prop
  have hi (s : ℝ) : Integrable (fun ω => F ω s) P := by
    simp only [F, Real.exp_sub]
    exact (h.integrable_exp_mul s).div_const _
  have hu (s : ℝ) : (∫ ω, F ω s ∂P) ≤ Real.exp (-(b / 2 : ℝ) * s ^ 2) := by
    simp only [F, Real.exp_sub]
    rw [integral_div, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine (h.mgf_le s).trans_eq ?_
    congr 1
    ring
  have hg := integrable_exp_neg_mul_sq (half_pos hb')
  have hj : Integrable (fun s => ∫ ω, F ω s ∂P) volume := by
    refine hg.mono' (hF.integral_prod_left (μ := P)).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact hu s
  have hf : Integrable (Function.uncurry F) (P.prod volume) := by
    refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨ae_of_all _ hi, ?_⟩
    simpa only [Function.uncurry, F, Real.norm_eq_abs, Real.abs_exp] using hj
  have he (ω : Ω) : (∫ s, F ω s) =
      Real.exp (X ω ^ 2 / (4 * b)) * Real.sqrt (Real.pi / b) := by
    unfold F
    rw [(gaussian_tilt (by positivity : (0 : ℝ) < 2 * b) _).2, mul_div_cancel_left₀ _ two_ne_zero,
      show 2 * (2 * (b : ℝ)) = 4 * b by ring]
  have hpos : 0 < Real.sqrt (Real.pi / b) := by positivity
  constructor
  · have hi' := hf.integral_prod_left
    change Integrable (fun ω => ∫ s, F ω s) P at hi'
    simp_rw [he] at hi'
    simpa only [mul_div_cancel_right₀ _ hpos.ne'] using hi'.div_const (Real.sqrt (Real.pi / b))
  · have hr := integral_mono hj hg hu
    rw [← integral_integral_swap hf, integral_gaussian] at hr
    simp_rw [he] at hr
    rw [integral_mul_const] at hr
    apply (mul_le_mul_iff_left₀ hpos).mp
    refine hr.trans_eq ?_
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    ring

end Rati.SLT
