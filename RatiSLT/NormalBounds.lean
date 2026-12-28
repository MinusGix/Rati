/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.GaussianSeries
import RatiSLT.NormalBand
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Polynomial bounds on central Gaussian probabilities -/

noncomputable section
namespace Rati.SLT.NormalBand
open ProbabilityTheory MeasureTheory Real Set Rati.Learning GaussianSeries

private def density (x : ℝ) := exp (-(x ^ 2) / 2)

private theorem density_solves : Solves 0 1 density := by
  refine ⟨by simp [density], fun x _ => (exp_pos _).le, fun x _ => ?_⟩
  simp only [pow_zero, mul_one]
  have hd := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_sub 1
  convert hd using 1
  · rfl
  simp only [density, Pi.pow_apply, Pi.neg_apply]
  norm_num
  ring

private theorem factor : 2 / √(2 * π) ∈ Icc (0.79788456 : ℝ) 0.79788457 := by
  constructor
  · rw [le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ (by norm_num)]
    apply le_of_lt ((sqrt_lt (by positivity) (by norm_num)).mpr _)
    linarith only [pi_lt_d20]
  · rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by norm_num)]
    apply le_of_lt ((lt_sqrt (by norm_num)).mpr _)
    linarith only [pi_gt_d20]

theorem polynomial_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    mass 0 x ∈ Icc (0.79788456 * primitive 0 1 (2 * n) x)
      (0.79788457 * primitive 0 1 (2 * n + 1) x) := by
  let F := fun t => ∫ u in (0 : ℝ)..t, density u
  have hc : Continuous density := by unfold density; fun_prop
  have hd (t : ℝ) (_ : 0 ≤ t) : HasDerivAt F (density t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      (hc.stronglyMeasurableAtFilter ..) hc.continuousAt
  have he : mass 0 x = 2 / √(2 * π) * F x := by
    rw [mass_eq le_rfl hx]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, F, density,
      intervalIntegral.integral_const_mul, div_eq_mul_inv, mul_assoc]
  have h := density_solves.bounds (F := F) (by simp [F]) hd n hx
  have hf : 0 ≤ F x := intervalIntegral.integral_nonneg hx fun u _ => (exp_pos _).le
  rw [he]
  exact ⟨(mul_le_mul_of_nonneg_left h.1 (by norm_num)).trans
    (mul_le_mul_of_nonneg_right factor.1 hf), (mul_le_mul_of_nonneg_right factor.2 hf).trans
    (mul_le_mul_of_nonneg_left h.2 (by norm_num))⟩

end Rati.SLT.NormalBand
