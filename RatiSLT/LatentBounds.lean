/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HarmonicBounds
import RatiSLT.LatentPrice
import RatiSLT.LogDerivative
import RatiSLT.NormalBounds

/-! # Certified probabilities at the leading and mean latent prices

Both probabilities are bounded between consecutive multiples of 10⁻⁶.
All bounds come from the Gaussian differential equations and rational arithmetic.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open Real Rati.Learning GaussianSeries

variable {x y a : ℝ}

theorem logSlope_nonneg (hx : 0 ≤ x) : 0 ≤ logSlope x := by
  rcases hx.eq_or_lt with rfl | h
  · exact logSlope_zero.ge
  have hm : MonotoneOn logShift (Ici 0) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    exact (logShift_report.lt.mpr (by rwa [abs_of_nonneg hs, abs_of_nonneg ht])).le
  have hd := hm.derivWithin_nonneg (x := x)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds h), (logShift_deriv x).deriv] at hd
  linarith only [hd]

theorem slope_solves : Solves 1 2 (fun x => 2 * logSlope x) := by
  refine ⟨by simp [logSlope_zero], fun x hx => mul_nonneg zero_le_two
    (logSlope_nonneg hx), fun x _ => ?_⟩
  simp only [pow_one]
  convert ((hasDerivAt_id' x).const_mul 2).sub ((logSlope_deriv x).const_mul 2) using 1
  ring

theorem logShift_bounds (n : ℕ) (hx : 0 ≤ x) :
    logShift x - logShift 0 ∈ Icc (primitive 1 2 (2 * n) x)
      (primitive 1 2 (2 * n + 1) x) :=
  slope_solves.bounds (F := fun t => logShift t - logShift 0) (sub_self _)
    (fun t _ => (logShift_deriv t).sub_const _) n hx

theorem probability_bounds (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : primitive 1 2 (2 * n + 1) x < a - logShift 0)
    (hu : a - logShift 0 < primitive 1 2 (2 * n) y) :
    NormalBand.below logShift a ∈ Ioo (0.79788456 * primitive 0 1 (2 * n) x)
      (0.79788457 * primitive 0 1 (2 * n + 1) y) := by
  have h₁ := (sub_lt_sub_iff_right _).mp ((logShift_bounds n hx).2.trans_lt hl)
  have h₂ := (sub_lt_sub_iff_right _).mp (hu.trans_le (logShift_bounds n hy).1)
  have h₀ : logShift 0 ≤ logShift x := le_of_not_gt fun h =>
    (abs_nonneg x).not_gt ((logShift_report.lt.mp h).trans_eq abs_zero)
  have ha := h₀.trans h₁.le
  have h₃ := logShift_report.strict h₀ ha h₁
  have h₄ := logShift_report.strict ha (ha.trans h₂.le) h₂
  rw [logShift_report.at_value hx] at h₃
  rw [logShift_report.at_value hy] at h₄
  exact ⟨(NormalBand.polynomial_bounds n hx).1.trans_lt h₃,
    h₄.trans_le (NormalBand.polynomial_bounds n hy).2⟩

theorem below_mean :
    NormalBand.below logShift (-eulerMascheroniConstant) ∈ Ioo (0.624754 : ℝ) 0.624755 := by
  have hl : primitive 1 2 9 0.88669 < -eulerMascheroniConstant - logShift 0 := by
    rw [logShift_zero]
    norm_num [primitive, coeff]
    linarith only [log_two_gt_d9]
  have hu : -eulerMascheroniConstant - logShift 0 < primitive 1 2 8 0.8866913 := by
    rw [logShift_zero]
    norm_num [primitive, coeff]
    linarith only [log_two_lt_d9]
  have h := probability_bounds 4 (by norm_num) (by norm_num) hl hu
  refine ⟨lt_trans ?_ h.1, lt_trans h.2 ?_⟩ <;> norm_num [primitive, coeff]

theorem below_leading : NormalBand.below logShift 0 ∈ Ioo (0.798662 : ℝ) 0.798663 := by
  have hl : primitive 1 2 9 1.27775 < 0 - logShift 0 := by
    rw [logShift_zero]
    norm_num [primitive, coeff]
    linarith only [log_two_gt_d9, HarmonicBounds.euler_bounds.1]
  have hu : 0 - logShift 0 < primitive 1 2 8 1.277751 := by
    rw [logShift_zero]
    norm_num [primitive, coeff]
    linarith only [log_two_lt_d9, HarmonicBounds.euler_bounds.2]
  have h := probability_bounds 4 (by norm_num) (by norm_num) hl hu
  refine ⟨lt_trans ?_ h.1, lt_trans h.2 ?_⟩ <;> norm_num [primitive, coeff]

end Rati.SLT.DiscountProbe.Local
