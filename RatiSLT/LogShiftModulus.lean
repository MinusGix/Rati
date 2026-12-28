/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogDerivative

/-! # Comparing squared displacement and the Gaussian log moment

The differential equation gives two-sided bounds for the increment
of the log moment as a function of squared score. They hold right
up to the minimum, where the derivative in the score vanishes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Real Set Filter
open scoped Topology
variable {x y z a b : ℝ}

private theorem increasing {F D : ℝ → ℝ} (h : ∀ z, HasDerivAt F (D z) z) (hxy : x ≤ y)
    (hd : ∀ z ∈ Icc x y, 0 ≤ D z) : F x ≤ F y := by
  have hm : MonotoneOn F (Icc x y) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun z _ => (h z).continuousAt.continuousWithinAt)
    (fun z _ => (h z).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z).deriv.symm ▸ hd z (interior_subset hz))
  exact hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy

theorem logSlope_le (hx : 0 ≤ x) : logSlope x ≤ x := by
  have h (z : ℝ) : HasDerivAt (fun u => mass u * (u - logSlope u)) (mass z * z ^ 2) z := by
    convert (mass_deriv z).fun_mul ((hasDerivAt_id' z).fun_sub (logSlope_deriv z)) using 1
    ring
  have he := increasing h hx (fun z _ => mul_nonneg (mass_pos _).le (sq_nonneg z))
  rw [logSlope_zero, sub_zero, mul_zero, mul_nonneg_iff_of_pos_left (mass_pos x)] at he
  exact sub_nonneg.mp he

theorem logSlope_lower (hx : 0 ≤ x) (hxy : x ≤ y) : x ≤ (1 + y ^ 2) * logSlope x := by
  have h (z : ℝ) : HasDerivAt (fun u => mass u * ((1 + y ^ 2) * logSlope u - u))
      (mass z * (y ^ 2 - z ^ 2)) z := by
    convert (mass_deriv z).fun_mul (((logSlope_deriv z).const_mul
      (1 + y ^ 2)).fun_sub (hasDerivAt_id' z)) using 1
    ring
  have he := increasing h hx (fun z hz => mul_nonneg (mass_pos _).le
    (sub_nonneg.mpr (pow_le_pow_left₀ hz.1 (hz.2.trans hxy) 2)))
  rw [logSlope_zero, mul_zero, sub_zero, mul_zero, mul_nonneg_iff_of_pos_left (mass_pos x)] at he
  exact sub_nonneg.mp he

theorem logShift_gap (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ 2 - x ^ 2 ≤ (1 + y ^ 2) * (logShift y - logShift x) ∧
      logShift y - logShift x ≤ y ^ 2 - x ^ 2 := by
  have h (z : ℝ) : HasDerivAt (fun u => (1 + y ^ 2) * logShift u - u ^ 2)
      ((1 + y ^ 2) * (2 * logSlope z) - 2 * z) z := by
    convert ((logShift_deriv z).const_mul _).fun_sub (hasDerivAt_pow 2 z) using 1
    norm_num
  have h' (z : ℝ) : HasDerivAt (fun u => u ^ 2 - logShift u)
      (2 * z - 2 * logSlope z) z := by
    convert (hasDerivAt_pow 2 z).fun_sub (logShift_deriv z) using 1
    norm_num
  constructor
  · have he := increasing h hxy fun z hz => by
      linarith only [logSlope_lower (hx.trans hz.1) hz.2]
    linarith only [he]
  have he := increasing h' hxy fun z hz => by linarith only [logSlope_le (hx.trans hz.1)]
  linarith only [he]

end Rati.SLT.DiscountProbe.Local
