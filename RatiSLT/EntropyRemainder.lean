/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SegmentSlope

/-! # The quadratic approximation to relative entropy

A cubic error bound on the entire half-line x ≥ -1/2
allows rare outcomes to have large likelihood ratios.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set

variable {x t : ℝ}

theorem log_linear (hx : -(1 / 2) ≤ x) :
    |log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hp : 0 < 1 + x := by linarith
  have h := log_le_sub_one_of_pos hp
  have he := (log_ratio_bounds one_pos hp).1
  rw [div_one, add_sub_cancel_left] at he
  rw [abs_of_nonpos (by linarith : log (1 + x) - x ≤ 0)]
  refine le_trans (neg_le_neg (sub_le_sub he (le_refl x))) ?_
  rw [neg_sub, show x - x / (1 + x) = x ^ 2 / (1 + x) by field_simp; ring, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg x)]

theorem entropy_remainder (hx : -(1 / 2) ≤ x) :
    |(1 + x) * log (1 + x) - x - x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  let f (t : ℝ) := (1 + t * x) * log (1 + t * x) - t * x - (t * x) ^ 2 / 2
  let g (t : ℝ) := x * (log (1 + t * x) - t * x)
  have ht (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : -(1 / 2) ≤ t * x := by
    linarith only [h.2, mul_le_mul_of_nonneg_left hx h.1]
  have hd (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have he : 0 < 1 + t * x := by linarith only [ht t h]
    have ha := (hasDerivAt_id' t).mul_const x
    have hb := ha.const_add 1
    unfold f g
    convert (((hb.mul (hb.log he.ne')).sub ha).sub ((ha.pow 2).div_const 2)) using 1
    dsimp
    linear_combination -x * mul_inv_cancel₀ he.ne'
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t h => (hd t h).continuousAt.continuousWithinAt
  obtain ⟨t, h, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one hc
    (fun t h => hd t (Ioo_subset_Icc_self h))
  simp only [f, one_mul, zero_mul, add_zero, log_one, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, div_one] at he
  rw [← he]
  unfold g
  rw [abs_mul]
  have hs : (t * x) ^ 2 ≤ x ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg x) (pow_le_one₀ h.1.le h.2.le)
  have hu := (log_linear (ht t (Ioo_subset_Icc_self h))).trans
    (mul_le_mul_of_nonneg_left hs zero_le_two)
  refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq ?_
  rw [pow_succ |x| 2, sq_abs]
  ring

end Rati.SLT.Switch
