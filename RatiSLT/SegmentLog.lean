/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelTilt
import Rati.Learning.Information

/-! # Log likelihood on a positive affine segment

The second moment of the log likelihood under the alternative
is controlled by the chi-squared distance at the reference.
These scalar estimates are uniform in the alphabet.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {x y z t : ℝ}

theorem log_square_ratio (hx : 0 < x) (hz : 0 < z) :
    z * log (z / x) ^ 2 ≤ 4 * ((z - x) ^ 2 / x) := by
  have h : ∀ r : ℝ, 1 ≤ r → r * log r ^ 2 ≤ 4 * (r - 1) ^ 2 := by
    intro r hr
    have hr' := zero_lt_one.trans_le hr
    have hm := log_le_sub_one_of_pos (sqrt_pos.mpr hr')
    rw [log_sqrt hr'.le] at hm
    have hs : 1 ≤ √r := by simpa using sqrt_le_sqrt hr
    have hc : √r * log r ≤ 2 * (r - 1) := by
      linarith only [mul_le_mul_of_nonneg_left hm (sqrt_nonneg r), sq_sqrt hr'.le, hs]
    have hh := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (log_nonneg hr)) hc 2
    rw [mul_pow, sq_sqrt hr'.le, mul_pow] at hh
    exact hh.trans_eq (by norm_num)
  have he (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : a ≤ b) :
      a * b * log (b / a) ^ 2 ≤ 4 * (b - a) ^ 2 := by
    have hp := h (b / a) ((one_le_div ha).mpr hh)
    rw [div_sub_one ha.ne', div_pow] at hp
    field_simp at hp
    linarith only [hp]
  rw [← mul_div_assoc, le_div_iff₀ hx]
  rcases le_total x z with hxz|hxz
  · linarith only [he x z hx hz hxz]
  have hh := he z x hz hx hxz
  rw [← inv_div, log_inv, neg_sq] at hh
  linarith only [hh]

theorem exp_quadratic (hx : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  rcases le_total (-1) x with h|h
  · have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨h, hx⟩))).2
    linarith
  have he := exp_le_one_iff.mpr (show x ≤ 0 by linarith)
  nlinarith

def cell (x y t : ℝ) := (1 - t) * x + t * y

theorem cell_half (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    x / 2 ≤ cell x y t := by
  unfold cell
  linarith only [mul_le_mul_of_nonneg_right ht.2 hx.le, mul_nonneg ht.1 hy.le]

theorem cell_pos (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < cell x y t := by
  unfold cell
  rcases ht.1.eq_or_lt with h|h
  · simpa [← h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)

theorem cell_increment (x y t : ℝ) : cell x y t - x = t * (y - x) := by
  unfold cell
  ring

end Rati.SLT.Switch
