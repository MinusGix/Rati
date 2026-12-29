/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SegmentLog

/-! # Slope of a log likelihood along the mixture

At weight t the score difference between the endpoints is
between t times triangular discrimination and 2t times the
reference chi-squared distance.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {x y z t : ℝ}

theorem log_ratio_bounds (hx : 0 < x) (hz : 0 < z) :
    (z - x) / z ≤ log (z / x) ∧ log (z / x) ≤ (z - x) / x := by
  have h₀ := log_le_sub_one_of_pos (div_pos hx hz)
  rw [← inv_div, log_inv, inv_div, div_sub_one hz.ne'] at h₀
  have h₁ := log_le_sub_one_of_pos (div_pos hz hx)
  rw [div_sub_one hx.ne'] at h₁
  exact ⟨by rwa [← neg_le_neg_iff, ← neg_div, neg_sub], h₁⟩

theorem log_cell_bounds (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    t * (y - x) / cell x y t ≤ log (cell x y t / x) ∧
    log (cell x y t / x) ≤ t * (y - x) / x := by
  have hh := log_ratio_bounds hx ((half_pos hx).trans_le (cell_half hx hy ht))
  rwa [cell_increment] at hh

theorem log_slope (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    t * Triangular.term x y ≤ (y - x) * log (cell x y t / x) ∧
    (y - x) * log (cell x y t / x) ≤ 2 * t * ((x - y) ^ 2 / x) := by
  have ha := cell_half hx hy ht
  have hb : cell x y t ≤ x + y := by
    unfold cell
    linarith only [mul_nonneg ht.1 hx.le, mul_le_mul_of_nonneg_right ht.2 hy.le, hy]
  have hn : 0 ≤ t * (x - y) ^ 2 := mul_nonneg ht.1 (sq_nonneg _)
  have he (z : ℝ) : (y - x) * (t * (y - x) / z) = t * (x - y) ^ 2 / z := by ring
  obtain ⟨hl, hu⟩ := log_cell_bounds hx hy ht
  rw [Triangular.term, ← mul_div_assoc, show 2 * t * ((x - y) ^ 2 / x) =
    t * (x - y) ^ 2 / (x / 2) by ring]
  rcases le_total x y with h|h
  · refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)),
      (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)).trans ?_⟩
    · rw [he]
      exact div_le_div_of_nonneg_left hn ((half_pos hx).trans_le ha) hb
    rw [he]
    exact div_le_div_of_nonneg_left hn (half_pos hx) (half_le_self hx.le)
  refine ⟨le_trans ?_ (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr h)),
    (mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr h)).trans ?_⟩
  · rw [he]
    exact div_le_div_of_nonneg_left hn hx (le_add_of_nonneg_right hy.le)
  rw [he]
  exact div_le_div_of_nonneg_left hn (half_pos hx) ha

end Rati.SLT.Switch
