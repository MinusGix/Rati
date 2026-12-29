/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SegmentSlope

/-! # A one-sided exponential moment away from the reference

Under an increase in the mixture weight, the negative exponential
of the log likelihood decreases. This lower bound on the change
uses triangular discrimination even for very large likelihood ratios.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {x y t s : ℝ}

theorem exp_log_positive (hx : 0 < x) (hy : 0 < y) (h : x ≤ y)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    s * (y - x) / (x + y) ≤ 1 - exp (-(s / t * log (cell x y t / x))) := by
  let a := s * (y - x)
  let z := cell x y t
  have ha : 0 ≤ a := mul_nonneg hs.1 (sub_nonneg.mpr h)
  have hz : 0 < z := (half_pos hx).trans_le (cell_half hx hy ⟨ht.1.le, ht.2⟩)
  have he : z + a ≤ x + y := by
    unfold z cell a
    linarith only [hx, mul_le_mul_of_nonneg_right (add_le_add ht.2 hs.2) (sub_nonneg.mpr h)]
  have hh : a / z ≤ s / t * log (z / x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_cell_bounds hx hy ⟨ht.1.le, ht.2⟩).1
      (div_nonneg hs.1 ht.1.le))
    unfold z a
    have := ht.1
    exact le_of_eq (by field_simp)
  have hc := (add_le_add_left hh 1).trans (add_one_le_exp _)
  rw [exp_neg, le_sub_comm]
  refine le_trans (one_div_le_one_div_of_le (by positivity) hc |>.trans_eq' (one_div _)) ?_
  rw [le_sub_comm]
  have hz' : a / (z + a) = 1 - 1 / (a / z + 1) := by field_simp; ring
  rw [← hz']
  exact div_le_div_of_nonneg_left ha (by positivity) he

theorem exp_log_slope (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    s * Triangular.term x y ≤ (y - x) *
      (1 - exp (-(s / t * log (cell x y t / x)))) := by
  rw [Triangular.term, show s * ((x - y) ^ 2 / (x + y)) =
    (y - x) * (s * (y - x) / (x + y)) by ring]
  rcases le_total x y with h|h
  · exact mul_le_mul_of_nonneg_left (exp_log_positive hx hy h ht hs) (sub_nonneg.mpr h)
  apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr h)
  have ha := add_one_le_exp (-(s / t * log (cell x y t / x)))
  have hb := mul_le_mul_of_nonneg_left (log_cell_bounds hx hy ⟨ht.1.le, ht.2⟩).2
    (div_nonneg hs.1 ht.1.le)
  have he : s / t * (t * (y - x) / x) = s * (y - x) / x := by
    have := ht.1
    field_simp
  have hh : s * (y - x) / x ≤ s * (y - x) / (x + y) := by
    rw [div_le_div_iff₀ hx (by positivity)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs.1 (sub_nonpos.mpr h)) hy.le]
  linarith only [ha, hb, he, hh]

end Rati.SLT.Switch
