/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SegmentTilt

/-! # One observation in a likelihood test

Compare the data law at u to the law used to design the
test at t. The first-order term is exactly the divergence
at t after summation over outcomes.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Rati.Math

variable {x y t u s : ℝ}

theorem cell_log_second (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    cell x y t * log (cell x y t / x) ^ 2 ≤ 4 * t ^ 2 * ((x - y) ^ 2 / x) := by
  refine (log_square_ratio hx ((half_pos hx).trans_le (cell_half hx hy ht))).trans_eq ?_
  rw [cell_increment]
  ring

theorem cell_log_moment (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hu : t ≤ u) :
    cell x y u * exp (-(s / t * log (cell x y t / x))) ≤
      cell x y u - s / t * (cell x y t * log (cell x y t / x)) +
        4 * s ^ 2 * ((x - y) ^ 2 / x) - (u - t) * s * Triangular.term x y := by
  have ht' := ht.1
  have ht₀ : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht'.le, ht.2⟩
  have hz := cell_half hx hy ht₀
  have hz' := (half_pos hx).trans_le hz
  have ha : -(2 * t) ≤ log (cell x y t / x) := by
    refine le_trans ?_ (log_cell_bounds hx hy ht₀).1
    rw [le_div_iff₀ hz']
    linarith only [mul_le_mul_of_nonneg_left hz ht'.le, mul_pos ht' hy]
  have hb := mul_le_mul_of_nonneg_left ha (div_nonneg hs.1 ht'.le)
  rw [show s / t * -(2 * t) = -(2 * s) by field_simp] at hb
  have hh := exp_quadratic
    (show -(s / t * log (cell x y t / x)) ≤ 1 by linarith only [hb, hs.2])
  have hc := mul_le_mul_of_nonneg_left (cell_log_second hx hy ht₀) (sq_nonneg (s / t))
  rw [show (s / t) ^ 2 * (4 * t ^ 2 * ((x - y) ^ 2 / x)) =
    4 * s ^ 2 * ((x - y) ^ 2 / x) by field_simp] at hc
  have hd := mul_le_mul_of_nonneg_left (exp_log_slope hx hy ht hs) (sub_nonneg.mpr hu)
  rw [show cell x y u = cell x y t + (u - t) * (y - x) by unfold cell; ring]
  linarith only [hd, hc, mul_le_mul_of_nonneg_left hh hz'.le]

end Rati.SLT.Switch
