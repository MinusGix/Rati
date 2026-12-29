/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CrossoverScale

/-! # The extra unit in the switch denominator

The oracle switches at 1/(1+C). Replacing it by 1/C in
the square-root margin is harmless in the critical window.
The logarithm controls both the error and the distance
from the endpoint in resolution units.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w p r s J T : ℝ}

theorem window_shift (hb : 1 < B) (ha : 0 < a) (hl : 0 ≤ L)
    (hj : √J ≤ L * √B) (hc : a * windowScale B ≤ c) :
    √J / c - √J / (1 + c) ∈ Icc 0 (2 * L / a ^ 2) := by
  have ht := zero_lt_one.trans hb
  have hr := log_pos hb
  have hx := windowScale_pos hb
  have hp := (mul_pos ha hx).trans_le hc
  have h : log B ≤ 2 * √B := by
    have he := log_le_sub_one_of_pos (sqrt_pos.mpr ht)
    rw [log_sqrt ht.le] at he
    linarith only [he]
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left (sqrt_nonneg _) hp
    (le_add_of_nonneg_left zero_le_one)), ?_⟩
  calc
    _ = √J / (c * (1 + c)) := by field_simp; ring
    _ ≤ L * √B / (a * windowScale B) ^ 2 := by
      gcongr
      rw [sq]
      exact mul_le_mul hc (hc.trans (le_add_of_nonneg_left zero_le_one))
        (by positivity) hp.le
    _ = L * log B / (a ^ 2 * √B) := by
      rw [windowScale, mul_pow, div_pow, sq_sqrt ht.le, sq_sqrt hr.le]
      field_simp
      rw [sq_sqrt ht.le]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L * a ^ 2)]

theorem window_interior (hb : 1 < B) (hc : 1 ≤ c) (hu : c ≤ b * windowScale B)
    (hr : 2 * b ≤ √(log B)) : 1 ≤ B * ((1 + c)⁻¹) ^ 2 := by
  have ht := zero_lt_one.trans hb
  have hp := zero_lt_one.trans_le hc
  have hh : 1 + c ≤ √B := by
    have h := mul_le_mul_of_nonneg_right hr (windowScale_pos hb).le
    rw [mul_comm (√(log B)), windowScale_mul hb] at h
    linarith only [h, hc, hu]
  rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (sq_sqrt ht.le)

end Rati.SLT.Switch
