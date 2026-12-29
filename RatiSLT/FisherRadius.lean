/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CubicGap

/-! # Inverting a cubic KL approximation

On the Fisher scale, the error in replacing an inverse
divergence by the square root of twice the budget stays
bounded for budgets of order at most square-root exposure.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {A B J k K L x w U c a b r s m t : ℝ}

theorem fisher_radius (hb : 0 < B) (hk : 0 < k) (hj : 4 * B ≤ J)
    (hx : 0 ≤ x) (hd : k * B * x ^ 2 ≤ U) (hh : |U - x ^ 2 / 2 * J| ≤ A * B * x ^ 3)
    (hu : U ≤ K * √B) :
    |√J * x - √(2 * U)| ≤ √(2 * A ^ 2 * (1 + (K / k) ^ 2)) := by
  rcases hx.eq_or_lt with he|he
  · rw [← he, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_div, zero_mul,
      sub_zero, mul_zero, abs_nonpos_iff] at hh
    rw [hh, ← he, mul_zero, mul_zero, sqrt_zero, sub_self, abs_zero]
    exact sqrt_nonneg _
  have ha : B * x ^ 2 ≤ K / k * √B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    linarith only [hd.trans hu]
  have h₁ := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow (K / k), sq_sqrt hb.le] at h₁
  have h₂ : B * x ^ 4 ≤ 1 + (K / k) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [h₁, hb]
  have hl : B * x ^ 2 ≤ x ^ 2 / 2 * J := by
    linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg x), mul_nonneg hb.le (sq_nonneg x)]
  have hm := cubic_root_error hb he (le_trans (by positivity) hd) hl hh
  have h₃ : √J * x = √2 * √(x ^ 2 / 2 * J) := by
    rw [← sqrt_mul zero_le_two, show 2 * (x ^ 2 / 2 * J) = x ^ 2 * J by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hx, mul_comm]
  rw [h₃, sqrt_mul zero_le_two, ← mul_sub]
  apply le_sqrt_of_sq_le
  rw [sq_abs, mul_pow, sq_sqrt zero_le_two]
  linarith only [hm, mul_le_mul_of_nonneg_left h₂ (sq_nonneg A)]

theorem fisher_displacement (x w J U : ℝ) :
    |√J * (max x w - w) - max (√(2 * U) - √J * w) 0| ≤ |√J * x - √(2 * U)| := by
  rw [mul_sub, mul_max_of_nonneg _ _ (sqrt_nonneg _), ← max_sub_sub_right, sub_self]
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_right]

theorem fisher_rescale (hb : 0 < B) (hj : 0 < J) (hl : J ≤ L * B) (ha : 0 ≤ a)
    (hh : |√(r / (2 * (s / B))) - √B * x| ≤ a) :
    |√(r / (2 * s / J)) - √J * x| ≤ √L * a := by
  have he : √J / √B ≤ √L := by
    rw [div_le_iff₀ (sqrt_pos.mpr hb), ← sqrt_mul' _ hb.le]
    exact sqrt_le_sqrt hl
  have hs : r / (2 * s / J) = J / B * (r / (2 * (s / B))) := by
    rw [← mul_div_assoc 2 s B, div_div_eq_mul_div, div_div_eq_mul_div]
    field_simp
  rw [hs, sqrt_mul (div_nonneg hj.le hb.le), sqrt_div hj.le,
    show √J * x = √J / √B * (√B * x) by field_simp, ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ √J / √B)]
  exact mul_le_mul_of_nonneg he hh (by positivity) ha

end Rati.SLT.Switch
