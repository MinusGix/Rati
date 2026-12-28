/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrecisionLog

/-!
# Entropy tangents using approximate logarithms

The error from moving the tangent point is quadratic. The error from
using approximate logarithms is charged only once, weighted by the
new masses. Both estimates include the endpoints of the target law.
-/

noncomputable section
namespace Rati.Condensation.Bracket
open Real Set

/-- Slope at a positive mass, with the logarithm evaluated on the binary grid. -/
def slopeBits (b : ℕ) (x : ℚ) := -1 - logBits b x

/-- Slope of binary entropy at an interior probability. -/
def binarySlope (b : ℕ) (x : ℚ) := logBits b (1-x) - logBits b x

private theorem relative {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    |-x * log x + (-1-log x) * (y-x) - negMulLog y| ≤ (y-x)^2 / x := by
  rw [negMulLog]
  rcases hy.eq_or_lt with rfl | hy
  · simp only [neg_zero, zero_mul, sub_zero, zero_sub]
    rw [show -x * log x + (-1-log x) * -x = x by ring, abs_of_pos hx]
    field_simp
    exact le_rfl
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  have k := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ hy] at h
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at k
  rw [abs_le]
  constructor
  · exact (neg_nonpos.mpr (by positivity)).trans (by linarith only [h])
  rw [le_div_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_left k hy.le]

/-- Linearize at `x` and evaluate at `y`. Only the base point must stay
away from zero. -/
theorem atom_tangent (b : ℕ) {x : ℚ} (hx : (1 : ℝ) / 100 ≤ x)
    {y : ℝ} (hy : 0 ≤ y) :
    |(atomBits b x : ℝ) + slopeBits b x * (y-x) - negMulLog y| ≤
      100 * (y-x)^2 + y * unitError b := by
  have hp : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  have hr := (relative hp hy).trans (show (y-x)^2 / x ≤ 100 * (y-x)^2 by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (y-x))])
  have h := mul_le_mul_of_nonneg_left (logBits_error b (Rat.cast_pos.mp hp)) hy
  rw [← abs_of_nonneg hy, ← abs_mul, abs_of_nonneg hy] at h
  rw [atomBits, slopeBits]
  push_cast
  rw [abs_le] at hr h ⊢
  constructor <;> linarith only [hr.1,hr.2,h.1,h.2]

theorem binary_tangent (b : ℕ) {x : ℚ} (hx : (x : ℝ) ∈ Icc (1 / 100 : ℝ) (99 / 100))
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(binaryBits b x : ℝ) + binarySlope b x * (y-x) - binEntropy y| ≤
      200 * (y-x)^2 + unitError b := by
  have h := atom_tangent b hx.1 hy.1
  have k := atom_tangent b (x := 1-x) (by push_cast; linarith only [hx.2]) (sub_nonneg.mpr hy.2)
  rw [binaryBits, binarySlope, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [slopeBits] at h k
  push_cast at k h ⊢
  rw [abs_le] at h k ⊢
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

end Rati.Condensation.Bracket
