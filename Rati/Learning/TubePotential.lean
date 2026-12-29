/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A potential for keeping a score inside a moving interval

The center may move as fast as K times the variance increment.
The positive part squared provides enough convexity near the boundary
to pay for this movement. The bound is uniform up to the first exit.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {x y z u v K B a b h d r : ℝ}

def bump (x : ℝ) := (max 0 (1 - x ^ 2)) ^ 2

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := sq_nonneg _

theorem bump_le (x : ℝ) : bump x ≤ 1 := by
  simpa only [one_pow, bump] using pow_le_pow_left₀ (le_max_left _ _)
    (max_le zero_le_one (sub_le_self 1 (sq_nonneg x))) 2

theorem bump_zero : bump 0 = 1 := by norm_num [bump]

theorem bump_pos : 0 < bump x ↔ |x| < 1 := by
  rw [bump, sq_pos_iff, ne_eq, max_eq_left_iff, not_le, sub_pos, sq_lt_one_iff_abs_lt_one]

theorem bump_tangent (hh : 0 ≤ h) (hu : h + u ≤ y) :
    h ^ 2 + 2 * h * u + (max 0 u) ^ 2 ≤ (max 0 y) ^ 2 := by
  rcases le_total 0 u with ht | ht
  · rw [max_eq_right ht, ← show (h + u) ^ 2 = h ^ 2 + 2 * h * u + u ^ 2 by ring]
    exact pow_le_pow_left₀ (add_nonneg hh ht) (hu.trans (le_max_right 0 y)) _
  rw [max_eq_left ht, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  nlinarith only [mul_le_mul_of_nonneg_left (hu.trans (le_max_right 0 y)) hh,
    sq_nonneg (max 0 y - h)]

/-- A common lower estimate for both possible jumps, including the
cost of shifting the origin by a multiple of the clock increment. -/
theorem bump_shift {A : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ K * d ^ 2)
    (hd : K * |d| ≤ 1) (hy : |y| ≤ A * |d|) (hb : 2 * K + (A + 1) ^ 2 ≤ B) :
    (1 - x ^ 2) + (-(2 * x * y) - B * d ^ 2) ≤ 1 - (x + y - v) ^ 2 := by
  have hu : |v| ≤ |d| := by
    apply hv.trans
    simpa only [mul_assoc, ← sq, sq_abs, one_mul] using
      mul_le_mul_of_nonneg_right hd (abs_nonneg d)
  have h₁ : -(x * v) ≤ K * d ^ 2 :=
    (neg_le_abs _).trans ((abs_mul _ _).trans_le ((mul_le_of_le_one_left
      (abs_nonneg v) hx).trans hv))
  have h₂ : (y - v) ^ 2 ≤ (A + 1) ^ 2 * d ^ 2 := by
    have hh : |y - v| ≤ (A + 1) * |d| := by linarith only [abs_sub y v, hu, hy]
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  linear_combination 2 * h₁ + h₂ + mul_le_mul_of_nonneg_right hb (sq_nonneg d)

private theorem step_bound (hx : |x| ≤ 1) (hv : |v| ≤ K * d ^ 2)
    (hd : (2 * K + 4) * |d| ≤ 1 / 4) :
    (1 - x ^ 2) + (-(2 * x * d) - (2 * K + 4) * d ^ 2) ≤
      1 - (x + d - v) ^ 2 :=
  bump_shift (A := 1) hx hv (by linarith only [hd, abs_nonneg d]) (by simp) (by norm_num)

private theorem extra (hz : |d| ≤ |z|) (hd : B * |d| ≤ 1 / 4) :
    d ^ 2 / 4 ≤ (max 0 (-z - B * d ^ 2)) ^ 2 + (max 0 (z - B * d ^ 2)) ^ 2 := by
  have hh := mul_le_mul_of_nonneg_right hd (abs_nonneg d)
  rw [mul_assoc, ← sq, sq_abs] at hh
  have he : d ^ 2 / 4 ≤ (max 0 (|z| - B * d ^ 2)) ^ 2 := by
    have h₁ : |d| / 2 ≤ max 0 (|z| - B * d ^ 2) :=
      le_trans (by linarith only [hh, hz, abs_nonneg d]) (le_max_right _ _)
    simpa only [div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (by positivity) h₁ 2
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h] at he
    exact he.trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [abs_of_nonpos h] at he
  exact he.trans (le_add_of_nonneg_right (sq_nonneg _))

private theorem payment (hb : 1 ≤ B) (he : h = 1 - x ^ 2) (hd : B * |d| ≤ 1 / 4) :
    (4 * h * B - 16 * h ^ 2 * B ^ 2) * d ^ 2 ≤
      (max 0 (-(2 * x * d) - B * d ^ 2)) ^ 2 +
        (max 0 (2 * x * d - B * d ^ 2)) ^ 2 := by
  rcases le_total (1 / 2) |x| with hx | hx
  · have hz : |d| ≤ |2 * x * d| := by
      rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hx])
    have hh : 4 * h * B - 16 * h ^ 2 * B ^ 2 ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (4 * h * B - 1 / 2)]
    apply le_trans _ (extra hz hd)
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg d)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h₁
  have hh : 1 / 2 ≤ h := by linarith only [he, h₁]
  have hl := mul_le_mul hh hb zero_le_one (by linarith only [hh])
  have hu : 4 * h * B - 16 * h ^ 2 * B ^ 2 ≤ 0 := by
    nlinarith only [hl, sq_nonneg (h * B - 1 / 2)]
  exact (mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg d)).trans (by positivity)

private theorem pair (hK : 0 ≤ K) (hv : |v| ≤ K * d ^ 2) (hd : (2 * K + 4) * |d| ≤ 1 / 4) :
    2 * bump x * (1 - 8 * (2 * K + 4) ^ 2 * d ^ 2) ≤
      bump (x + d - v) + bump (x - d - v) := by
  rcases le_total 1 |x| with hx | hx
  · have he := (bump_nonneg x).eq_of_not_lt (mt bump_pos.mp hx.not_gt)
    rw [← he, mul_zero, zero_mul]
    exact add_nonneg (bump_nonneg _) (bump_nonneg _)
  have hh := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one x).mpr hx)
  have h₁ := bump_tangent hh (step_bound hx hv hd)
  have h₂ := bump_tangent hh (step_bound (d := -d) (K := K) (v := v) hx
    (by rwa [neg_sq]) (by rwa [abs_neg]))
  rw [mul_neg, neg_neg, neg_sq, ← sub_eq_add_neg] at h₂
  have h₃ := payment (x := x) (by linarith only [hK]) rfl hd
  rw [bump, max_eq_right hh, bump, bump]
  linear_combination h₁ + h₂ + h₃

def penalty (K : ℝ) := 16 * (2 * K + 4) ^ 2

theorem penalty_nonneg (K : ℝ) : 0 ≤ penalty K := by unfold penalty; positivity

theorem compensate (hK : 0 ≤ K) (hd : (2 * K + 4) * |d| ≤ 1 / 4)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : x * (1 - 8 * (2 * K + 4) ^ 2 * d ^ 2) ≤ y) :
    x ≤ exp (penalty K * d ^ 2) * y := by
  have ht : (2 * K + 4) ^ 2 * d ^ 2 ≤ 1 / 16 := by
    have hh := pow_le_pow_left₀ (by positivity) hd 2
    rw [mul_pow, sq_abs] at hh
    linarith only [hh]
  have hh : 1 ≤ (penalty K * d ^ 2 + 1) * (1 - 8 * (2 * K + 4) ^ 2 * d ^ 2) := by
    unfold penalty
    nlinarith only [mul_le_mul_of_nonneg_left ht
      (show 0 ≤ (2 * K + 4) ^ 2 * d ^ 2 by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hy)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (add_nonneg (mul_nonneg (penalty_nonneg K) (sq_nonneg _)) zero_le_one))
  rw [mul_left_comm]
  exact le_mul_of_one_le_right hx hh

theorem step (hK : 0 ≤ K) (hv : |v| ≤ K * d ^ 2) (hd : (2 * K + 4) * |d| ≤ 1 / 4) (x : ℝ) :
    2 * bump x ≤ exp (penalty K * d ^ 2) * (bump (x + d - v) + bump (x - d - v)) :=
  compensate hK hd (mul_nonneg zero_le_two (bump_nonneg _))
    (add_nonneg (bump_nonneg _) (bump_nonneg _)) (pair hK hv hd)

end Rati.Learning.Tube
