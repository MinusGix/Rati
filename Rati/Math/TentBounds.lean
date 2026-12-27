/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds on the gain from taking a chord

The parameter a is the distance from an endpoint to the
permitted interval. At a point x nearer the endpoint there
are two upper bounds on the excess over a benchmark B.
One comes from the scale allowed at x. The other uses
concavity and the intercept of the reference secant.
-/

@[expose] public section
noncomputable section
namespace Rati.Math.Tent
open Set

/-- Largest possible increase, in the same units as the curve. -/
def premium (a : ℝ) := a ^ 2 / (2 * (1 + 2 * a))

/-- Constraints at one endpoint of the chord. The intercept of
the reference secant at the near end of the domain is p. -/
structure Limits (a B x p d : ℝ) : Prop where
  cap : d ≤ 2 * (a - x) * B
  slope : a * d ≤ (a - x) * (p - B)

variable {a B x z p d e h : ℝ}

theorem Limits.bound (b : Limits a B x p d) :
    (1 + 2 * a) * d ≤ 2 * (a - x) * p := by
  linarith only [b.cap,b.slope]

theorem premium_nonneg (ha : 0 ≤ a) : 0 ≤ premium a := by
  unfold premium
  positivity

theorem single (ha : 0 < a) (xz : x < z)
    (b : (1 + 2 * a) * (z - x) * h ≤ 2 * (a - x) * (z - a) * z * x) :
    h ≤ (z - x) * premium a := by
  rw [premium,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr xz)
  linarith only [b,sq_nonneg (a * (x + z) - 2 * x * z)]

theorem both {w : ℝ} (ha : 0 < a) (xz : x < z)
    (b : (1 + 2 * a) * (z - x) * h ≤ 2 * w * (a * (z - x) - w)) :
    h ≤ (z - x) * premium a := by
  rw [premium,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr xz)
  linarith only [b,sq_nonneg (a * (z - x) - 2 * w)]

/-- A chord whose far endpoint does not exceed the benchmark. -/
theorem one_end {m k : ℝ} (ha : 0 < a) (hx : x < a) (hz : a ≤ z) (xp : 0 ≤ x)
    (l : m ≤ x) (g : 0 ≤ k) (f : (z - x) * p = z * m - x * k)
    (u : Limits a B x p d) (v : e ≤ 0) :
    (z - a) * d + (a - x) * e ≤ (z - x) * premium a := by
  have j := hx.trans_le hz
  have i : (z - x) * p ≤ z * x :=
    f.trans_le ((sub_le_self _ (mul_nonneg xp g)).trans
      (mul_le_mul_of_nonneg_left l (ha.le.trans hz)))
  apply single ha j
  linarith only [mul_le_mul_of_nonneg_left i
      (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hx.le)) (sub_nonneg.mpr hz)),
    mul_le_mul_of_nonneg_left u.bound
      (mul_nonneg (sub_nonneg.mpr j.le) (sub_nonneg.mpr hz)),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg
      (mul_nonneg (show 0 ≤ 1 + 2 * a by positivity) (sub_nonneg.mpr j.le))
      (sub_nonneg.mpr hx.le)) v]

end Rati.Math.Tent
