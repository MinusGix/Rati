/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rati.Math.TentBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Combining the two bounds at each end of a chord

Let x and y be the distances of the chord endpoints to the
left and right edges of the domain. The interval starts at a.
The two intercepts p and q can be combined in the proportions
that interpolate to a whenever both coefficients are affordable.
-/

public section
noncomputable section
namespace Rati.Math.Tent
open Set

variable {a B x y z r p q d e : ℝ}

/-- Balance the two upper bounds on each side to eliminate B.
Here X and Y are the distances from the permitted interval,
and Z is the distance from the right-hand point to a. -/
theorem mix {X Y Z : ℝ} (ha : 0 < a) (hr : 2 * a ≤ r) (x : 0 ≤ X) (y : 0 < Y)
    (z : Y ≤ Z) (i : 2 * a ^ 2 * (Z + Y) ≤ (1 + 2 * a) * r * Y)
    (j : 2 * a * (r - a) * (Z + Y) ≤ (1 + 2 * a) * r * Z)
    (u : d ≤ 2 * X * B) (v : e ≤ 2 * Y * B)
    (g : a * d ≤ X * (p - B)) (h : a * e ≤ Y * (q - B)) :
    (1 + 2 * a) * r * (Z * d + X * e) ≤ 2 * X * (Z + Y) * ((r - a) * p + a * q) := by
  have f : 0 ≤ r - a := by linarith only [ha,hr]
  have m := (y.trans_le z).le
  apply le_of_mul_le_mul_left _ y
  linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg y.le (sub_nonneg.mpr j)),
    mul_le_mul_of_nonneg_left v (mul_nonneg x (sub_nonneg.mpr i)),
    mul_le_mul_of_nonneg_left g (show 0 ≤ 2 * Y * (Z + Y) * (r - a) by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * X * (Z + Y) * a by positivity)]

theorem wide (ha : 0 < a) (a₁ : 2 * a ≤ 1) (hr : 2 * a ≤ r) (hx : x < a) (hy : y < a)
    (yz : y + z = r) (yp : 0 ≤ y) (s : a * (z - y) ≤ 2 * r * (a - y))
    (u : Limits a B x p d) (v : Limits a B y q e) :
    (1 + 2 * a) * r * ((z - a) * d + (a - x) * e) ≤
      2 * (a - x) * (z - y) * ((r - a) * p + a * q) := by
  have X := sub_pos.mpr hx
  have Y := sub_pos.mpr hy
  have Z : a - y ≤ z - a := by linarith only [hr,yz]
  rw [show z - y = z - a + (a - y) by ring]
  apply mix ha hr X.le Y Z _ _ u.cap v.cap u.slope v.slope
  · linarith only [mul_le_mul_of_nonneg_left s ha.le,
      mul_nonneg (sub_nonneg.mpr a₁) (mul_nonneg
        (show 0 ≤ r by linarith only [ha,hr]) Y.le)]
  have t : (r - a) * (z - y) ≤ r * (z - a) := by
    linarith only [mul_nonneg yp (sub_nonneg.mpr hr),congrArg (a * ·) yz]
  linarith only [mul_le_mul_of_nonneg_left t ha.le,
    mul_nonneg (show 0 ≤ r by linarith only [ha,hr]) (Y.le.trans Z)]

end Rati.Math.Tent
