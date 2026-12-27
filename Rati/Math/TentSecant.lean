/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rati.Math.TentMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds from the secant of a function below a tent

The intercepts p and q are the values at 0 and r of the line
through (x,m) and (z,k). The reference curve is nonnegative
and bounded by both x and r-x.
-/

public section
noncomputable section
namespace Rati.Math.Tent
open Set

variable {a B x y z p q d e m k : ℝ}

/-- The two multipliers come from the distances to the
band, weighted by the interpolation coefficients at a. -/
theorem weighted (hx : x < a) (hz : a ≤ z)
    (u : Limits a B x p d) (v : Limits a B y q e) :
    (1 + 2 * a) * (z - x) * ((z - a) * d + (a - x) * e) ≤
      2 * (a - x) * ((z - a) * ((z - x) * p) + (a - y) * ((z - x) * q)) := by
  have w := sub_nonneg.mpr (hx.le.trans hz)
  linarith only [mul_le_mul_of_nonneg_left u.bound (mul_nonneg w (sub_nonneg.mpr hz)),
    mul_le_mul_of_nonneg_left v.bound (mul_nonneg w (sub_nonneg.mpr hx.le))]

/-- If the right height enters with a nonpositive coefficient,
use zero for its lower bound and complete a square. -/
theorem left (ha : 0 < a) (hx : x < a) (hz : a ≤ z) (hy : y < a) (yp : 0 ≤ y)
    (l : m ∈ Icc 0 x) (g : 0 ≤ k)
    (f : (z - x) * p = z * m - x * k) (j : (z - x) * q = (y + z - x) * k - y * m)
    (s : (y + z) * (a - y) ≤ (z - y) * x)
    (u : Limits a B x p d) (v : Limits a B y q e) :
    (z - a) * d + (a - x) * e ≤ (z - x) * premium a := by
  apply single ha (hx.trans_le hz)
  refine (weighted hx hz u v).trans ?_
  rw [f,j,mul_assoc (2 * _) (z - a) z,mul_assoc (2 * _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (sub_nonneg.mpr hx.le))
  linarith only [mul_le_mul_of_nonneg_right s g,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.le) yp) l.1,
    mul_le_mul_of_nonneg_left l.2 (mul_nonneg (sub_nonneg.mpr hz) (ha.le.trans hz))]

theorem average (x y z a : ℝ) :
    (z - a) * x + (a - x) * y = a * (z - x) - (a - x) * (z - y) := by ring

/-- With both coefficients nonnegative but the right one too
small to balance the intercepts, x is at most y. Interpolating
the two upper bounds then improves the estimate. -/
theorem narrow (ha : 0 < a) (hx : x < a) (hz : a ≤ z) (hy : y < a) (yp : 0 ≤ y)
    (l : m ≤ x) (g : k ≤ y)
    (f : (z - x) * p = z * m - x * k) (j : (z - x) * q = (y + z - x) * k - y * m)
    (s : (z - y) * x ≤ (y + z) * (a - y))
    (t : 2 * (y + z) * (a - y) ≤ a * (z - y))
    (u : Limits a B x p d) (v : Limits a B y q e) :
    (z - a) * d + (a - x) * e ≤ (z - x) * premium a := by
  have r := sub_pos.mpr (hy.trans_le hz)
  have b : a ≤ 2 * y := by
    apply le_of_mul_le_mul_left _ r
    linarith only [t,mul_nonneg yp (sub_nonneg.mpr hy.le)]
  have w : x ≤ y := by
    apply le_of_mul_le_mul_left _ r
    linarith only [t,s,mul_le_mul_of_nonneg_left b r.le]
  have h : (y + z) * (a - y) ≤ (z - y) * a := by
    linarith only [t,mul_nonneg ha.le r.le]
  have o := h.trans (mul_le_mul_of_nonneg_left hz r.le)
  apply both (w := (a - x) * (z - y)) ha (hx.trans_le hz)
  refine (weighted hx hz u v).trans ?_
  rw [f,j,← average,← mul_assoc 2 (a - x) (z - y),mul_assoc (2 * _) (z - y)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two (sub_nonneg.mpr hx.le))
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr o),
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr s),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr w)]

/-- Combine the secant bounds without division by a possibly
zero endpoint value or by a distance to the band. -/
theorem two_ends (ha : 0 < a) (a₁ : 2 * a ≤ 1) (hr : 2 * a ≤ y + z)
    (hx : x < a) (hy : y < a) (yp : 0 ≤ y) (l : m ∈ Icc 0 x) (g : k ∈ Icc 0 y)
    (f : (z - x) * p = z * m - x * k) (j : (z - x) * q = (y + z - x) * k - y * m)
    (u : Limits a B x p d) (v : Limits a B y q e) :
    (z - a) * d + (a - x) * e ≤ (z - x) * premium a := by
  have hz : a ≤ z := by linarith only [hr,hy]
  rcases le_total ((y + z) * (a - y)) ((z - y) * x) with s|s
  · exact left ha hx hz hy yp l g.1 f j s u v
  rcases le_total (2 * (y + z) * (a - y)) (a * (z - y)) with t|t
  · exact narrow ha hx hz hy yp l.2 g.2 f j s t u v
  have h := wide ha a₁ hr hx hy rfl yp t u v
  have o : (z - x) * ((y + z - a) * p + a * q) ≤
      (y + z) * (a * (z - x) - (a - x) * (z - y)) := by
    rw [← average,mul_add (z - x),mul_left_comm (z - x) (y + z - a),
      mul_left_comm (z - x) a,f,j]
    apply le_trans (b := (y + z) * ((z - a) * m + (a - x) * k))
    · exact le_of_eq (by ring)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left l.2 (sub_nonneg.mpr hz))
        (mul_le_mul_of_nonneg_left g.2 (sub_nonneg.mpr hx.le)))
      (add_nonneg yp (ha.le.trans hz))
  apply both (w := (a - x) * (z - y)) ha (hx.trans_le hz)
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos yp (ha.trans_le hz))
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hx.le.trans hz)),
    mul_le_mul_of_nonneg_left o (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hx.le))
      (sub_nonneg.mpr (hy.le.trans hz)))]

end Rati.Math.Tent
