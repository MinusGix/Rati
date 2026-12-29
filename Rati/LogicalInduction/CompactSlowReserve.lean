/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSlowGrid

/-!
# A quadratic capital barrier with a declining cash reserve

The mean cost of the two possible moves is quadratic in the mesh.
At a change of scale the reserve must also pay to return to zero.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slow

open BooleanFrontier
open Universal

variable {n b t : ℕ} {p : Unit → ℚ} {a : Gamble Unit ℚ}

def reserve (b t : ℕ) : ℚ := (4 - t * mesh b) / scale b

def limit (b t : ℕ) (x : ℚ) := 1 - reserve b t - scale b * x^2

def barrier (n : ℕ) (p : Unit → ℚ) := limit (block n) (tick n) (coord (block n) p)

theorem remaining (h : t < span b) : 3 / scale b ≤ reserve b t := by
  have le := mul_le_mul_of_nonneg_right
    (show (t : ℚ) ≤ span b by exact_mod_cast h.le) (mesh_pos b).le
  rw [mesh_span] at le
  exact div_le_div_of_nonneg_right (by linarith only [le]) (scale_pos _).le

theorem limit_le (h : t < span b) (x) : limit b t x ≤ 1 := by
  have pos := scale_pos b
  have r : 0 ≤ reserve b t := (show 0 ≤ 3 / scale b by positivity).trans (remaining h)
  exact (sub_le_self _ (mul_nonneg pos.le (sq_nonneg x))).trans (sub_le_self _ r)

theorem reachable {x} (h : t < span b) (pos : 0 ≤ limit b t x) : |x| ≤ 1 / 4 := by
  have big := scale_min b
  have r : 0 ≤ reserve b t := (show 0 ≤ 3 / scale b by positivity).trans (remaining h)
  unfold limit at pos
  have le : 16 * x ^ 2 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right big (sq_nonneg x), pos, r]
  exact abs_le.mpr ⟨by nlinarith only [le, sq_nonneg (x + 1 / 4)],
    by nlinarith only [le, sq_nonneg (x - 1 / 4)]⟩

theorem released (b t) :
    reserve b (t + 1) + scale b * (mesh b)^2 = reserve b t := by
  have pos := scale_pos b
  unfold reserve mesh
  push_cast
  field_simp
  ring

theorem either_step {x y z : ℚ} (le : y + z * x ≤ limit b t x) :
    y + z * (x + mesh b) ≤ limit b (t + 1) (x + mesh b) ∨
    y + z * (x - mesh b) ≤ limit b (t + 1) (x - mesh b) := by
  unfold limit at le ⊢
  by_contra! bad
  linarith only [bad.1, bad.2, le, released b t]

theorem reset {x y z : ℚ} (h : t < span b) (slope : |z| ≤ 2)
    (le : y + z * x ≤ limit b t x) : y ≤ limit (b + 1) 0 0 := by
  have pos := scale_pos b
  have lower : 0 ≤ 1 / scale b + z * x + scale b * x^2 := by
    apply nonneg_of_mul_nonneg_right _ pos
    rw [mul_add, mul_add, mul_one_div, div_self pos.ne']
    have sz := abs_le.mp slope
    nlinarith only [sq_nonneg (z + 2 * scale b * x), mul_nonneg
      (show 0 ≤ 2 + z by linarith only [sz.1]) (sub_nonneg.mpr sz.2)]
  have next : limit (b + 1) 0 0 = 1 - 2 / scale b := by
    simp [limit, reserve, scale_succ]
    ring
  rw [next]
  unfold limit at le
  have r := remaining h
  simp only [div_eq_mul_inv] at lower r ⊢
  linarith only [le, lower, r]

end Slow

end Rati.LogicalInduction.Compact
