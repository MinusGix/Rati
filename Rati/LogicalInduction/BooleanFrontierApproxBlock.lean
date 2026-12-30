/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontierApproxThreshold

/-!
# A redundant Boolean encoding of a single Boolean equivalence

For precision 1/d use 9d slots. A cyclic shift chooses d slots to copy
the bit, 4d to pay zero, and 4d to pay one. Allow one arbitrary override.
The sum of all slots still recovers the bit with error at most 1/d after
subtracting 4d and dividing by d.

Couple two copies using the same uniformly random shift. The first uses
no override. The second changes one uniformly random slot to a prescribed
bit. At each slot the chance of inheriting a changed input is just 1/9.
The override gives a definite gain in the prescribed direction.
-/

namespace Rati.LogicalInduction.BooleanFrontier.Approx

open Finset

abbrev Color := Fin 9
abbrev Slot (d : ℕ) := Color × Fin d
abbrev Seed (d : ℕ) := Color × Slot d

def size (d : ℕ) : ℚ := 9 * d

theorem size_pos (d : ℕ) [NeZero d] : 0 < size d := by
  have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  unfold size
  positivity

def dist (x y : Bool) : ℚ := |bit x - bit y|
def gain (target x y : Bool) : ℚ := if target then bit y - bit x else bit x - bit y

theorem bit_unit (x) : 0 ≤ bit x ∧ bit x ≤ 1 := by cases x <;> decide +kernel
theorem dist_unit (x y) : 0 ≤ dist x y ∧ dist x y ≤ 1 := by cases x <;> cases y <;> decide +kernel

theorem dist_eq (x y u v : Bool) :
    dist (decide (x = y)) (decide (u = v)) ≤ dist x u + dist y v := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide +kernel

private theorem gain_ge (a x y) : -dist x y ≤ gain a x y := by
  cases a <;> cases x <;> cases y <;> decide +kernel

private theorem gain_target (a x) : gain a x a = dist x a := by
  cases a <;> cases x <;> decide +kernel

private def rotate (i : Color) : Color ≃ Color where
  toFun j := i + j
  invFun j := j - i
  left_inv := (by decide : ∀ i j : Color, i + j - i = j) i
  right_inv := (by decide : ∀ i j : Color, i + (j - i) = j) i

private def shade (i : Color) (x : Bool) : Bool :=
  if i = 0 then x else decide (i.val ≤ 4)

private theorem shade_sum (x) : ∑ i, bit (shade i x) = 4 + bit x := by
  cases x <;> decide +kernel

variable {d : ℕ}

private def raw (k : Slot d) (u : Color) (x : Bool) : Bool := shade (k.1 + u) x

private theorem raw_sum (u : Color) (x) :
    ∑ k : Slot d, bit (raw k u x) = (d : ℚ) * (4 + bit x) := by
  have comm : ∀ i j : Color, i + j = j + i := by decide
  rw [Fintype.sum_prod_type]
  simp only [raw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [← shade_sum]
  exact congrArg ((d : ℚ) * ·) (Fintype.sum_equiv (rotate u) _ _
    (fun i => by simp only [comm i u]; rfl))

private theorem raw_dist (k : Slot d) (x y) :
    ∑ u, dist (raw k u x) (raw k u y) = dist x y := by
  change ∑ u, dist (shade (rotate k.1 u) x) (shade (rotate k.1 u) y) = _
  rw [(rotate k.1).sum_comp (fun i => dist (shade i x) (shade i y))]
  cases x <;> cases y <;> decide +kernel

private theorem raw_gain (k : Slot d) (x a) :
    4 ≤ ∑ u, dist (raw k u x) a := by
  change 4 ≤ ∑ u, dist (shade (rotate k.1 u) x) a
  rw [(rotate k.1).sum_comp (fun i => dist (shade i x) a)]
  cases x <;> cases a <;> decide +kernel

private theorem raw_cost (k : Slot d) (x a) :
    ∑ u, dist (raw k u x) a ≤ 5 := by
  change (∑ u, dist (shade (rotate k.1 u) x) a) ≤ 5
  rw [(rotate k.1).sum_comp (fun i => dist (shade i x) a)]
  cases x <;> cases a <;> decide +kernel

/-- Only the selected slot may be changed, and only if a target is specified. -/
def output (a : Option Bool) (k : Slot d) (z : Seed d) (x : Bool) : Bool :=
  if z.2 = k then a.getD (raw k z.1 x) else raw k z.1 x

theorem total_error (a : Slot d → Option Bool) (z : Seed d) (x) :
    |(∑ k, bit (output (a k) k z x)) - (d : ℚ) * (4 + bit x)| ≤ 1 := by
  rw [← raw_sum z.1 x, ← sum_sub_distrib, sum_eq_single_of_mem z.2 (mem_univ _)]
  · exact (dist_unit ..).2
  intro k _ ne
  simp [output, ne.symm]

private theorem override_sum (k : Slot d) (a : Bool) (u : Color) (x) (f : Bool → ℚ) :
    ∑ t, f (output (some a) k (u, t) x) = f a + (size d - 1) * f (raw k u x) := by
  let r := raw k u x
  have eq (t) : f (output (some a) k (u, t) x) =
      (if t = k then f a - f r else 0) + f r := by
    by_cases e : t = k <;> simp [e, r, output]
  simp only [eq, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_ite_eq']
  simp [size, Slot, Color, r]
  ring

/-- Joint estimates for a single slot of the two coupled blocks. -/
theorem block_bounds (k : Slot d) (a x y : Bool) :
    (∑ z : Seed d, dist (output none k z x) (output (some a) k z y))
        ≤ 5 + size d * dist x y ∧
    4 - size d * dist x y ≤
      ∑ z : Seed d, gain a (output none k z x) (output (some a) k z y) := by
  have baseline (z : Seed d) : output none k z x = raw k z.1 x := by simp [output]
  have size_ge : 1 ≤ size d := by
    have h : 1 ≤ d := (Nat.zero_le _).trans_lt k.2.isLt
    unfold size
    linarith [show (1 : ℚ) ≤ d by exact_mod_cast h]
  constructor
  · calc
      _ = ∑ u : Color, ∑ t, dist (raw k u x) (output (some a) k (u, t) y) := by
        simp only [Fintype.sum_prod_type, baseline]
      _ ≤ ∑ u : Color, (dist (raw k u x) a + size d * dist (raw k u x) (raw k u y)) := by
        refine sum_le_sum fun u _ => ?_
        rw [override_sum k a u y (dist (raw k u x))]
        linarith only [(dist_unit (raw k u x) (raw k u y)).1]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, raw_dist]
        exact add_le_add_left (raw_cost k x a) _
  calc
    _ ≤ ∑ u : Color, (dist (raw k u x) a - size d * dist (raw k u x) (raw k u y)) := by
      rw [sum_sub_distrib, ← mul_sum, raw_dist]
      exact sub_le_sub_right (raw_gain k x a) _
    _ ≤ ∑ u : Color, ∑ t, gain a (raw k u x) (output (some a) k (u, t) y) := by
      refine sum_le_sum fun u _ => ?_
      rw [override_sum k a u y (gain a (raw k u x)), gain_target]
      have le := mul_le_mul_of_nonneg_left (gain_ge a (raw k u x) (raw k u y))
        (sub_nonneg.mpr size_ge)
      linarith only [le, (dist_unit (raw k u x) (raw k u y)).1]
    _ = _ := by simp only [Fintype.sum_prod_type, baseline]

end Rati.LogicalInduction.BooleanFrontier.Approx
