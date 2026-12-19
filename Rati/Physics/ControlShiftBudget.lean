/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlShiftCost
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# When the first columns can be changed for free

With m requests, if every suffix at a boundary is already different,
so is every longer suffix. Otherwise shorter suffixes need at most m−1
states per layer. These two facts give an exact range in which every
entry before that boundary can be set without checking the other rows.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Shift

open Finset

variable {n d : ℕ} {Q : Type} [Fintype Q]

theorem width_antitone (f : Q → Fin n → Fin n) : Antitone (width f) := by
  intro i j le
  let s := univ.image fun q => (List.ofFn (f q)).drop i
  have eq : univ.image (fun q => (List.ofFn (f q)).drop j) =
      s.image (fun v => v.drop (j - i)) := by
    simp only [s, image_image, Function.comp_def, List.drop_drop, Nat.add_sub_of_le le]
  unfold width
  rw [eq]
  exact card_image_le

theorem width_last [Nonempty Q] (f : Q → Fin n → Fin n) : width f n = 1 :=
  le_antisymm ((width_one_iff _ _).mpr fun _ _ j hj => (j.isLt.not_ge hj).elim) (width_pos f _)

theorem cost_le (f : Q → Fin n → Fin n) : cost f ≤ Fintype.card Q * n + 1 := by
  rw [cost, sum_range_succ]
  refine Nat.add_le_add ?_ ((width_one_iff _ _).mpr fun _ _ j hj => (j.isLt.not_ge hj).elim)
  have s := sum_le_card_nsmul (range n) (width f) (Fintype.card Q) (fun i _ => width_le f i)
  rw [Nat.mul_comm]
  simpa using s

private theorem layer_sum (c e : ℕ) (he : e ≤ n) :
    (∑ i ∈ range n, (c + if i < e then 1 else 0)) = c * n + e := by
  have eq : {i ∈ range n | i < e} = range e := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [sum_add_distrib, ← card_filter, eq, Nat.mul_comm]
  simp

/-- If two rows agree from e on, no matter how the earlier columns
are set, the cost is at most (m−1)n + e + 1. -/
theorem repeated_suffix {f : Q → Fin n → Fin n} {e : ℕ} (he : e ≤ n)
    (repeatRow : width f e < Fintype.card Q) :
    cost f ≤ (Fintype.card Q - 1) * n + e + 1 := by
  rw [cost, sum_range_succ, ← layer_sum _ _ he]
  refine Nat.add_le_add (sum_le_sum ?_)
    ((width_one_iff _ _).mpr fun _ _ j hj => (j.isLt.not_ge hj).elim)
  intro i _
  split
  · have := width_le f i
    omega
  · have := width_antitone f (by omega : e ≤ i)
    omega

/-- At budget (m−1)n + e + 1 the first e columns are unrestricted
individually, even with the entire rest of the table prescribed. -/
theorem prefix_free {f g : Q → Fin n → Fin n} {e k : ℕ}
    (room : (Fintype.card Q - 1) * n + e + 1 ≤ k) (ok : cost f ≤ k)
    (agree : ∀ q (j : Fin n), e ≤ j.val → f q j = g q j) : cost g ≤ k := by
  by_cases large : n ≤ e
  · have le : Fintype.card Q * n ≤ (Fintype.card Q - 1) * n + n := by
      simpa only [Nat.add_mul, one_mul] using
        Nat.mul_le_mul_right n (by omega : Fintype.card Q ≤ Fintype.card Q - 1 + 1)
    have := cost_le g
    omega
  have same (i) (le : e ≤ i) : width f i = width g i := by
    unfold width
    have eq : (fun q => (List.ofFn (f q)).drop i) = fun q => (List.ofFn (g q)).drop i :=
      funext fun q => (suffix_eq_iff ..).mpr fun j hj => agree q j (le.trans hj)
    rw [eq]
  by_cases repeatRow : width g e < Fintype.card Q
  · exact (repeated_suffix (by omega) repeatRow).trans room
  · refine le_trans (sum_le_sum ?_) ok
    intro i _
    by_cases le : e ≤ i
    · exact (same i le).ge
    · have up := width_antitone f (by omega : i ≤ e)
      rw [same e le_rfl] at up
      exact (width_le g i).trans ((le_of_not_gt repeatRow).trans up)

end Rati.Physics.EditAction.Shift
