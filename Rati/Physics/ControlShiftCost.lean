/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlShift
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The exact cost of programming a shift register

For each column, count the distinct rows visible from that column
onward. The sum of those counts, including the empty suffix, is the
minimum number of controller states. In particular a difference in a
late column is expensive, even if there are only two rows.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Finset

variable {n : ℕ} {A Q K : Type} [Fintype Q]

/-- Suffixes at different positions cannot be equal when all full
words have equal length. -/
theorem Driver.slots_eq_sum [DecidableEq A] (words : Q → List A)
    (len : ∀ q, (words q).length = n) :
    Driver.slots words = ∑ i ∈ range (n + 1),
      (univ.image fun q => (words q).drop i).card := by
  let layer (i) := univ.image fun q => (words q).drop i
  have all :
      (univ.biUnion fun q => (words q).tails.toFinset) = (range (n + 1)).biUnion layer := by
    ext v
    simp only [layer, mem_biUnion, mem_univ, true_and, List.mem_toFinset, List.mem_tails,
      mem_image, mem_range]
    constructor
    · rintro ⟨q, sub⟩
      exact ⟨(words q).length - v.length, by rw [len]; omega, q,
        (List.suffix_iff_eq_drop.mp sub).symm⟩
    · rintro ⟨i, _, q, rfl⟩
      exact ⟨q, List.drop_suffix _ _⟩
  have disjoint : (↑(range (n + 1)) : Set ℕ).PairwiseDisjoint layer := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro l hl hr
    obtain ⟨p, _, eq⟩ := mem_image.mp hl
    obtain ⟨q, _, same⟩ := mem_image.mp hr
    have size := congrArg List.length (eq.trans same.symm)
    simp only [List.length_drop, len] at size
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  rw [Driver.slots, all, card_biUnion disjoint]

namespace Shift

variable (f : Q → Fin n → Fin n)

/-- Distinct remaining table contents starting at column i, numbered
from zero. The layer at n is the waiting state when there are requests. -/
def width (i : ℕ) := (univ.image fun q => (List.ofFn (f q)).drop i).card

def cost : ℕ := ∑ i ∈ range (n + 1), width f i

theorem cost_eq : cost f = Driver.slots (fun q => List.ofFn (f q)) :=
  (Driver.slots_eq_sum _ (fun _ => List.length_ofFn)).symm

theorem installed_iff_cost [Nontrivial (Fin n)] (K : Type) [Fintype K] :
    (edits n).Installed step Prod.snd f K ↔ cost f ≤ Fintype.card K := by
  rw [installed_iff, Driver.pool_iff_slots, cost_eq]

theorem suffix_eq_iff (g h : Fin n → Fin n) (i : ℕ) :
    (List.ofFn g).drop i = (List.ofFn h).drop i ↔ ∀ j : Fin n, i ≤ j.val → g j = h j := by
  constructor
  · intro eq j hj
    have atJ := List.getElem_of_eq eq (i := j.val - i) (by
      rw [List.length_drop, List.length_ofFn]; omega)
    simp only [List.getElem_drop, List.getElem_ofFn] at atJ
    simpa only [Nat.add_sub_of_le hj, Fin.eta] using atJ
  · intro agree
    apply List.ext_getElem (by simp)
    intro j hj hk
    rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    exact agree _ (Nat.le_add_right _ _)

theorem width_one_iff (i : ℕ) :
    width f i ≤ 1 ↔ ∀ q r, ∀ j : Fin n, i ≤ j.val → f q j = f r j := by
  rw [width, card_le_one]
  constructor
  · intro le q r
    exact (suffix_eq_iff ..).mp (le _ (mem_image_of_mem _ (mem_univ q)) _
      (mem_image_of_mem _ (mem_univ r)))
  · intro agree _ l _ h
    obtain ⟨q, _, rfl⟩ := mem_image.mp l
    obtain ⟨r, _, rfl⟩ := mem_image.mp h
    exact (suffix_eq_iff ..).mpr (agree q r)

theorem width_pos [Nonempty Q] (i : ℕ) : 0 < width f i :=
  Finset.Nonempty.card_pos (univ_nonempty.image _)

theorem width_le (i : ℕ) : width f i ≤ Fintype.card Q := Finset.card_image_le

/-- Count one state per layer plus a second state in the first d layers. -/
private theorem count {d : ℕ} (bound : d ≤ n + 1) :
    (∑ i ∈ range (n + 1), (1 + if i < d then 1 else 0)) = n + 1 + d := by
  have eq : {i ∈ range (n + 1) | i < d} = range d := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [sum_add_distrib, ← card_filter, eq]
  simp

theorem base_bound [Nonempty Q] : n + 1 ≤ cost f := by
  have le : (∑ _i ∈ range (n + 1), 1) ≤ cost f := sum_le_sum fun i _ => width_pos f i
  simpa using le

/-- A difference at j needs a second state in every layer up through j. -/
theorem cost_lower {q r : Q} {j : Fin n} (diff : f q j ≠ f r j) :
    n + 1 + (j.val + 1) ≤ cost f := by
  let _ : Nonempty Q := ⟨q⟩
  rw [← count (by omega : j.val + 1 ≤ n + 1)]
  apply sum_le_sum
  intro i _
  split
  · exact Nat.lt_of_not_ge fun le => diff ((width_one_iff _ _).mp le q r j (by omega))
  · exact width_pos f i

theorem cost_upper {d : ℕ} (bound : d ≤ n)
    (two : ∀ i, width f i ≤ 2)
    (agree : ∀ q r, ∀ j : Fin n, d ≤ j.val → f q j = f r j) : cost f ≤ n + 1 + d := by
  rw [← count (by omega : d ≤ n + 1)]
  apply sum_le_sum
  intro i _
  split
  · exact two i
  · exact (width_one_iff _ _).mpr fun q r j hj => agree q r j (by omega)

/-- If the last available column varies, there is no room for a third
distinct row at the initial layer. -/
theorem tight {q r : Q} {j : Fin n} (diff : f q j ≠ f r j)
    (small : cost f ≤ n + 1 + (j.val + 1)) : width f 0 ≤ 2 := by
  let _ : Nonempty Q := ⟨q⟩
  by_contra! big
  rw [← count (by omega : j.val + 1 ≤ n + 1)] at small
  refine (not_lt_of_ge small) (sum_lt_sum ?_ ⟨0, mem_range.mpr (by omega), by simpa⟩)
  intro i _
  split
  · exact Nat.lt_of_not_ge fun le => diff ((width_one_iff _ _).mp le q r j (by omega))
  · exact width_pos f i

/-- With two requests the memory bound is exactly a boundary between
independently programmable and common columns. -/
theorem pair_iff [Nontrivial (Fin n)] (f : Bool → Fin n → Fin n) {d : ℕ} (bound : d ≤ n) :
    (edits n).Installed step Prod.snd f (Fin (n + 1 + d)) ↔
      ∀ q r, ∀ j : Fin n, d ≤ j.val → f q j = f r j := by
  rw [installed_iff_cost, Fintype.card_fin]
  constructor
  · intro small q r j hj
    by_contra diff
    have := cost_lower f diff
    omega
  · exact cost_upper f bound (fun i => (width_le f i).trans (by simp))

end Shift
end Rati.Physics.EditAction
