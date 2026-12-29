/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the maximal members of a family of nonempty sets
-/

public section
namespace Rati.Math

variable {Θ : Type*} [Fintype Θ] {H : Finset Θ → Prop} {k : ℕ}

/-- The maximal members of any set family form an antichain. -/
theorem maximal_bound (H : Finset Θ → Prop) :
    Nat.card {S // Maximal H S} ≤ (Fintype.card Θ).choose (Fintype.card Θ / 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply IsAntichain.sperner
  intro S h T l e k
  have a := (Finset.mem_filter.mp h).2
  have b := (Finset.mem_filter.mp l).2
  exact e (le_antisymm k (a.le_of_ge b.1 k))

theorem maximal_count (h : ∀ S, H S ↔ S.Nonempty ∧ S.card ≤ k)
    (p : 0 < k) (q : k ≤ Fintype.card Θ) :
    Nat.card {S // Maximal H S} = (Fintype.card Θ).choose k := by
  classical
  have e : Finset.univ.filter (Maximal H) = Finset.univ.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · intro a
      obtain ⟨l, b⟩ := (h _).mp a.1
      obtain ⟨T, c, d⟩ := Finset.exists_superset_card_eq b q
      have f := (h T).mpr ⟨l.mono c, d.le⟩
      exact congrArg Finset.card (le_antisymm c (a.le_of_ge f c)) |>.trans d
    intro a
    refine ⟨(h S).mpr ⟨Finset.card_pos.mp (a.symm ▸ p), a.le⟩, ?_⟩
    intro T b c
    exact (Finset.eq_of_subset_of_card_le c (((h T).mp b).2.trans_eq a.symm)).ge
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, e, Finset.card_powersetCard,
    Finset.card_univ]

end Rati.Math
