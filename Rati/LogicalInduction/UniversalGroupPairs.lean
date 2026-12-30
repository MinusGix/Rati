/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.UniversalGroupChallenge

/-!
# Pairs without computable deadlines

Keep the challenge rows of quota two and split every other row into singletons.
The number of coordinates in one group is uniformly bounded, but a program can
wait out any proposed computable deadline for its second coordinate.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Groups.Challenge

/-- Each row can produce at most one pair, with all other coordinates singletons. -/
def pairs (j : ℕ) : ℕ :=
  if j.unpair.1.unpair.2 = 2 then label j else 2 * j + 1

theorem pairs_prim : Primrec pairs := by
  have quota : Primrec fun j : ℕ => j.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp .unpair))
  exact Primrec.ite (Primrec.eq.comp quota (.const 2)) label_prim
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))

private theorem pairs_cover (a : ℕ) :
    ∃ F : Finset ℕ, (∀ j, pairs j = a → j ∈ F) ∧ F.card ≤ 2 := by
  rcases Nat.even_or_odd a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨F, mem, le⟩ := fiber_even i
    refine ⟨if i.unpair.2 = 2 then F else ∅, fun j eq => ?_, ?_⟩
    · rw [← two_mul, pairs] at eq
      split at eq
      · rename_i quota
        rw [row_of_even eq] at quota
        rw [ite_eq_left quota]
        exact (mem j).mpr eq
      · omega
    · split
      · omega
      · simp
  · refine ⟨{i}, fun j eq => Finset.mem_singleton.mpr ?_, by simp⟩
    unfold pairs at eq
    split at eq
    · exact slot_of_odd eq
    · omega

theorem pairs_finite (a : ℕ) : ∃ m, ∀ j, pairs j = a → j < m := by
  obtain ⟨F, mem, _⟩ := pairs_cover a
  exact ⟨F.sup Nat.succ, fun j h => Finset.le_sup (f := Nat.succ) (mem j h)⟩

theorem pairs_small (F : Finset ℕ) (h : (F.image pairs).card ≤ 1) : F.card ≤ 2 := by
  obtain ⟨a, sub⟩ := Finset.card_le_one_iff_subset_singleton.mp h
  obtain ⟨G, mem, le⟩ := pairs_cover a
  exact (Finset.card_le_card (show F ⊆ G from fun j hj =>
    mem j (Finset.mem_singleton.mp (sub (Finset.mem_image_of_mem _ hj))))).trans le

theorem pairs_no_computable_end :
    ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ a j, pairs j = a → j < f a := by
  apply no_computable_end_of_two
  intro i quota j eq
  rw [pairs, row_of_even eq, ite_eq_left quota, eq]

end Rati.LogicalInduction.Universal.Groups.Challenge
