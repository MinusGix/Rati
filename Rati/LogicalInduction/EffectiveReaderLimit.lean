/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.Finite

/-!
# Consistent binary answers from finite tests

An answer vector on each finite list can vary with the entire list.
A single vector has the property that any finite part of it agrees
with some sufficiently large instance of the original answers.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Effective

open Filter

/-- A cluster point in the space of binary answer vectors. -/
theorem consistent_answers {ι : Type*} (answer : Finset ι → ι → Bool) :
    ∃ v : ι → Bool, ∀ S : Finset ι, ∃ T : Finset ι, S ⊆ T ∧ ∀ i ∈ S, answer T i = v i := by
  classical
  let u := Ultrafilter.of (atTop : Filter (Finset ι))
  have each (i : ι) : ∃ b : Bool, ∀ᶠ T in (u : Filter (Finset ι)), answer T i = b := by
    rcases u.mem_or_compl_mem {T | answer T i = true} with yes | no
    · exact ⟨true, yes⟩
    refine ⟨false, ?_⟩
    have h : ∀ᶠ T in (u : Filter (Finset ι)), answer T i ≠ true := no
    exact h.mono fun _ h => Bool.eq_false_of_not_eq_true h
  choose v agree using each
  refine ⟨v, fun S => ?_⟩
  have large : ∀ᶠ T in (u : Filter (Finset ι)), S ⊆ T :=
    (eventually_finset_atTop_subset S).filter_mono (Ultrafilter.of_le _)
  have all : ∀ᶠ T in (u : Filter (Finset ι)), ∀ i ∈ S, answer T i = v i :=
    (eventually_all_finset S).mpr fun i _ => agree i
  exact (large.and all).exists

end Rati.LogicalInduction.Universal.Effective
