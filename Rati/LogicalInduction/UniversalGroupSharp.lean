/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffective
import Rati.LogicalInduction.UniversalGroupNoWait
import Rati.LogicalInduction.UniversalGroupPairs

/-!
# Two primitive recursive labelings with different reconstruction behavior

For both labelings, each group is finite and its final index has no
computable bound in terms of the label. In the first market every
computable schedule splits some allowed support into arbitrarily many
pieces. In the second, the schedule can ignore the labels altogether.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Nat.Partrec (Code)
open Challenge

theorem Program.no_programs (ask publish : Code) :
    ¬ Program.Succeeds (oneBlock label) ask publish := by
  intro success
  obtain ⟨a, c, pass, wait⟩ := Program.wait_of_success success ⟨_, full_oneBlock _ 0⟩
  exact Trial.no_wait pass c wait

theorem Challenge.splits {b : ℕ → ℕ} (comp : Computable b) (late : ∀ j, j < b j) (K : ℕ) :
    ∃ F ∈ oneBlock label, K < (F.image b).card := by
  by_contra! bound
  have grouping : EffectiveGrouping (oneBlock label) := ⟨b, comp, late, K, bound⟩
  obtain ⟨ask, publish, success⟩ := (grouping.scan ⟨_, full_oneBlock _ 0⟩).succeeds
  exact Program.no_programs ask publish success

/-- Even a primitive recursive bound on the size of each named group
does not suffice for an adaptive exact reader on constant targets. -/
theorem Program.effective_separation :
    Primrec label ∧
    (∀ a, ∃ F : Finset ℕ, (∀ j, j ∈ F ↔ label j = a) ∧ F.card ≤ a + 1) ∧
    (∃ D, (Refresh.coordinates ℚ).Decodes (stream ℚ (oneBlock label)) eval D) ∧
    ¬ Program.Effective (oneBlock label) :=
  ⟨label_prim, fiber_bound, (grouped_oneBlock Challenge.finite).decodes ⟨_, full_oneBlock _ 0⟩,
    fun ⟨ask, publish, ok⟩ => Program.no_programs ask publish ok⟩

/-- There need not be a computable last-index bound for the given
labels, even when the full noisy reconstruction problem is solvable. -/
theorem Program.pairs_scan :
    Primrec pairs ∧ (∀ F ∈ oneBlock pairs, F.card ≤ 2) ∧
    (¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ a j, pairs j = a → j < f a) ∧
    Program.Scan (stream ℚ (oneBlock pairs)) :=
  ⟨pairs_prim, pairs_small, pairs_no_computable_end,
    (EffectiveGrouping.of_bounded_size pairs_small).scan ⟨_, full_oneBlock _ 0⟩⟩

end Rati.LogicalInduction.Universal.Groups
