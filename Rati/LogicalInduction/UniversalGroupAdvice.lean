/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupCriterion
import Rati.LogicalInduction.UniversalGroupCoarsen
import Rati.LogicalInduction.UniversalGroupTrial

/-!
# Necessity of one common grouping across markets

The learner sees the target and is told no support law. A countable
menu of such learners is allowed, with an index chosen separately
for every law before the target is chosen. The laws covered by a
single test of one learner admit a common bound. There are countably
many tests and learners, so a single grouping works across all laws,
with a possibly different bound for each law.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}

variable {C E : Set (Set (Finset ℕ))} {D : (ℕ → R) → Market ℕ R} {ι : Type*}

theorem Common.cover (h : Common C) (sub : ∀ S ∈ E, ∃ T ∈ C, S ⊆ T) : Common E := by
  obtain ⟨block, finite, bound⟩ := h
  refine ⟨block, finite, fun S hS => ?_⟩
  obtain ⟨T, hT, incl⟩ := sub S hS
  obtain ⟨K, cap⟩ := bound T hT
  exact ⟨K, fun _ hF => cap _ (incl hF)⟩

/-- All supports passing a single test, down to their smallest subsets. -/
def Trial.supports (a : Trial) (D : (ℕ → R) → Market ℕ R) : Set (Finset ℕ) :=
  {F | ∀ G ⊆ F, a.Pass D G}

variable [Archimedean R]

theorem Trial.grouped (a : Trial) (loc : Local D) : Grouped (a.supports D) := by
  by_cases h : (a.supports D).Nonempty
  · have each (F) (hF : Allowed (a.supports D) F) : a.Pass D F := by
      obtain ⟨G, ok, sub⟩ := hF
      exact ok F sub
    exact grouped_of_uniform_nonempty h
      ⟨a.run D, a.steps, a.start, _, a.cap, Coding.mass_pos R a.steps,
        a.depends loc, fun F hF => (each F hF).1, fun F hF => (each F hF).2⟩
  exact ⟨id, fun b => ⟨b + 1, fun _ eq => Nat.lt_succ_of_le eq.le⟩,
    0, fun _ hF => (h ⟨_, hF⟩).elim⟩

/-- All supports of any one law handled by D occur in a single test. -/
theorem trial_of_learns (loc : Local D) (learn : Learns S D) :
    ∃ a : Trial, S ⊆ a.supports D := by
  have base : S.Nonempty := (constants_iff.mp ⟨D, loc, learn⟩).1
  have box := boxes (R := R) S
  obtain ⟨a, good⟩ := Trial.exists_of_codes base
    (fun i => ⟨_, available base i⟩) (coordinate S) loc
    (fun x => learn _ (Coding.safe_on base (fun _ => Set.Subset.rfl) box.cube box.symm x))
  exact ⟨a, fun F hF G sub => good G ⟨F, hF, sub⟩⟩

/-- The laws successfully handled by a single local learner form a
countable union of subfamilies with a common overlap bound. -/
theorem common_of_local (loc : Local D) (all : ∀ S ∈ C, Learns S D) : Common C := by
  have cover := common_range (fun a : Trial => a.grouped loc)
  apply cover.cover
  intro S hS
  obtain ⟨a, incl⟩ := trial_of_learns loc (all S hS)
  exact ⟨_, Set.mem_range_self a, incl⟩

/-- Messages can depend on the entire law, with no restrictions on
how the learner and the message are computed. -/
theorem common_of_advice [Countable ι] (learners : ι → (ℕ → R) → Market ℕ R)
    (loc : ∀ a, Local (learners a)) (all : ∀ S ∈ C, ∃ a, Learns S (learners a)) :
    Common C := by
  let laws (a) := {S | Learns S (learners a)}
  have each (a) : Common (laws a) := common_of_local (loc a) (fun _ h => h)
  exact (Common.iUnion each).mono (fun S hS => Set.mem_iUnion.mpr (all S hS))

end Rati.LogicalInduction.Universal.Groups
