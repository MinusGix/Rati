/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPairCode

/-!
# Meeting countably many requests

Take the union of an increasing sequence of partial codes. Include
a task for every key, to ensure that all keys are eventually assigned.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace PairCode

variable {K J : Type*}

variable [Countable K] [Countable J]

open Part

theorem exists_pair (req : J → Request K) :
    ∃ f : K → Label, Function.Injective f ∧ ∀ j, (req j).Fresh → (req j).Met f := by
  classical
  let Task := Option (K ⊕ J)
  obtain ⟨schedule, every⟩ := exists_surjective_nat Task
  let done (t : Part K) (job : Task) : Prop := match job with
    | none => True
    | some (.inl x) => x ∈ t.used
    | some (.inr j) => (req j).Fresh → ∃ F ∈ (req j).options,
        ∀ x ∈ F, x ∈ t.used ∧ t.label x (req j).side = (req j).want x
  have one (s : Part K) (job : Task) : ∃ t, Extends s t ∧ done t job := by
    rcases job with _ | (x | j)
    · exact ⟨s, .refl _, trivial⟩
    · by_cases hit : x ∈ s.used
      · exact ⟨s, .refl _, hit⟩
      obtain ⟨t, ext, new⟩ := s.assign false (fun _ => 0) {x} (by simp [hit])
      exact ⟨t, ext, (new x (mem_singleton_self _)).1⟩
    exact s.meet _
  choose next extends' gets using one
  let stage : ℕ → Part K := Nat.rec (.empty K) (fun n s => next s (schedule n))
  have step (n) : Extends (stage n) (stage (n+1)) := extends' _ _
  have grows (n m) (le : n ≤ m) : Extends (stage n) (stage m) := by
    induction m, le using Nat.le_induction with
    | base => exact .refl _
    | succ i _ ih => exact ih.trans (step i)
  have all (job : Task) : ∃ n, done (stage n) job := by
    obtain ⟨n, rfl⟩ := every job
    exact ⟨n+1, gets (stage n) (schedule n)⟩
  have each (x : K) : ∃ n, x ∈ (stage n).used := all (some (.inl x))
  choose birth mem using each
  let label (x : K) := (stage (birth x)).label x
  have fixed (n x) (hx : x ∈ (stage n).used) : label x = (stage n).label x := by
    rcases le_total (birth x) n with le | le
    · exact ((grows _ _ le).2 _ (mem x)).symm
    exact (grows _ _ le).2 _ hx
  refine ⟨label, ?_, fun j fresh => ?_⟩
  · intro x y eq
    let n := max (birth x) (birth y)
    have hx : x ∈ (stage n).used := (grows _ n (le_max_left ..)).1 (mem x)
    have hy : y ∈ (stage n).used := (grows _ n (le_max_right ..)).1 (mem y)
    exact (stage n).inj hx hy ((fixed n x hx).symm.trans (eq.trans (fixed n y hy)))
  obtain ⟨n, hit⟩ := all (some (.inr j))
  obtain ⟨F, valid, ok⟩ := hit fresh
  exact ⟨F, valid, fun x hx => (congrFun (fixed n x (ok x hx).1) _).trans (ok x hx).2⟩

end PairCode

end Rati.LogicalInduction.Compact
