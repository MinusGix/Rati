/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactReads

/-!
# Choosing an answer by a finite observation

On a countable set of coordinates a reply valid on some cylinder
around each input can be chosen locally. Use the first sufficiently
long prefix, with a common choice for the whole prefix. The number
of possible input values or output answers is unrestricted.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Reads

variable {C V X : Type*}

/-- A local choice is possible precisely when each input admits a
single answer valid on a whole neighborhood. -/
theorem choice_iff [Countable C] {R : (C → V) → X → Prop} :
    (∃ f, Reads f ∧ ∀ p, R p (f p)) ↔
      ∀ p : C → V, ∃ F : Finset C, ∃ x, ∀ q, (∀ c ∈ F, p c = q c) → R q x := by
  classical
  constructor
  · rintro ⟨f, read, ok⟩ p
    obtain ⟨F, eq⟩ := read p
    exact ⟨F, f p, fun q agree => by rw [eq q agree]; exact ok _⟩
  intro h
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat C
  let answers (p : C → V) (n : ℕ) : Set X :=
    {x | ∀ q, (∀ c, code c ≤ n → p c = q c) → R q x}
  have covers (p) : ∃ n, (answers p n).Nonempty := by
    obtain ⟨F, x, ok⟩ := h p
    exact ⟨F.sup code, x, fun q eq => ok q fun _ hc => eq _ (le_sup hc)⟩
  let first (p) := Nat.find (covers p)
  have enough (p) : (answers p (first p)).Nonempty := Nat.find_spec (covers p)
  let filled (p) : {s : Set X // s.Nonempty} := ⟨answers p (first p), enough p⟩
  let choose (s : {s : Set X // s.Nonempty}) := s.property.choose
  refine ⟨fun p => choose (filled p), ?_, fun p =>
    (enough p).choose_spec p fun _ _ => rfl⟩
  intro p
  have small := (range (first p + 1)).finite_toSet.preimage inj.injOn
  refine ⟨small.toFinset, fun q agree => congrArg choose (Subtype.ext ?_)⟩
  have same (n) (le : n ≤ first p) : answers p n = answers q n := by
    have matchOn (c) (hc : code c ≤ n) : p c = q c :=
      agree c (small.mem_toFinset.mpr (mem_range.mpr (Nat.lt_succ_of_le (hc.trans le))))
    ext x
    exact ⟨fun h y eq => h y fun c hc => (matchOn c hc).trans (eq c hc),
      fun h y eq => h y fun c hc => (matchOn c hc).symm.trans (eq c hc)⟩
  have le : first q ≤ first p :=
    Nat.find_min' (covers q) ((same _ le_rfl) ▸ enough p : (answers q (first p)).Nonempty)
  have ge : first p ≤ first q :=
    Nat.find_min' (covers p) (by rw [same _ le]; exact enough q)
  change answers p (first p) = answers q (first q)
  exact (same _ le_rfl).trans (congrArg (answers q) (le_antisymm ge le))

end Reads

end Rati.LogicalInduction.Compact
