/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPairCheck
public import Rati.Physics.ControlMarkCompute

/-!
# Reconstructing physical splits by propagation

A triple (x,y,z) records that any physical lift must return z on x,y.
Begin at the diagonal. Propagate forwards by locality. To go backwards
require z to lie in all output marks specified by the proposed selector.
A common mark makes the edit injective there. If the pair criterion
holds, a valid lift must be fully recovered. Test the resulting candidate
against the original edits and the requested action on marks.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded Propagate

variable {X A : Type} (E : EditAction X A) [Fintype X] [DecidableEq X]
    (alphabet : List A) (all : ∀ a, a ∈ alphabet)
    (c : E.Token alphabet → E.Token alphabet → E.Token alphabet)

def triples : EditAction (X × X × X) A :=
  ⟨fun t a => (E.move t.1 a, E.move t.2.1 a, E.move t.2.2 a)⟩

def permitted : Finset (X × X × X) :=
  let rows := E.requirements alphabet c
  Finset.univ.filter fun z => satisfies rows z.1 z.2.1 z.2.2

def seeds (X : Type) [Fintype X] [DecidableEq X] : Finset (X × X × X) :=
  Finset.univ.image fun x => (x, x, x)

variable [DecidableEq A]

def forced := closure E.triples alphabet (E.permitted alphabet c) (seeds X)

include all

variable {E} {d : X → X → X}

theorem forced_of_lift (pairs : E.Diagonal) (h : E.actions.Split d)
    (eq : combineMarks h = E.interpret alphabet all c) :
    ∀ x y, (x, y, d x y) ∈ E.forced alphabet c := by
  apply E.diagonal_iff.mp pairs (fun x y => (x, y, d x y) ∈ E.forced alphabet c)
  · intro x
    rw [h.diag]
    exact starts E.triples _ _ (seeds X) (by simp [seeds])
  · intro x y a
    have move : E.move (d x y) a = d (E.move x a) (E.move y a) := h.preserve [a] () x y
    rw [← move]
    exact ⟨fun t => forward E.triples _ _ all _ t a,
      backward E.triples _ _ all _ (x := (x, y, d x y))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (E.projects_iff alphabet all c h).mpr eq x y⟩)
        (a := a)⟩

theorem forced_unique (covered : E.Covered) (h : E.actions.Split d)
    (eq : combineMarks h = E.interpret alphabet all c) (x y z : X)
    (mem : (x, y, z) ∈ E.forced alphabet c) : z = d x y := by
  apply invariant E.triples alphabet (E.permitted alphabet c) all (seeds X)
    (fun t => t.2.2 = d t.1 t.2.1) _ _ _ (x, y, z) mem
  · simp [seeds, h.diag]
  · rintro ⟨u, v, r⟩ (same : r = d u v) a
    subst r
    exact h.preserve [a] () u v
  · rintro ⟨u, v, r⟩ ok a next
    obtain ⟨b, hu⟩ := covered.mark u
    obtain ⟨e, hv⟩ := covered.mark v
    have hr : r ∈ (combineMarks h b e).val := by
      rw [eq]
      exact (E.allowed_iff alphabet all c u v r).mp (Finset.mem_filter.mp ok).2 b e hu hv
    exact ((combineMarks h b e).reflect hr ⟨u, hu, v, hv, rfl⟩ [a]).mpr
      (next.trans (h.preserve [a] () u v).symm)

omit all [DecidableEq A] in
/-- Use x as a fallback only when the table is incomplete or inconsistent. -/
def lookup (table : Finset (X × X × X)) (x y : X) : X :=
  if h : ∃ z, (x, y, z) ∈ table ∧ ∀ u, (x, y, u) ∈ table → u = z then
    Finset.choose (fun z => (x, y, z) ∈ table) Finset.univ
      (by simpa [ExistsUnique] using h)
  else x

variable (E)

def candidate : Plant.Compute.Saved X (X → X) :=
  let table := E.forced alphabet c
  Plant.Compute.cache (lookup table)

variable {E}

theorem candidate_eq (pairs : E.Diagonal) (covered : E.Covered)
    (h : E.actions.Split d) (eq : combineMarks h = E.interpret alphabet all c) :
    (E.candidate alphabet c).read = d := by
  simp only [candidate, Plant.Compute.cache_eq]
  funext x y
  unfold lookup
  split
  · exact forced_unique alphabet all c covered h eq x y _
      (Finset.choose_property (fun z => (x, y, z) ∈ E.forced alphabet c) _ _)
  · rename_i impossible
    exact (impossible ⟨_, forced_of_lift alphabet all c pairs h eq x y,
      forced_unique alphabet all c covered h eq x y⟩).elim

variable (E)

/-- Pass the table as an argument, so the expensive computation that
produced it is executed only once. -/
@[noinline] def verifyPick (rows : Finset (Finset X × Finset X × Finset X))
    (pick : X → X → X) : Option (X → X → X) :=
  if (∀ x y, satisfies rows x y (pick x y) = true) ∧
      (E.actionTest alphabet all).accepts pick = true then some pick else none

/-- Test a single candidate, with no enumeration of physical selectors. -/
def recover? : Option (X → X → X) :=
  E.verifyPick alphabet all (E.requirements alphabet c) (E.candidate alphabet c).read

/-- An accepted candidate is a lift without any further assumptions. -/
theorem recover_sound (d : X → X → X) (ok : E.recover? alphabet all c = some d) :
    ∃ h : E.actions.Split d, combineMarks h = E.interpret alphabet all c := by
  simp only [recover?, verifyPick] at ok
  split at ok
  · rename_i cond
    obtain rfl := Option.some.inj ok
    have h := ((E.actionTest alphabet all).correct _).mp cond.2
    exact ⟨h, (E.projects_iff alphabet all c h).mp cond.1⟩
  · contradiction

theorem recover_iff (pairs : E.Diagonal) (covered : E.Covered) (d : X → X → X) :
    E.recover? alphabet all c = some d ↔
      ∃ h : E.actions.Split d, combineMarks h = E.interpret alphabet all c := by
  refine ⟨E.recover_sound alphabet all c d, ?_⟩
  rintro ⟨h, eq⟩
  simp only [recover?, verifyPick]
  split
  · exact congrArg some (candidate_eq alphabet all c pairs covered h eq)
  · rename_i fail
    apply False.elim
    apply fail
    rw [candidate_eq alphabet all c pairs covered h eq, (E.actionTest alphabet all).correct]
    exact ⟨(E.projects_iff alphabet all c h).mpr eq, h⟩

/-- Complete even when the two sufficient conditions fail. In that case
fall back to testing the physical splits from the transformation table. -/
def lifts (base : X) : Finset (X → X → X) :=
  if E.allCovered alphabet && E.checkPairs alphabet then
    (E.recover? alphabet all c).toFinset
  else
    let rows := E.requirements alphabet c
    ((E.actionTest alphabet all).splits base).filter fun d =>
      ∀ x y, satisfies rows x y (d x y) = true

theorem mem_lifts (base : X) (d : X → X → X) :
    d ∈ E.lifts alphabet all c base ↔
      ∃ h : E.actions.Split d, combineMarks h = E.interpret alphabet all c := by
  unfold lifts
  split
  · rename_i yes
    obtain ⟨cov, pair⟩ := Bool.and_eq_true_iff.mp yes
    rw [Option.mem_toFinset]
    exact E.recover_iff alphabet all c ((E.checkPairs_iff alphabet all).mp pair)
      ((E.covered_iff alphabet all).mpr cov) d
  · rw [Finset.mem_filter, (E.actionTest alphabet all).mem_splits]
    exact ⟨fun ⟨h, ok⟩ => ⟨h, (E.projects_iff alphabet all c h).mp ok⟩,
      fun ⟨h, ok⟩ => ⟨h, (E.projects_iff alphabet all c h).mpr ok⟩⟩

end Rati.Physics.EditAction
