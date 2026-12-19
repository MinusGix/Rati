/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPair
public import Rati.Physics.ControlSaturate
public import Rati.Physics.ControlMarkCheck
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod

/-!
# Checking the pair criterion

Propagate a set of possible starts along named edits and across the
edges for which backwards reasoning is allowed. Forward edges always
remain directed edits. Backward propagation is an inference about the
values of a relation, without assuming an inverse edit exists.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A] (E : EditAction X A)
    (alphabet : List A)

namespace Propagate

variable (back : Finset X)

def grow (s : Finset X) :=
  s ∪ (s.biUnion fun x => alphabet.toFinset.image (E.move x)) ∪
    back.filter fun x => ∃ a ∈ alphabet, E.move x a ∈ s

def closure (seed : Finset X) := Saturate.closure (grow E alphabet back) seed

omit [Fintype X] in
private theorem extends_set (s : Finset X) : s ⊆ grow E alphabet back s :=
  fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

theorem starts (seed : Finset X) : seed ⊆ closure E alphabet back seed :=
  Saturate.starts _ (extends_set E alphabet back) seed

theorem saturated (seed : Finset X) :
    grow E alphabet back (closure E alphabet back seed) = closure E alphabet back seed :=
  Saturate.saturated _ (extends_set E alphabet back) seed

variable (all : ∀ a, a ∈ alphabet)
include all

omit [Fintype X] in
theorem mem_grow (s : Finset X) (x : X) :
    x ∈ grow E alphabet back s ↔
      (x ∈ s ∨ ∃ y ∈ s, ∃ a, E.move y a = x) ∨ (x ∈ back ∧ ∃ a, E.move x a ∈ s) := by
  simp only [grow, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    List.mem_toFinset, all, true_and]

variable (seed : Finset X)

theorem forward {x} (hx : x ∈ closure E alphabet back seed) (a : A) :
    E.move x a ∈ closure E alphabet back seed := by
  rw [← saturated]
  exact (mem_grow _ _ _ all _ _).mpr (.inl (.inr ⟨x, hx, a, rfl⟩))

theorem backward {x} (ok : x ∈ back) {a : A} (hx : E.move x a ∈ closure E alphabet back seed) :
    x ∈ closure E alphabet back seed := by
  rw [← saturated]
  exact (mem_grow _ _ _ all _ _).mpr (.inr ⟨ok, a, hx⟩)

/-- The least set closed under the two propagation rules. -/
theorem invariant (P : X → Prop) (start : ∀ x ∈ seed, P x)
    (next : ∀ x, P x → ∀ a, P (E.move x a))
    (prev : ∀ x ∈ back, ∀ a, P (E.move x a) → P x) :
    ∀ x ∈ closure E alphabet back seed, P x := by
  apply Saturate.invariant _ seed P start
  intro s ok x mem
  rcases (mem_grow _ _ _ all _ _).mp mem with ((old | ⟨y, hy, a, rfl⟩) | ⟨allowed, a, hit⟩)
  · exact ok x old
  · exact next y (ok y hy) a
  · exact prev _ allowed a (ok _ hit)

end Propagate

open Propagate

def pairClosure :=
  closure E.paired alphabet Finset.univ (Finset.univ.image fun x : X => (x, x))

def checkPairs : Bool := decide (E.pairClosure alphabet = Finset.univ)

variable (all : ∀ a, a ∈ alphabet)
include all

theorem checkPairs_iff : E.checkPairs alphabet = true ↔ E.Diagonal := by
  let s := Finset.univ.image fun x : X => (x, x)
  rw [checkPairs, decide_eq_true_eq, diagonal_iff]
  constructor
  · intro ok P seed step x y
    exact invariant E.paired alphabet Finset.univ all s (fun z => P z.1 z.2)
      (by simp [s, seed]) (fun z hz a => (step _ _ a).mp hz)
      (fun z _ a => (step _ _ a).mpr) (x, y)
      (show (x, y) ∈ E.pairClosure alphabet from ok.symm ▸ Finset.mem_univ _)
  · intro ind
    apply Finset.eq_univ_of_forall
    rintro ⟨x, y⟩
    exact ind (fun x y => (x, y) ∈ E.pairClosure alphabet)
      (fun z => starts E.paired _ _ s (by simp [s]))
      (fun a b i => ⟨fun h => forward E.paired _ _ all s h i,
        backward E.paired _ _ all s (x := (a, b)) (Finset.mem_univ _) (a := i)⟩) x y

theorem check_product [Nonempty X] (yes : E.checkPairs alphabet = true)
    (covered : E.allCovered alphabet = true) : E.actions.HasProduct :=
  ((E.checkPairs_iff alphabet all).mp yes).product ((E.covered_iff alphabet all).mpr covered)

end Rati.Physics.EditAction
