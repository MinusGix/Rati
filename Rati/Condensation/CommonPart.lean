/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Basic

/-!
# Information recoverable from every selected view

Use the possible contexts as E. For a discrete probability law this means
restricting to positive mass. No independence or distribution is required.
See docs/CONDENSATION.md for the relation to Eisenstat §5.
-/

@[expose] public section

namespace Rati.Condensation

variable {I E M : Type} {X : I → Type} (obs : (i : I) → E → X i) (A : Finset I)

/-- One view fails to distinguish the two contexts. -/
def Edge (x y : E) : Prop := ∃ i ∈ A, obs i x = obs i y

/-- A path may switch views at every step. -/
def Linked := Relation.ReflTransGen (Edge obs A)

/-- The canonical record is the component itself, with no choice of names. -/
def part (x : E) : Set E := {y | Linked obs A x y}

/-- Each selected observation separately determines the record. -/
theorem visible {i : I} (hi : i ∈ A) : Function.FactorsThrough (part obs A) (obs i) := by
  intro x y he
  ext z
  exact ⟨fun p => Relation.ReflTransGen.head ⟨i, hi, he.symm⟩ p,
    fun p => Relation.ReflTransGen.head ⟨i, hi, he⟩ p⟩

theorem constant_on_paths {f : E → M} (h : ∀ i ∈ A, Function.FactorsThrough f (obs i))
    {x y : E} (p : Linked obs A x y) : f x = f y := by
  unfold Linked at p
  induction p with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨i, hi, he⟩ := step
    exact ih.trans (h i hi he)

theorem part_eq_iff (x y : E) : part obs A x = part obs A y ↔ Linked obs A x y := by
  constructor
  · intro he
    change y ∈ part obs A x
    rw [he]
    exact Relation.ReflTransGen.refl
  · exact constant_on_paths obs A (fun _ hi => visible obs A hi)

/-- Maximal common information. The empty menu gives singleton components. -/
theorem universal (f : E → M) :
    Function.FactorsThrough f (part obs A) ↔ ∀ i ∈ A, Function.FactorsThrough f (obs i) :=
  ⟨fun h _ hi _ _ he => h (visible obs A hi he),
    fun h x y he => constant_on_paths obs A h ((part_eq_iff obs A x y).mp he)⟩

/-- Exact criterion for a change of sensors, index set or granularity to preserve
all old common records. Each new edge must stay inside an old component. -/
theorem preserves_iff {J : Type} {Y : J → Type} (new : (j : J) → E → Y j) (B : Finset J) :
    Function.FactorsThrough (part obs A) (part new B) ↔
      ∀ x y, Edge new B x y → Linked obs A x y := by
  rw [universal]
  constructor
  · rintro h x y ⟨j, hj, he⟩
    exact (part_eq_iff obs A x y).mp (h j hj he)
  · intro h j hj x y he
    exact (part_eq_iff obs A x y).mpr (h x y ⟨j, hj, he⟩)

/-- Refining individual views preserves all previously shared distinctions. -/
theorem refine {Y : I → Type} (new : (i : I) → E → Y i)
    (h : ∀ i ∈ A, Function.FactorsThrough (obs i) (new i)) :
    Function.FactorsThrough (part obs A) (part new A) :=
  (universal new A _).mpr fun _ hi _ _ he => visible obs A hi (h _ hi he)

/-- Requiring more readers can only discard common information. -/
theorem more_readers {B : Finset I} (h : A ⊆ B) :
    Function.FactorsThrough (part obs B) (part obs A) :=
  (universal obs A _).mpr fun _ hi => visible obs B (h hi)

/-- Pulling back to a smaller collection of worlds can break paths.
Useful when a deductive process eliminates possibilities. -/
theorem restrict {D : Type} (embed : D → E) :
    Function.FactorsThrough (part obs A ∘ embed) (part (fun i => obs i ∘ embed) A) :=
  (universal _ A _).mpr fun _ hi _ _ he => visible obs A hi he

end Rati.Condensation
