/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkStorage
public import Rati.Physics.ControlPrepareSearch
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
# Computing overlap, marked state count and auxiliary memory

One search for strongest guarantees suffices. Each point contributes
as many marked states as there are strongest guarantees through it.
The sum gives total presentation size. The maximum gives memory capacity
when the current physical state is available.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} (E : EditAction X A) [Fintype X] [DecidableEq X]
  (alphabet : List A) (all : ∀ a, a ∈ alphabet)

/-- Jointly list all possible marks at each point. -/
def choices (x : X) : Finset (Finset X) :=
  (E.strongest alphabet).filter fun B => x ∈ B

def markedSize : ℕ :=
  let imgs := E.strongest alphabet
  ∑ x : X, (imgs.filter fun B => x ∈ B).card

def slots : ℕ :=
  let imgs := E.strongest alphabet
  Finset.univ.sup fun x : X => (imgs.filter fun B => x ∈ B).card

def allCovered : Bool :=
  let imgs := E.strongest alphabet
  decide (∀ x : X, ∃ B ∈ imgs, x ∈ B)

include all

theorem mem_choices (x : X) (D : Finset X) :
    D ∈ E.choices alphabet x ↔ E.MinimalImage ↑D ∧ x ∈ D := by
  rw [choices, Finset.mem_filter, E.mem_strongest alphabet all]

theorem choices_card (x : X) : Nat.card (E.MarksAt x) = (E.choices alphabet x).card := by
  let m (d : E.choices alphabet x) := (E.mem_choices alphabet all x d.val).mp d.property
  let f (d : E.choices alphabet x) : E.MarksAt x := ⟨⟨_, (m d).1⟩, (m d).2⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (Finset.coe_injective (congrArg (fun b : E.MarksAt x => b.val.val) eq))
  have onto : Function.Surjective f := by
    rintro ⟨⟨D, best⟩, hx⟩
    have eq := D.toFinite.coe_toFinset
    refine ⟨⟨D.toFinite.toFinset, (E.mem_choices alphabet all x _).mpr ?_⟩,
      Subtype.ext (Subtype.ext eq)⟩
    exact ⟨eq.symm ▸ best, by simpa using hx⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe]

theorem markedSize_eq : E.markedSize alphabet = Nat.card E.Marked := by
  let e : E.Marked ≃ Σ x, E.MarksAt x :=
    ⟨fun p => ⟨p.state, p.mark, p.mem⟩, fun p => ⟨p.2.val, p.1, p.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl (fun x _ => (E.choices_card alphabet all x).symm)

theorem slots_le_iff (n : ℕ) :
    E.slots alphabet ≤ n ↔ ∀ x, Nat.card (E.MarksAt x) ≤ n := by
  simp only [slots, Finset.sup_le_iff, Finset.mem_univ, true_implies, E.choices_card alphabet all]
  rfl

theorem storage_iff [Nonempty X] (U : Type) [Fintype U] :
    E.WithStorage U ↔ E.slots alphabet ≤ Fintype.card U := by
  rw [withStorage_iff, E.slots_le_iff alphabet all]
  apply forall_congr'
  intro x
  let _ := Fintype.ofFinite (E.MarksAt x)
  rw [Function.Embedding.nonempty_iff_card_le, Nat.card_eq_fintype_card]

theorem separated_iff : E.Separated ↔ E.slots alphabet ≤ 1 := by
  rw [E.slots_le_iff alphabet all]
  simp only [E.choices_card alphabet all, Finset.card_le_one, E.mem_choices alphabet all]
  constructor
  · rintro sep x D ⟨d, hx⟩ B ⟨b, hy⟩
    exact Finset.coe_injective (sep _ _ d b x hx hy)
  · intro one D B d b x hx hy
    have eq := one x D.toFinite.toFinset (by simpa using And.intro d hx)
      B.toFinite.toFinset (by simpa using And.intro b hy)
    exact D.toFinite.coe_toFinset.symm.trans
      ((congrArg (fun u : Finset X => (u : Set X)) eq).trans B.toFinite.coe_toFinset)

theorem covered_iff : E.Covered ↔ E.allCovered alphabet = true := by
  simp only [Covered, allCovered, decide_eq_true_eq, E.mem_strongest alphabet all]
  apply forall_congr'
  intro x
  refine ⟨?_, fun ⟨B, h, hx⟩ => ⟨_, h, hx⟩⟩
  rintro ⟨D, h, hx⟩
  exact ⟨D.toFinite.toFinset, by simpa, by simpa⟩

theorem writable_iff [Nonempty X] :
    E.WritablePart E.code ↔ E.slots alphabet ≤ 1 ∧ E.allCovered alphabet = true := by
  rw [writable_code_iff, E.separated_iff alphabet all, E.covered_iff alphabet all]

end Rati.Physics.EditAction
