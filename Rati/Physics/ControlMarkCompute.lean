/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkCoordinates
public import Rati.Physics.ControlPrepareSearch
public import Rati.Physics.ControlEditCheck
import Mathlib.Data.Fintype.Powerset

/-!
# Executable action on strongest guarantees

Compute a finite state for each minimum image actually reached. Tests
of splits on those states are equivalent to tests on the intrinsic
mark system. A physical selector can be checked against a proposed
mark selector by looking only at membership in the computed images.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A : Type} [Fintype X] [DecidableEq X] (E : EditAction X A)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet)

abbrev Token := ↥(E.strongest alphabet)

def asMark (b : E.Token alphabet) : E.Mark :=
  ⟨_, (E.mem_strongest alphabet all b.val).mp b.property⟩

include all

theorem asMark_bijective : Function.Bijective (E.asMark alphabet all) := by
  constructor
  · exact fun _ _ eq => Subtype.ext (Finset.coe_injective (congrArg Subtype.val eq))
  · rintro ⟨D, ok⟩
    have mem := (E.mem_strongest alphabet all D.toFinite.toFinset).mpr (by simpa)
    exact ⟨⟨_, mem⟩, Subtype.ext D.toFinite.coe_toFinset⟩

noncomputable def names := Equiv.ofBijective _ (E.asMark_bijective alphabet all)

/-- Simulate the mark dynamics without enumerating all subsets. -/
def markTable : EditAction (E.Token alphabet) A where
  move b a := ⟨b.val.image (fun x => E.move x a), by
    rw [E.mem_strongest alphabet all, Finset.coe_image]
    exact (E.asMark alphabet all b).property.follow [a]⟩

theorem names_present :
    E.onMarks.Presents (E.markTable alphabet all) (E.names alphabet all) := by
  refine ⟨fun b a => Subtype.ext ?_, [], fun u => (E.names alphabet all).surjective u⟩
  exact Finset.coe_image

theorem names_inverse :
    (E.markTable alphabet all).Presents E.onMarks (E.names alphabet all).symm := by
  refine ⟨fun b a => ?_, [], fun u => (E.names alphabet all).symm.surjective u⟩
  obtain ⟨v, rfl⟩ := (E.names alphabet all).surjective b
  rw [← (E.names_present alphabet all).respects, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

variable (c : E.Token alphabet → E.Token alphabet → E.Token alphabet)

/-- Translate a proposed selector on the finite table to the abstract marks. -/
noncomputable def interpret (b e : E.Mark) : E.Mark :=
  let f := E.names alphabet all
  f (c (f.symm b) (f.symm e))

theorem markTable_split_iff :
    (E.markTable alphabet all).actions.Split c ↔
      E.onMarks.actions.Split (E.interpret alphabet all c) :=
  ⟨fun h => (E.names_present alphabet all).descend (E.names alphabet all).surjective h
    (fun _ _ => by simp [interpret]),
    fun h => (E.names_inverse alphabet all).descend (E.names alphabet all).symm.surjective h
      (fun _ _ => by simp [interpret])⟩

/-- The existing family tests compute the splits and intrinsic factors
of the mark dynamics from the original moves. -/
def markTest := (E.markTable alphabet all).actionTest alphabet all

theorem markTest_iff :
    (E.markTest alphabet all).accepts c = true ↔ E.onMarks.actions.Split
      (E.interpret alphabet all c) :=
  ((E.markTest alphabet all).correct c).trans (E.markTable_split_iff alphabet all c)

/-- Store the membership requirements once for all state triples.
The number of rows is at most the square of the number of marks. -/
def requirements : Finset (Finset X × Finset X × Finset X) :=
  (Finset.univ : Finset (E.Token alphabet × E.Token alphabet)).image
    (fun t => (t.1.val, t.2.val, (c t.1 t.2).val))

def satisfies (rows : Finset (Finset X × Finset X × Finset X)) (x y z : X) : Bool :=
  Plant.Compute.every rows fun t => x ∈ t.1 → y ∈ t.2.1 → z ∈ t.2.2

def allowed := satisfies (E.requirements alphabet c)

theorem allowed_iff (x y z : X) : E.allowed alphabet c x y z = true ↔
    ∀ b e : E.Mark, x ∈ b.val → y ∈ e.val → z ∈ (E.interpret alphabet all c b e).val := by
  simp only [allowed, satisfies, Plant.Compute.every_iff, requirements, Finset.forall_mem_image,
    Finset.mem_univ, forall_true_left, Prod.forall]
  constructor
  · intro h b e
    obtain ⟨u, rfl⟩ := (E.names alphabet all).surjective b
    obtain ⟨v, rfl⟩ := (E.names alphabet all).surjective e
    simp only [interpret, Equiv.symm_apply_apply]
    exact h u v
  · intro h u v
    have ok := h (E.names alphabet all u) (E.names alphabet all v)
    simp only [interpret, Equiv.symm_apply_apply] at ok
    exact ok

theorem projects_iff {d : X → X → X} (h : E.actions.Split d) :
    (∀ x y, E.allowed alphabet c x y (d x y) = true) ↔
      combineMarks h = E.interpret alphabet all c := by
  simp only [E.allowed_iff alphabet all, combineMarks_iff]
  exact ⟨fun ok a b x hx y hy => ok x y a b hx hy, fun ok x y a b hx hy => ok a b x hx y hy⟩

end Rati.Physics.EditAction
