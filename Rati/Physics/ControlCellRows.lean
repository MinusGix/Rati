/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCellPairs
public import Rati.Physics.ControlRigid

/-!
# Recovering blocks from attainable pairs of local responses

Retain only information about two classes at a time. The union of the
rigid-pair graphs of these tables has exactly the desired components.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X)

/-- Use the original input outside the classes of interest, so the
local response tables all have the same column type. -/
def pairRows (x y : D) : Set (D → X) :=
  {f | E.PairFits sense D f x y ∧
    ∀ z ∉ E.cohort sense D x ∪ E.cohort sense D y, f z = z.val}

open scoped Classical in
noncomputable def restrictRow (x y : D) (f : D → X) (z : D) :=
  if z ∈ E.cohort sense D x ∪ E.cohort sense D y then f z else z.val

theorem pairFits_iff (x y : D) (f : D → X) :
    E.PairFits sense D f x y ↔ E.restrictRow sense D x y f ∈ E.pairRows sense D x y := by
  constructor
  · rintro ⟨u, v, len, l, r⟩
    exact ⟨⟨u, v, len, fun z hz => by simp [restrictRow, hz, l z hz],
      fun z hz => by simp [restrictRow, hz, r z hz]⟩, fun z out => by
        rw [restrictRow, ite_eq_right out]⟩
  · rintro ⟨⟨u, v, len, l, r⟩, _⟩
    exact ⟨u, v, len, fun z hz => by simpa [restrictRow, hz] using l z hz,
      fun z hz => by simpa [restrictRow, hz] using r z hz⟩

variable [Finite X] [Nonempty A] {E D} (h : E.Restorable D)
include h

theorem Restorable.cut_rows_iff (B : Set D) :
    Cut (E.results sense D) B ↔ ∀ x y, Cut (E.pairRows sense D x y) B := by
  rw [h.cut_pairs_iff]
  constructor
  · intro cut x y f hf g hg
    refine ⟨cut x y f g hf.1 hg.1, fun z out => ?_⟩
    by_cases hz : z ∈ B <;> simp [hz, hf.2 z out, hg.2 z out]
  · intro cut x y f g left right
    rw [pairFits_iff] at left right ⊢
    have same : E.restrictRow sense D x y (splice B f g) =
        splice B (E.restrictRow sense D x y f) (E.restrictRow sense D x y g) := by
      funext z
      by_cases hz : z ∈ B <;> simp [hz, restrictRow]
    rw [same]
    exact cut x y _ left _ right

omit h [Finite X] [Nonempty A] in
def rowLink (E : EditAction X A) (D : Set X) (i j : D) : Prop :=
  ∃ x y, RigidLink (E.pairRows sense D x y) i j

/-- Compute the global partition by pooling edges from the small tables.
The number of global choices may grow as a product of local menu sizes. -/
theorem Restorable.block_rows_iff (i j : D) :
    j ∈ block (E.results sense D) i ↔ Relation.EqvGen (E.rowLink sense D) i j := by
  rw [block_iff (finiteCharacter_of_finite _)]
  constructor
  · intro all
    let s := {z | Relation.EqvGen (E.rowLink sense D) i z}
    have c : Cut (E.results sense D) s := by
      apply (h.cut_rows_iff sense _).mpr
      intro x y
      apply (cut_iff_rigid (finiteCharacter_of_finite _) _).mpr
      intro u v edge
      have p : Relation.EqvGen (E.rowLink sense D) u v := .rel _ _ ⟨x, y, edge⟩
      exact ⟨fun q => .trans _ _ _ q p, fun q => .trans _ _ _ q (.symm _ _ p)⟩
    exact (all s c).mp (.refl i)
  · intro path B cut
    induction path with
    | rel i j edge =>
      obtain ⟨x, y, link⟩ := edge
      exact ((h.cut_rows_iff sense B).mp cut x y).rigid link
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b

end Rati.Physics.EditAction
