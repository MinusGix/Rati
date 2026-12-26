/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCellPairs

/-!
# The two sides of an observation class

A division of the starting states can split some of the observation
classes. It must then work separately in each blind menu. We derive
what the lengths of words on the two sides must satisfy.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X)

/-- The part of a class lying on one side of a proposed cut. -/
def piece (B : Set D) (x : D) : Set X :=
  Subtype.val '' (E.cohort sense D x ∩ B)

noncomputable def piecePeriod (B : Set D) (x : D) := E.period (E.piece sense D B x)

/-- Within each class, any two blind interventions can be spliced.
The two inputs and the output need not have the same duration. -/
def BlindCut (B : Set D) : Prop :=
  ∀ x f g u v, E.CellMatch sense D f x u → E.CellMatch sense D g x v →
    ∃ w, E.CellMatch sense D (splice B f g) x w

theorem piece_sub (B : Set D) (x : D) : E.piece sense D B x ⊆ E.cell sense D x.val := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.property, hy.1⟩

variable {E D sense} {C U : Set X} {B : Set D} {x y : D}

/-- Every independent cut works in each blind table separately. -/
theorem blindCut_of_cut (cut : Cut (E.results sense D) B) : E.BlindCut sense D B := by
  intro x f g u v l r
  have mix := cut _ (E.word_result sense D u) _ (E.word_result sense D v)
  obtain ⟨w, _, _, ok, _⟩ := E.result_pair sense D mix x x
  refine ⟨w, fun z hz => (ok z hz).trans ?_⟩
  by_cases left : z ∈ B <;> simp [left, l z hz, r z hz]

variable [Nonempty A]

theorem Restorable.period_dvd (h : E.Restorable U) (sub : C ⊆ U) :
    E.period C ∣ E.period U := by
  refine (h.dvd_period_iff _).mpr fun n neu => ?_
  exact ((h.restrict sub).dvd_period_iff _).mp (dvd_refl _) _ (neu.restrict sub)

variable (h : E.Restorable D)
include h

omit [Nonempty A] in
theorem Restorable.piece (sense : X → O) (B : Set D) (x : D) :
    E.Restorable (E.piece sense D B x) :=
  (h.cell sense x.val).restrict (E.piece_sub sense D B x)

theorem Restorable.piecePeriod_dvd (sense : X → O) (B : Set D) (x : D) :
    E.piecePeriod sense D B x ∣ E.pace sense D x :=
  (h.cell sense x.val).period_dvd (E.piece_sub sense D B x)

theorem Restorable.piece_congruent {u v : List A}
    (agree : ∀ z ∈ E.cohort sense D x, z ∈ B → E.execute u z.val = E.execute v z.val) :
    u.length ≡ v.length [MOD E.piecePeriod sense D B x] := by
  apply (h.piece sense B x).congruent
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  exact agree z hz hz'

/-- Opposite sides of an independent cut can have no common clock
factor, even on two different parts of the same class. -/
theorem Restorable.piece_coprime (cut : Cut (E.results sense D) B) (x y : D) :
    (E.piecePeriod sense D B x).Coprime (E.piecePeriod sense D Bᶜ y) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have mix := cut _ (E.word_result sense D [a]) _ (E.word_result sense D [])
  obtain ⟨u, v, len, l, r⟩ := E.result_pair sense D mix x y
  have one := h.piece_congruent (x := x) (sense := sense) (B := B) (u := [a]) (v := u)
    (fun z hz hb => (splice_inside hb).symm.trans (l z hz).symm)
  have two := h.piece_congruent (x := y) (sense := sense) (B := Bᶜ) (u := v) (v := [])
    (fun z hz hb => (r z hz).trans (splice_outside hb))
  rw [len] at one
  exact Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp
    ((one.of_dvd (Nat.gcd_dvd_left ..)).trans (two.of_dvd (Nat.gcd_dvd_right ..))))

end Rati.Physics.EditAction
