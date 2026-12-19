/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPeriod

/-!
# Synchronizing a computation across observation classes

The local gcd of return lengths gives the exact shared timing constraint
on arbitrary state interventions. A blind script's length need match
the chosen phase only modulo the period on the relevant cell.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X)

/-- A sensor class restricted to the possible starting states. -/
def cell (x : X) := {y | y ∈ D ∧ E.indist sense x y}

noncomputable def cellPeriod (x : X) := E.period (E.cell sense D x)

/-- One allowed local script per class. Only the phase is shared. -/
def TimedWords (goal : X → X → Prop) (k : ℕ) : Prop :=
  ∀ x ∈ D, ∃ w : List A, w.length ≡ k [MOD E.cellPeriod sense D x] ∧
    ∀ y ∈ E.cell sense D x, goal y (E.execute w y)

variable {E sense D} {C : Set X} {n k m : ℕ}

theorem Restorable.restrict (h : E.Restorable D) (sub : C ⊆ D) : E.Restorable C := by
  intro u
  obtain ⟨r, undo⟩ := h u
  exact ⟨r, fun x hx => undo x (sub hx)⟩

theorem Neutral.restrict (free : E.Neutral D n) (sub : C ⊆ D) : E.Neutral C n := by
  obtain ⟨u, rfl, ok⟩ := free
  exact ⟨_, rfl, fun x hx => ok x (sub hx)⟩

theorem Restorable.cell (h : E.Restorable D) (sense : X → O) (x : X) :
    E.Restorable (E.cell sense D x) := h.restrict (fun _ hy => hy.1)

variable [Nonempty A]

theorem Offset.modEq (off : E.Offset D k n) (h : E.Restorable D) (sub : C ⊆ D) :
    n ≡ k [MOD E.period C] := by
  have loop := off.2.restrict sub
  have eq := loop.phase.add (SamePhase.refl k)
  rw [Nat.sub_add_cancel off.1, Nat.zero_add] at eq
  exact ((h.restrict sub).samePhase_iff ..).mp eq

/-- Convert an equality of phases on C into an actual delay on C.
If the alignment produces a local loop of length v on the other side,
repeat it d times, where d is a positive return length on the whole
domain. Then d * v is itself a return length on the whole domain. -/
theorem Restorable.retime (h : E.Restorable D) (sub : C ⊆ D) (w : List A)
    (eq : w.length ≡ k [MOD E.period C]) :
    ∃ v : List A, E.Offset D k v.length ∧ ∀ x ∈ C, E.execute v x = E.execute w x := by
  obtain ⟨m, pos, free⟩ := h.positive
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨a, b, one, two, hit⟩ := ((h.restrict sub).samePhase_iff ..).mpr eq
  obtain ⟨u, len, same⟩ := one.add (two.multiple d)
  have size : (u ++ w).length = k + b * (d + 1) := by
    rw [List.length_append, len, Nat.mul_add, Nat.mul_one, Nat.mul_comm b d]
    omega
  exact ⟨u ++ w, ⟨by omega, by rw [size, Nat.add_sub_cancel_left]; exact free.multiple b⟩,
    fun x hx => by rw [execute_append, same x hx]⟩

variable [Finite X]

theorem Restorable.phase_iff (h : E.Restorable D) (sense : X → O)
    (goal : X → X → Prop) (k : ℕ) :
    (∃ n, E.Offset D k n ∧ (E.feedback sense).Can goal n id D) ↔
      E.TimedWords sense D goal k := by
  rw [h.offset_iff]
  constructor
  · intro ok x hx
    obtain ⟨w, off, good⟩ := ok x hx
    exact ⟨w, off.modEq h (C := E.cell sense D x) (fun _ hy => hy.1),
      fun y hy => good y hy.1 hy.2⟩
  · intro ok x hx
    obtain ⟨w, eq, good⟩ := ok x hx
    obtain ⟨v, off, same⟩ := h.retime (C := E.cell sense D x) (fun _ hy => hy.1) w eq
    exact ⟨v, off, fun y hy e => by rw [same y ⟨hy, e⟩]; exact good y ⟨hy, e⟩⟩

/-- Every local script must have the phase of one common clock k, but
only modulo the period of its own class. This condition is sufficient. -/
theorem Restorable.timed_iff (h : E.Restorable D) (sense : X → O) (goal : X → X → Prop) :
    (∃ n, (E.feedback sense).Can goal n id D) ↔ ∃ k, E.TimedWords sense D goal k := by
  refine ⟨fun ⟨n, can⟩ => ⟨n, (h.phase_iff ..).mp ⟨n, by simp [Offset, Neutral.zero], can⟩⟩, ?_⟩
  rintro ⟨k, ok⟩
  obtain ⟨n, _, can⟩ := (h.phase_iff ..).mpr ok
  exact ⟨n, can⟩

variable (E sense)

/-- At an unknown start even the choice of phase disappears. Use
independent multiples of the period computed on each individual cell. -/
theorem adaptive_iff_period (b : E.Mark) (G : Set X) :
    (E.adaptive sense).Can G ↔ E.TimedWords sense b.val (fun _ z => z ∈ G) 0 := by
  have h : E.Restorable b.val := (E.restorable_iff _).mpr ⟨b, Set.Subset.rfl⟩
  rw [adaptive_iff_neutral E sense b G, ← h.phase_iff]
  simp only [offset_zero]

end Rati.Physics.EditAction
