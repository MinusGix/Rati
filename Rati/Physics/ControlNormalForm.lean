/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlDiagnostic

/-!
# Diagnose once, then commit

For a finite system and a restorable set of starts there is one fixed
diagnostic script for every task. A feedback plan can be replaced by
running this script, retaining its log and selecting a single word of
the original plan's length. Diagnosis itself can add time.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X O A : Type} (E : EditAction X A) (sense : X → O)
  (D : Set X) (goal : X → X → Prop)

/-- One script of the same length for each cell of indistinguishable
inputs. Each input has its own constraint on the output. -/
def CellWords (n : ℕ) : Prop :=
  ∀ x ∈ D, ∃ w : List A, w.length = n ∧
    ∀ y ∈ D, E.indist sense x y → goal y (E.execute w y)

/-- Read the log of a fixed experiment, then commit to a word. -/
def Dispatch (u : List A) (n : ℕ) : Prop :=
  ∃ f : List O → List A, (∀ l, (f l).length = n) ∧
    ∀ x ∈ D, goal x (E.execute (f (E.log sense u x)) x)

variable {E sense D goal} {n : ℕ} {u : List A}

theorem cellWords_of_can (ok : (E.feedback sense).Can goal n id D) :
    E.CellWords sense D goal n := by
  obtain ⟨p, hp⟩ := (Plant.can_iff_plan ..).mp ok
  intro x _
  obtain ⟨w, len, eq⟩ := E.trace_cell sense p x
  exact ⟨w, len, fun y hy same => by rw [← eq y same]; exact hp y hy⟩

theorem Diagnostic.dispatch [Nonempty A] (test : E.Diagnostic sense D u)
    (ok : E.CellWords sense D goal n) : E.Dispatch sense D goal u n := by
  have each (l : List O) :
      ∃ w : List A, w.length = n ∧ ∀ y ∈ D, E.log sense u y = l → goal y (E.execute w y) := by
    by_cases hit : ∃ x ∈ D, E.log sense u x = l
    · obtain ⟨x, hx, rfl⟩ := hit
      obtain ⟨w, len, good⟩ := ok x hx
      exact ⟨w, len, fun y hy e => good y hy ((test.2 x hx y hy).mp e.symm)⟩
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨List.replicate n a, List.length_replicate, fun y hy e => (hit ⟨y, hy, e⟩).elim⟩
  choose f len good using each
  exact ⟨f, len, fun x hx => good _ x hx rfl⟩

theorem Diagnostic.run (test : E.Diagnostic sense D u)
    (ok : E.Dispatch sense D goal u n) :
    (E.feedback sense).Can goal (n + u.length) id D := by
  obtain ⟨f, len, good⟩ := ok
  choose p eq using fun l => fixed_word (E := E) (read := sense) (f l) (len l)
  apply (Plant.can_iff_plan ..).mpr
  refine ⟨(blind u).attach p, fun x hx => ?_⟩
  rw [Plan.run_attach, eq, blind_run, id_eq, test.1 x hx]
  exact good x hx

/-- The same diagnostic works for every task, including matching the
result of a proposed intervention at each individual starting point.
The suffix length can equal the original plan length. -/
theorem Diagnostic.normal_form [Nonempty A] (test : E.Diagnostic sense D u)
    (goal : X → X → Prop) :
    (∃ n, (E.feedback sense).Can goal n id D) ↔ ∃ n, E.Dispatch sense D goal u n :=
  ⟨fun ⟨_, ok⟩ => ⟨_, test.dispatch (cellWords_of_can ok)⟩,
    fun ⟨_, ok⟩ => ⟨_, test.run ok⟩⟩

variable [Finite X] [Nonempty A]

/-- Exact common-length test with unrestricted total time. -/
theorem Restorable.can_iff (h : E.Restorable D) (sense : X → O) (goal : X → X → Prop) :
    (∃ n, (E.feedback sense).Can goal n id D) ↔ ∃ n, E.CellWords sense D goal n := by
  refine ⟨fun ⟨_, ok⟩ => ⟨_, cellWords_of_can ok⟩, ?_⟩
  rintro ⟨n, works⟩
  obtain ⟨u, test⟩ := h.diagnostic sense
  exact ⟨_, test.run (test.dispatch works)⟩

/-- A comparison of observability alone suffices on any such domain. -/
theorem Restorable.transfer (h : E.Restorable D) {V : Type} {other : X → V}
    (refines : ∀ x ∈ D, ∀ y ∈ D, E.indist other x y → E.indist sense x y)
    (ok : ∃ n, (E.feedback sense).Can goal n id D) :
    ∃ n, (E.feedback other).Can goal n id D := by
  obtain ⟨n, good⟩ := (h.can_iff ..).mp ok
  apply (h.can_iff ..).mpr
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨w, len, works⟩ := good x hx
  exact ⟨w, len, fun y hy same => works y hy (refines x hx y hy same)⟩

variable (E sense)

/-- Unknown physical start. Any chosen strongest blind preparation
gives a sufficient domain, without loss of attainable postconditions. -/
theorem adaptive_mark_iff (b : E.Mark) (G : Set X) :
    (E.adaptive sense).Can G ↔ ∃ n, E.CellWords sense b.val (fun _ z => z ∈ G) n := by
  have h : E.Restorable b.val := (E.restorable_iff _).mpr ⟨b, Set.Subset.rfl⟩
  rw [← h.can_iff, adaptive_can_iff]
  refine ⟨fun ⟨n, ok⟩ => ⟨n, ok.restrict (Set.subset_univ _)⟩, ?_⟩
  rintro ⟨n, ok⟩
  obtain ⟨p, good⟩ := (Plant.can_iff_plan ..).mp ok
  obtain ⟨w, prep⟩ := b.property.1
  refine ⟨n + w.length, (Plant.can_iff_plan ..).mpr
    ⟨(blind w).attach fun _ => p, fun x _ => ?_⟩⟩
  rw [Plan.run_attach, blind_run]
  exact good _ (prep x)

end Rati.Physics.EditAction
