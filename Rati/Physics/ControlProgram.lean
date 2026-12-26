/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPrepareSearch
import Mathlib.Data.Fintype.Sum

/-!
# Implementing an external law forever by a finite preparation

The edit sequence must work with no knowledge of the initial state, and
the actual closed step runs unmodified thereafter. Compare the exposed
trajectory to a requested law for the environment. The search requires
neither a register layout nor any edit that resets it.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A Y : Type} (E : EditAction X A)
  (step : X → X) (read : X → Y) (target : Y → Y)

/-- The desired behavior is itself a whole external dynamics starting
at the actual original reading. No more edits after the word finishes. -/
def Realizes (w : List A) : Prop :=
  ∀ x n, read (history step (E.execute w x) n) = history target (read x) n

/-- In intrinsic coordinates this is membership of a prescribed
sequence of transformations in the control menu. -/
theorem realizes_iff (rule : E.Context → E.Context) :
    (∃ w, E.Realizes step E.env rule w) ↔
      (fun n s => history rule s n) ∈ E.interventions step := Iff.rfl

variable [Fintype X] [Fintype Y]

/-- Compare states in the disjoint union of the implementation and the
specification. This needs only the sum of their state counts. -/
theorem agrees_iff (x : X) (y : Y) :
    (∀ n, read (history step x n) = history target y n) ↔
    ∀ n < Fintype.card X + Fintype.card Y - 1,
      read (history step x n) = history target y n := by
  let next := Sum.map step target
  let out := Sum.elim read id
  have left (n) : history next (.inl x) n = Sum.inl (history step x n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history_succ, ih, history_succ]; rfl
  have right (n) : history next (.inr y) n = Sum.inr (history target y n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history_succ, ih, history_succ]; rfl
  simpa only [left, right, Fintype.card_sum, out, Sum.elim_inl, Sum.elim_inr, id_eq] using
    history_equal_iff next out (.inl x) (.inr y)

variable [DecidableEq X] [DecidableEq Y] (alphabet : List A)

/-- Safe post-preparation states for the requested infinite trajectory. -/
def good : Finset X :=
  Finset.univ.filter fun x => ∀ n : Fin (Fintype.card X + Fintype.card Y - 1),
    read (history step x n.val) = history target (read x) n.val

def program? : Option (List A) := E.prepare? alphabet (good step read target)

omit [DecidableEq X] in
theorem good_iff (x : X) :
    x ∈ good step read target ↔ ∀ n, read (history step x n) = history target (read x) n := by
  rw [good, Finset.mem_filter, and_iff_right (Finset.mem_univ _), agrees_iff]
  exact ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.isLt⟩

variable (fixed : ∀ x a, read (E.move x a) = read x)
  (all : ∀ a, a ∈ alphabet)

include fixed in
omit [DecidableEq X] in
theorem realizes_iff_good (w : List A) :
    E.Realizes step read target w ↔ ∀ x, E.execute w x ∈ good step read target := by
  obtain ⟨f, same, _⟩ := (E.invariant_iff _).mp fixed
  have eq (x) : read (E.execute w x) = read x :=
    (congrFun same _).symm.trans ((congrArg f (E.env_execute w x)).trans (congrFun same _))
  simp only [Realizes, good_iff, eq]

include fixed all

theorem program_some (w : List A) (h : E.program? step read target alphabet = some w) :
    E.Realizes step read target w ∧
      ∀ v, E.Realizes step read target v → w.length ≤ v.length := by
  obtain ⟨yes, least⟩ := E.prepare_some alphabet all _ _ h
  exact ⟨(E.realizes_iff_good _ _ _ fixed _).mpr yes, fun v ok =>
    least v ((E.realizes_iff_good _ _ _ fixed _).mp ok)⟩

theorem program_none :
    E.program? step read target alphabet = none ↔ ¬ ∃ w, E.Realizes step read target w := by
  rw [program?, E.prepare_none alphabet all]
  simp only [Can, E.realizes_iff_good step read target fixed, Finset.mem_coe]

end Rati.Physics.EditAction
