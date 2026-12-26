/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Embedded
public import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Which changes can one embedded circuit make?

An experiment may demand different results from different hidden starts.
There is one circuit and it receives only the plant's actual readings. The
recursion below groups the still possible cases by the next reading, chooses
one common command per group, then advances the same physical specimens.

For finite commands, failure has a witness of size at most |A|^n, regardless
of how many starts, readings or states there are.
-/

@[expose] public section

namespace Rati.Physics.Embedded

variable {S O A I M : Type} {n : ℕ}

/-- A finite horizon with full recall. Each step reads before acting.
The continuation may use the reading even if it is no longer on the sensor. -/
inductive Plan (O A : Type) : ℕ → Type where
  | done : Plan O A 0
  | step {n : ℕ} (send : O → A) (next : O → Plan O A n) : Plan O A (n + 1)

namespace Plan

/-- Only the plant state is returned. The circuit has no direct access to it. -/
def run (P : Plant S O A) : {n : ℕ} → Plan O A n → S → S
  | _, .done, s => s
  | _, .step send next, s =>
    (next (P.sense s)).run P (P.advance s (send (P.sense s)))

/-- Use the very first reading to choose a plan, including its first command. -/
def select : {n : ℕ} → (O → Plan O A n) → Plan O A n
  | 0, _ => .done
  | _ + 1, f => .step (fun o => match f o with | .step send _ => send o)
    (fun o => match f o with | .step _ next => next o)

theorem run_select (P : Plant S O A) (f : O → Plan O A n) (s : S) :
    (select f).run P s = (f (P.sense s)).run P s := by
  cases n with
  | zero => cases f (P.sense s); rfl
  | succ k =>
    rw [select, run]
    cases f (P.sense s)
    rfl

/-- Unfold the transitions of a fixed circuit from any register value. -/
def unroll (tick : M → O → A × M) : (n : ℕ) → M → Plan O A n
  | 0, _ => .done
  | t + 1, m => .step (fun o => (tick m o).1) (fun o => unroll tick t (tick m o).2)

/-- Unfolding can begin in the middle of an actual deployment. -/
theorem continue_run (P : Plant S O A) (C : Circuit M O A) (s : S) (t k : ℕ) :
    (unroll C.tick k (atTime P C s t).memory).run P (atTime P C s t).plant =
      (atTime P C s (t + k)).plant := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show t + (k + 1) = t + 1 + k by omega, ← ih (t + 1), unroll, run]
    simp only [atTime_succ, Embedded.step, code_fixed]

theorem run_unroll (P : Plant S O A) (C : Circuit M O A) (s : S) (n : ℕ) :
    (unroll C.tick n C.initial).run P s = (atTime P C s n).plant := by
  simpa [install] using continue_run P C s 0 n

/-- One interpreter for every plan. The remaining plan is stored internally.
The fallback command is used only after the specified horizon. -/
def tick (fallback : A) : (Σ k, Plan O A k) → O → A × (Σ k, Plan O A k)
  | ⟨_, .done⟩, _ => (fallback, ⟨0, .done⟩)
  | ⟨_, .step send next⟩, o => (send o, ⟨_, next o⟩)

def circuit (p : Plan O A n) (fallback : A) : Circuit (Σ k, Plan O A k) O A where
  initial := ⟨n, p⟩
  tick := tick fallback

theorem unroll_tick (p : Plan O A n) (a : A) : unroll (tick a) n ⟨n, p⟩ = p := by
  induction p with
  | done => rfl
  | step send next ih => exact congrArg (Plan.step send) (funext ih)

theorem circuit_run (P : Plant S O A) (p : Plan O A n) (a : A) (s : S) :
    (atTime P (p.circuit a) s n).plant = p.run P s := by
  rw [← run_unroll]
  change (unroll (tick a) n ⟨n, p⟩).run P s = _
  rw [unroll_tick]

end Plan

namespace Plant

variable (P : Plant S O A)

/-- One command is used throughout an observation cell. Cases outside the cell
are discarded, so the state assigned to them in the next call is irrelevant. -/
def cell (start : I → S) (D : Set I) (o : O) : Set I :=
  {i | i ∈ D ∧ P.sense (start i) = o}

/-- Circumstances i can include a request or hidden wiring, but i is never
handed to the controller. The goal may compare the final state to the original. -/
def Can (goal : I → S → Prop) : ℕ → (I → S) → Set I → Prop
  | 0, start, D => ∀ i ∈ D, goal i (start i)
  | k + 1, start, D => ∀ o, ∃ a,
    Can goal k (fun i => P.advance (start i) a) (P.cell start D o)

/-- A common strategy for every case, with no reset between queries. -/
theorem can_iff_plan (goal : I → S → Prop) (n : ℕ) (start : I → S) (D : Set I) :
    P.Can goal n start D ↔ ∃ p : Plan O A n, ∀ i ∈ D, goal i (p.run P (start i)) := by
  induction n generalizing start D with
  | zero =>
    constructor
    · exact fun h => ⟨.done, h⟩
    · rintro ⟨p, h⟩
      cases p
      exact h
  | succ k ih =>
    rw [Can]
    constructor
    · intro h
      have branches (o) := (ih _ _).mp (Classical.choose_spec (h o))
      refine ⟨.step (fun o => Classical.choose (h o))
        (fun o => Classical.choose (branches o)), fun i hi => ?_⟩
      exact Classical.choose_spec (branches (P.sense (start i))) i ⟨hi, rfl⟩
    · rintro ⟨p, h⟩ o
      cases p with
      | step send next =>
        refine ⟨send o, (ih _ _).mpr ⟨next o, ?_⟩⟩
        rintro i ⟨hi, rfl⟩
        exact h i hi

/-- Exact characterization by the dynamics of the existing embedded circuits.
Register size and the size of the transition table are unrestricted here. -/
theorem can_iff_circuit [Nonempty A] (goal : I → S → Prop) (n : ℕ)
    (start : I → S) (D : Set I) :
    P.Can goal n start D ↔ ∃ (M : Type) (C : Circuit M O A),
      ∀ i ∈ D, goal i (atTime P C (start i) n).plant := by
  rw [can_iff_plan]
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨_, p.circuit a, fun i hi => by rw [Plan.circuit_run]; exact h i hi⟩
  · rintro ⟨M, C, h⟩
    exact ⟨Plan.unroll C.tick n C.initial, fun i hi => by rw [Plan.run_unroll]; exact h i hi⟩

variable {P} {goal : I → S → Prop} {start : I → S} {D D' : Set I}

theorem Can.restrict (h : P.Can goal n start D) (sub : D' ⊆ D) :
    P.Can goal n start D' := by
  obtain ⟨p, hp⟩ := (P.can_iff_plan ..).mp h
  exact (P.can_iff_plan ..).mpr ⟨p, fun i hi => hp i (sub hi)⟩

/-- One reading blocks every command. Union the smaller witnesses for those
commands. Branching on sensor readings costs no factor in this bound. -/
theorem obstruction [Fintype A] (h : ¬ P.Can goal n start D) :
    ∃ U : Finset I, ↑U ⊆ D ∧ U.card ≤ Fintype.card A ^ n ∧ ¬ P.Can goal n start ↑U := by
  classical
  induction n generalizing start D with
  | zero =>
    rw [Can] at h
    push Not at h
    obtain ⟨i, hi, bad⟩ := h
    exact ⟨{i}, by simpa, by simp, fun h => bad (h i (by simp))⟩
  | succ k ih =>
    rw [Can] at h
    push Not at h
    obtain ⟨o, bad⟩ := h
    choose U sub bound reject using fun a => ih (bad a)
    let W := Finset.univ.biUnion U
    refine ⟨W, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hi
      exact (sub a ha).1
    · calc
        W.card ≤ ∑ a, (U a).card := Finset.card_biUnion_le
        _ ≤ ∑ _ : A, Fintype.card A ^ k := Finset.sum_le_sum fun a _ => bound a
        _ = _ := by simp [pow_succ']
    · intro good
      obtain ⟨a, ok⟩ := good o
      apply reject a
      exact ok.restrict fun i hi =>
        ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hi⟩, (sub a hi).2⟩

end Plant
end Rati.Physics.Embedded
