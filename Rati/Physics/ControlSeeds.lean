/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlInterface
import Rati.Physics.EditDynamics
import Mathlib.Data.Fintype.Pi

/-!
# How much can be controlled just by setting the local state?

A seed is an allowed initial value of the local register. The closed step
is fixed. Completeness says that every transformation guaranteed under
controller replacement is already induced by an allowed seed. It has a
test involving only the closed dynamics and a one-tick extension rule.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M S I : Type} (F : ClosedSystem M S) (seeds : Set M)

/-- The external effect of an actual initial condition. -/
def run (n : ℕ) (m : M) (s : S) := (history F.step (m, s) n).2

/-- Changing only the register at time zero gives this menu. -/
def available (n : ℕ) : Set (S → S) := F.run n '' seeds

theorem implements (n : ℕ) (m : M) : F.induced.Implements n (F.run n m) := by
  refine ⟨Plan.unroll (original M) n m, funext fun s => ?_⟩
  rw [Plan.run_unroll F.induced ⟨m, original M⟩]
  exact congrArg Prod.snd (F.original_realizes.trajectory m s n)

theorem available_implements {n : ℕ} {f : S → S} (h : f ∈ F.available seeds n) :
    F.induced.Implements n f := by
  obtain ⟨m, _, rfl⟩ := h
  exact F.implements n m

/-- Does conditioning the register already give the full interface menu? -/
def Complete : Prop :=
  ∀ n f, F.induced.Implements n f → f ∈ F.available seeds n

/-- Goals can include arbitrary protected data or correlated demands. -/
theorem complete_iff_goals :
    F.Complete seeds ↔ ∀ (I : Type) (goal : I → S → Prop) (start : I → S) (D : Set I) n,
      F.induced.Can goal n start D ↔ ∃ m ∈ seeds, ∀ i ∈ D, goal i (F.run n m (start i)) := by
  constructor
  · intro full I goal start D n
    rw [Plant.can_iff_plan]
    constructor
    · rintro ⟨p, ok⟩
      obtain ⟨m, allowed, eq⟩ := full n _ ⟨p, rfl⟩
      exact ⟨m, allowed, eq.symm ▸ ok⟩
    · rintro ⟨m, _, ok⟩
      obtain ⟨p, hp⟩ := F.implements n m
      exact ⟨p, hp.symm ▸ ok⟩
  · intro all n f hit
    have can : F.induced.Can (fun i s => s = f i) n id Set.univ := by
      obtain ⟨p, rfl⟩ := hit
      exact (F.induced.can_iff_plan ..).mpr ⟨p, fun _ _ => rfl⟩
    obtain ⟨m, allowed, ok⟩ := (all S _ _ _ _).mp can
    exact ⟨m, allowed, funext fun i => ok i trivial⟩

/-- A test using only one-step actuator choices and trajectories of actual
seeds. After seeing the initial signal, pick an actuator row and a fresh
continuation seed. One original seed must match that whole experiment. -/
def Extends (n : ℕ) : Prop :=
  ∀ (cmd next : (M → M) → M), (∀ o, next o ∈ seeds) →
    (fun s => F.run n (next (F.signal s)) (F.act s (cmd (F.signal s))))
      ∈ F.available seeds (n + 1)

/-- This closure rule is exact. The potentially stronger experiment of
prepending one round must already be reproducible with a single seed. -/
theorem complete_iff :
    F.Complete seeds ↔ seeds.Nonempty ∧ ∀ n, F.Extends seeds n := by
  constructor
  · intro full
    obtain ⟨m, allowed, _⟩ := full 0 id ⟨.done, rfl⟩
    refine ⟨⟨m, allowed⟩, fun n cmd next _ => full _ _ ?_⟩
    choose plan eq using fun o => F.implements n (next o)
    refine ⟨.step cmd plan, funext fun s => ?_⟩
    rw [Plan.run, eq]
    rfl
  · rintro ⟨⟨m, allowed⟩, closed⟩ n f ⟨p, rfl⟩
    induction p with
    | done => exact ⟨m, allowed, rfl⟩
    | @step t cmd next ih =>
      change ∀ o, ∃ r ∈ seeds, F.run _ r = (next o).run F.induced at ih
      choose r mem eq using ih
      have h := closed t cmd r mem
      simp only [eq] at h
      exact h

section Finite

variable [Fintype M] [Fintype S]

/-- No new tests are needed once a global transition map repeats. -/
private theorem short (n : ℕ) :
    ∃ k < Fintype.card (M × S) ^ Fintype.card (M × S), F.step^[k] = F.step^[n] := by
  classical
  let power := fun w : List Unit => F.step^[w.length]
  have stable : EditFactors.Stable power := by
    intro u v eq q
    simp only [power, List.length_append, Function.iterate_add] at eq ⊢
    rw [eq]
  obtain ⟨w, lt, eq⟩ := stable.short_word (List.replicate n ())
  exact ⟨w.length, by simpa using lt, by simpa [power] using eq⟩

omit [Fintype M] [Fintype S] in
private theorem same_test {k n : ℕ} (eq : F.step^[k] = F.step^[n]) :
    F.Extends seeds k ↔ F.Extends seeds n := by
  have after : F.step^[k + 1] = F.step^[n + 1] := by
    rw [Function.iterate_succ, eq, Function.iterate_succ]
  have run_eq {a b} (h : F.step^[a] = F.step^[b]) : F.run a = F.run b :=
    funext fun m => funext fun s => congrArg Prod.snd (congrFun h (m, s))
  simp only [Extends, available, run_eq eq, run_eq after]

/-- Finite, albeit crude, cutoff for the all-horizons criterion. -/
theorem complete_iff_bounded :
    F.Complete seeds ↔ seeds.Nonempty ∧
      ∀ n < Fintype.card (M × S) ^ Fintype.card (M × S), F.Extends seeds n := by
  rw [complete_iff]
  refine and_congr_right fun _ => ⟨fun all n _ => all n, fun some n => ?_⟩
  obtain ⟨k, small, eq⟩ := F.short n
  exact (F.same_test seeds eq).mp (some k small)

end Finite
end Rati.Physics.Embedded.ClosedSystem
