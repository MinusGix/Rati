/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPreparedProduct

/-!
# Which opportunities survive every register description?

Blind preparation guarantees a successful initialization in every register
consistent with the edits, even in the absence of any reset. The converse
for all postconditions holds exactly when every state is preparable.
With at least two contexts this can be detected using only the demand
for an unchanged external reading under idempotent dynamics.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A M : Type} {E : EditAction X A}

namespace Register

variable (c : E.Register M) (D : Set X)

/-- One value is successful in all contexts. -/
def Initializes : Prop := ∃ m, ∀ x, c.read x = m → x ∈ D

/-- A word that works from all starts also works from an arbitrary
fixed register value. Its resulting label is independent of context. -/
theorem initializes_of_can [Nonempty X] (ok : E.Can D) : c.Initializes D := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨w, pass⟩ := ok
  refine ⟨c.read (E.execute w x), fun y eq => ?_⟩
  obtain ⟨z, hz⟩ := c.product.2 (c.read x, E.env y)
  have same : E.execute w z = y :=
    c.product.1 (Prod.ext ((c.word w z x (congrArg Prod.fst hz)).trans eq.symm)
      ((E.env_execute w z).trans (congrArg Prod.snd hz)))
  exact same ▸ pass z

theorem can_of_initializes [Nonempty X] (ready : ∀ x, E.Ready x) (ok : c.Initializes D) :
    E.Can D := by
  obtain ⟨m, hm⟩ := ok
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := c.product.2 (m, E.env x)
  obtain ⟨w, eq⟩ := (c.ready_iff y).mp (ready y)
  exact ⟨w, fun z => hm _ ((eq z).trans (congrArg Prod.fst hy))⟩

/-- Characterize a successful initialization by the actual run of
the given machine in register coordinates. -/
theorem initializes_iff (step : X → X) (f : ℕ → E.Context → E.Context) :
    c.Initializes {x | ∀ n, E.observe step x n = f n (E.env x)} ↔
      ∃ m, ∀ n, (c.close step).run n m = f n := by
  constructor
  · rintro ⟨m, ok⟩
    refine ⟨m, fun n => funext fun s => ?_⟩
    obtain ⟨x, eq⟩ := c.product.2 (m, s)
    have read : c.read x = m := congrArg Prod.fst eq
    have env : E.env x = s := congrArg Prod.snd eq
    rw [← read, ← env, ← c.observe_eq]
    exact ok x read n
  · rintro ⟨m, ok⟩
    exact ⟨m, fun x eq n => by rw [c.observe_eq, eq, ok]⟩

end Register

variable (E)

/-- A different label may be used in each admissible register layout.
This notion is informative only if there is at least one such layout. -/
def Robust (D : Set X) : Prop := ∀ (N : Type) (d : E.Register N), d.Initializes D

/-- The common initialization menu, with one choice for all times. -/
def initialized (step : X → X) : Set (ℕ → E.Context → E.Context) :=
  {f | ∀ (N : Type) (d : E.Register N), ∃ m, ∀ n, (d.close step).run n m = f n}

theorem mem_initialized (step : X → X) (f : ℕ → E.Context → E.Context) :
    f ∈ E.initialized step ↔ E.Robust {x | ∀ n, E.observe step x n = f n (E.env x)} :=
  forall_congr' fun _ => forall_congr' fun d => (d.initializes_iff step f).symm

/-- The demand singles out one state in one context and places no
requirements on the other contexts. -/
def requireAt (x : X) : Set X := {y | E.env y = E.env x → y = x}

theorem robust_requireAt (x : X) : E.Robust (E.requireAt x) :=
  fun _ c => ⟨c.read x, fun _ read env => c.product.1 (Prod.ext read env)⟩

theorem can_requireAt_iff (uniform : E.Uniform) (x : X) :
    E.Can (E.requireAt x) ↔ E.Ready x := by
  let _ : Nonempty X := ⟨x⟩
  obtain ⟨_, ⟨c⟩⟩ := E.register_iff.mpr uniform
  constructor
  · rintro ⟨w, works⟩
    refine (c.ready_iff x).mpr ⟨w, fun y => ?_⟩
    obtain ⟨z, hz⟩ := c.product.2 (c.read y, E.env x)
    have hit := works z ((E.env_execute w z).trans (congrArg Prod.snd hz))
    exact (c.word w y z (congrArg Prod.fst hz).symm).trans (congrArg c.read hit)
  · rintro ⟨r, eq⟩
    obtain ⟨w, work⟩ := r.possible
    exact ⟨w, fun y hy => by rw [work, ← E.env_execute w y, hy, eq]⟩

variable [Nonempty X]

theorem robust_of_can (D : Set X) (can : E.Can D) : E.Robust D :=
  fun _ c => c.initializes_of_can D can

theorem interventions_subset (step : X → X) :
    E.interventions step ⊆ E.initialized step :=
  fun f ok => (E.mem_initialized step f).mpr
    (E.robust_of_can _ ((E.mem_interventions step f).mp ok))

theorem robust_iff_can_forall (uniform : E.Uniform) :
    (∀ D, E.Robust D ↔ E.Can D) ↔ ∀ x, E.Ready x := by
  constructor
  · exact fun all x => (E.can_requireAt_iff uniform x).mp
      ((all _).mp (E.robust_requireAt x))
  · intro ready D
    obtain ⟨_, ⟨c⟩⟩ := E.register_iff.mpr uniform
    exact ⟨fun ok => c.can_of_initializes D ready (ok _ c), E.robust_of_can D⟩

theorem initialized_eq (uniform : E.Uniform) (ready : ∀ x, E.Ready x) (step : X → X) :
    E.initialized step = E.interventions step := by
  ext f
  rw [mem_initialized, mem_interventions]
  exact (E.robust_iff_can_forall uniform).mpr ready _

omit [Nonempty X] in
/-- Every inaccessible point can be exposed by an idempotent autonomous
law. Just the unchanged external history separates arbitrary initialization
from physical preparation. -/
theorem witness_of_not_ready (uniform : E.Uniform) {x : X} (no : ¬ E.Ready x)
    {t : E.Context} (diff : t ≠ E.env x) :
    ∃ step : X → X, (∀ y, step (step y) = step y) ∧
      (fun _ => id) ∈ E.initialized step ∧ (fun _ => id) ∉ E.interventions step := by
  classical
  obtain ⟨z, hz⟩ := E.covers t
  have away : E.env z ≠ E.env x := hz ▸ diff
  let step (y) := if y ∈ E.requireAt x then y else z
  have holds (y) (good : y ∈ E.requireAt x) : step y = y := ite_eq_left good
  have stays (y) (good : y ∈ E.requireAt x) (n : ℕ) : history step y n = y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history_succ, ih, holds y good]
  have setEq : {y | ∀ n, E.observe step y n = id (E.env y)} = E.requireAt x := by
    ext y
    constructor
    · intro ok
      by_contra h
      have one : E.env (step y) = E.env y := ok 1
      have eq : E.env y = E.env x := by_contra fun ne => h (fun same => (ne same).elim)
      rw [show step y = z from ite_eq_right h, eq] at one
      exact away one
    · exact fun good n => by rw [observe, stays y good, id_eq]
  refine ⟨step, fun y => ?_, ?_, ?_⟩
  · apply holds
    by_cases good : y ∈ E.requireAt x
    · rwa [holds y good]
    · rw [show step y = z from ite_eq_right good]
      exact fun eq => (away eq).elim
  · rw [mem_initialized, setEq]
    exact E.robust_requireAt x
  · rwa [mem_interventions, setEq, E.can_requireAt_iff uniform]

/-- One exceptional case is unavoidable. A single external context
cannot reveal any difference between two initializations. -/
theorem initialized_eq_iff (uniform : E.Uniform) :
    (∀ step, E.initialized step = E.interventions step) ↔
      Subsingleton E.Context ∨ ∀ x, E.Ready x := by
  constructor
  · intro all
    cases subsingleton_or_nontrivial E.Context with
    | inl one => exact Or.inl one
    | inr many =>
      right
      intro x
      by_contra no
      obtain ⟨t, diff⟩ := exists_ne (E.env x)
      obtain ⟨step, _, ok, impossible⟩ := E.witness_of_not_ready uniform no diff
      exact impossible (all step ▸ ok)
  · rintro (one | ready) step
    · exact Set.Subset.antisymm (fun _ _ => ⟨[], fun _ _ => Subsingleton.elim _ _⟩)
        (E.interventions_subset step)
    · exact E.initialized_eq uniform ready step

end Rati.Physics.EditAction
