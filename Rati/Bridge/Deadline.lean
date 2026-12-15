/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.ResponseSearch

/-!
# Recovering PrudentBot's payoff by a deadline

A previous match may leave a record. A new paid trial, a local simulation
and a proof search can proceed in parallel. Only their readouts are
available to the selector. The deadline is for selecting a fixed program,
not for completing the subsequent match.
-/

namespace Rati.Bridge.ProgramChoice.Deadline

open Rati.Physics Rati.LogicalInduction.Decision

/-- The two opponents have opposite unique optimal fixed moves. -/
theorem optimal_iff (w : Opponent) (a : ActionPD) :
    pay w (install a) = pay w .prudent ↔ a = move (!(reply w false)) := by
  cases w <;> cases a <;> decide +kernel

/-- The benchmark is the actual payoff of the original program, including
when the only available action at deployment is a fixed commitment. -/
def task {O : Type} (signal : Opponent → O) : DecisionTask Unit Opponent O ActionPD :=
  ⟨⟨fun _ => signal⟩, fun _ w a => pay w (install a) = pay w .prudent⟩

instance {O : Type} (signal : Opponent → O) (q : Unit) (w : Opponent) :
    DecidablePred ((task signal).accepts q w) :=
  fun a => inferInstanceAs (Decidable (pay w (install a) = pay w .prudent))

/-- Compare the record to the expected FairBot record. This reference
can be tabulated before the match for a known timing model. -/
def select {M O : Type} [DecidableEq M] [DecidableEq O]
    (reference : M × O) (m : M) (o : O) : ActionPD :=
  if (m, o) = reference then .C else .D

/-- An impossibility result for every decoder and a matching construction.
It works for arbitrary records, including lossy readouts of the engines. -/
theorem works_iff {M O : Type} (signal : Opponent → O) (store : Opponent → M) :
    (task signal).Works store ↔
      store .fair ≠ store .kind ∨ signal .fair ≠ signal .kind := by
  constructor
  · rintro ⟨read, ok⟩
    by_contra! same
    have hf : read (store .fair) () (signal .fair) = .C := (optimal_iff .fair _).mp (ok () .fair)
    have hk : read (store .kind) () (signal .kind) = .D := (optimal_iff .kind _).mp (ok () .kind)
    rw [same.1, same.2, hk] at hf
    contradiction
  · intro diff
    classical
    refine ⟨fun m _ o => select (store .fair, signal .fair) m o, ?_⟩
    intro _ w
    apply (optimal_iff w _).mpr
    cases w with
    | fair => simp [select, task, move, reply]
    | kind =>
      have ne : (store .kind, signal .kind) ≠ (store .fair, signal .fair) := by
        intro eq
        exact diff.elim (fun h => h (congrArg Prod.fst eq.symm))
          (fun h => h (congrArg Prod.snd eq.symm))
      simp [select, task, move, reply, ne]

/-- The retained bit is the opponent's response to the previous probe.
The earlier probe has already finished before the new clock starts. -/
def remember (probe : ActionPD) (w : Opponent) := observe.run probe w

theorem memory_iff {O : Type} (s : Opponent → O) (probe : ActionPD) :
    (task s).Works (remember probe) ↔ probe = .D ∨ s .fair ≠ s .kind := by
  rw [works_iff]
  cases probe <;> simp [remember, observe, Experiment.observe, Experiment.restrict, game, install]

/-- With indistinguishable live signals, at least two message states
are necessary. The previous defection probe attains the bound. -/
theorem memory_states {O : Type} (s : Opponent → O) (same : s .fair = s .kind) :
    ¬ (task s).FitsIn 1 ∧ (task s).FitsIn 2 := by
  constructor
  · rintro ⟨store, ok⟩
    exact ((works_iff s store).mp ok).elim (fun h => h (Subsingleton.elim _ _))
      (fun h => h same)
  · refine ⟨fun w => if remember .D w = .C then 1 else 0, (works_iff _ _).mpr (.inl ?_)⟩
    decide +kernel

/-- Rates convert a shared elapsed time to two different native budgets.
Zero disables an engine. A fresh external trial has a fixed delivery time
including the round trip. No trial is purchased when latency is none. -/
structure Setup where
  latency : Option ℕ := none
  simRate : ℕ := 0
  proofRate : ℕ := 0
  delay : Opponent → ℕ := fun _ => 0

namespace Setup

variable (s : Setup)

def delivered (t : ℕ) : Bool := s.latency.any (· ≤ t)

def probe (t : ℕ) (w : Opponent) : Option ActionPD :=
  if s.delivered t then some (observe.run .D w) else none

abbrev Reading := Option ActionPD × Option Bool × Bool

def readout (t : ℕ) (w : Opponent) : Reading :=
  (s.probe t w, simulate (t * s.simRate) (s.delay w) w false,
    proveReply (t * s.proofRate) w)

theorem probe_same (t : ℕ) :
    s.probe t .fair = s.probe t .kind ↔ s.delivered t = false := by
  unfold probe
  cases s.delivered t <;> decide +kernel

/-- Seeing one result and one timeout is enough to distinguish two
known implementations. Seeing two timeouts provides no information. -/
theorem simulation_same (fuel d₁ d₂ : ℕ) :
    simulate fuel d₁ .fair false = simulate fuel d₂ .kind false ↔
      fuel < min (d₁ + 2) (d₂ + 2) := by
  rw [simulate_eq, simulate_eq]
  simp only [reply, lt_min_iff]
  split <;> split <;> simp <;> omega

theorem search_same (budget : ℕ) :
    proveReply budget .fair = proveReply budget .kind ↔ budget < 3 := by
  have hf : proveReply budget .fair = false := by
    simp [← Bool.not_eq_true, proveReply_eq, reply]
  rw [hf, eq_comm (a := false)]
  simp [← Bool.not_eq_true, proveReply_eq, reply]

theorem readout_same (t : ℕ) :
    s.readout t .fair = s.readout t .kind ↔
      s.delivered t = false ∧
      t * s.simRate < min (s.delay .fair + 2) (s.delay .kind + 2) ∧
      t * s.proofRate < 3 := by
  simp only [readout, Prod.mk.injEq, probe_same, simulation_same, search_same]

/-- Exact resource frontier. When every disjunct fails, no combination
of these readouts can recover the ideal payoff in both worlds. -/
theorem frontier {M : Type} (store : Opponent → M) (t : ℕ) :
    (task (s.readout t)).Works store ↔
      store .fair ≠ store .kind ∨ s.delivered t = true ∨
      min (s.delay .fair + 2) (s.delay .kind + 2) ≤ t * s.simRate ∨
      3 ≤ t * s.proofRate := by
  rw [works_iff]
  simp only [Ne, readout_same]
  grind

/-- Executable policy. In the ambiguous case it cooperates. -/
def choose {M : Type} [DecidableEq M] (store : Opponent → M) (t : ℕ)
    (m : M) (o : Reading) : ActionPD :=
  select (store .fair, s.readout t .fair) m o

def earned {M : Type} [DecidableEq M] (store : Opponent → M) (t : ℕ) (w : Opponent) :=
  pay w (install (s.choose store t (store w) (s.readout t w)))

theorem choose_optimal {M : Type} [DecidableEq M] (store : Opponent → M) (t : ℕ) :
    (∀ w, s.earned store t w = pay w .prudent) ↔ (task (s.readout t)).Works store := by
  constructor
  · exact fun h => ⟨fun m _ => s.choose store t m, fun _ w => h w⟩
  · intro ok w
    have diff := (works_iff _ _).mp ok
    unfold earned
    rw [optimal_iff]
    cases w with
    | fair => simp [choose, select, move, reply]
    | kind =>
      simp [choose, select, move, reply]
      grind

end Setup

end Rati.Bridge.ProgramChoice.Deadline
