import Rati.Counterfactual.TraceMemory

/-! Run with `lake env lean examples/Traces.lean` after building the library. -/

open Rati.Physics Rati.Counterfactual.SharedPremise

namespace Traces

abbrev Port := Fin 3
abbrev Wire := Fin 4

def separate (r : Port) : Finset Port := {r}
def shared (_ : Port) : Finset Port := {0}
def allPorts (_ : Port) := true

-- Signals arrive a tick apart and fade after three ticks.
def snapshot (t : ℕ) :=
  Trace.window allPorts Fin.val (fun r => r.val + 3) t

def timeline (path : Port → Finset Port) (e f : ℕ) :=
  (List.range 6).map fun t => Trace.reliable path (snapshot t) e f

#eval timeline separate 0 1
#eval timeline shared 0 1
#guard timeline separate 0 1 = [false, false, true, false, false, false]
#guard timeline separate 1 0 = [false, true, true, true, false, false]
#guard timeline shared 0 1 = [false, false, false, false, false, false]

-- Two circuits each see two routes. They share the middle one.
def west (r : Port) := decide (r ≠ 2)
def east (r : Port) := decide (r ≠ 0)

#guard !Trace.reliable separate west 0 1
#guard !Trace.reliable separate east 0 1
#guard Trace.reliable separate (fun r => west r || east r) 0 1

-- Now each signal lasts only one tick. Retain the three successive observations.
def pulse (t : Port) :=
  Trace.window allPorts Fin.val (fun r => r.val + 1) t.val

def fixedFault := Trace.persistent separate pulse 0 1
def movingFault := Trace.batch fun t => Trace.fanout separate (pulse t) 0 1

#guard ∀ t, Trace.reliable separate (pulse t) 0 1 = false

theorem fixed_ok : fixedFault.Recoverable := by
  rw [fixedFault, Trace.persistent_iff]
  decide

theorem moving_lost : ¬ movingFault.Recoverable := by
  rw [movingFault, Trace.changing_iff]
  decide

-- Five reports. The first three all depend on the same faulty component.
def upstream (r : Fin 5) : Port :=
  if r.val < 3 then 0 else if r.val = 3 then 1 else 2

def branch (r : Fin 5) : Finset Port := {upstream r}

def report (r : Fin 5) := some (decide (r.val < 3))

example : Trace.Possible branch (fun _ => true) 0 1 false report := by
  exact ⟨∅, {0}, by decide, by decide, by decide⟩

#eval ((List.finRange 5).map report, Trace.decode branch (fun _ => true) 0 1 report)
#guard Trace.reliable branch (fun _ => true) 0 1
#guard Trace.decode branch (fun _ => true) 0 1 report = false

-- With one erasure as well as one fault we need a fourth separate source.
#guard !Trace.reliable branch (fun _ => true) 1 1
#guard Trace.reliable (fun r : Fin 4 => {r}) (fun _ => true) 1 1

-- Only the physical persistence assumption changes between the next two optima.
def switch : Menu Wire Bool where
  protect side := if side then {1} else {0}
  cost _ := 2

theorem price {O : Type} (T : Trace Bool O) (budget : ℕ) :
    switch.Through T 3 budget ↔ (T.Recoverable ∧ 5 ≤ budget) ∨ 8 ≤ budget :=
  switch.through_iff (k := 2) (c := 2) (by decide) (by decide)
    (by decide) (by decide) T 3 budget

example (budget : ℕ) : switch.Through fixedFault 3 budget ↔ 5 ≤ budget := by
  rw [price]
  simp only [fixed_ok, true_and]
  omega

example (budget : ℕ) : switch.Through movingFault 3 budget ↔ 8 ≤ budget := by
  rw [price]
  simp [moving_lost]

-- Buy samples before observing the world. At reading weight four, three
-- distinct sources at fee one save one unit. At fee two, skip the trace.
theorem purchase (fee budget : ℕ) :
    switch.Buy upstream Finset.univ 0 1 fee 4 budget ↔
      fee * 3 + 6 ≤ budget ∨ 10 ≤ budget := by
  rw [switch.buy_iff (k := 2) (c := 2) (by decide) (by decide) (by decide) (by decide)]
  rw [and_iff_right (by decide)]

example (budget : ℕ) : switch.Buy upstream Finset.univ 0 1 1 4 budget ↔ 9 ≤ budget := by
  rw [purchase]
  omega

example (budget : ℕ) : switch.Buy upstream Finset.univ 0 1 2 4 budget ↔ 10 ≤ budget := by
  rw [purchase]
  omega

-- A complete execution at the tick when all three routes are live.
-- The first route is inverted, the other two are faithful.
def trial (S : Finset Wire) (i q : Wire) :=
  let A : Finset Wire := {0, 1}
  let bits := Menu.pairRecord A S
  let o := fun r : Port => some (bits.1 != decide (r = 0))
  let layout := Trace.decode separate (snapshot 2) 0 1 o
  let t := switch.pairRead A (layout, bits.2) i q
  ((repaired Wire).conduct S t, (repaired Wire).spent (switch.price bits.1 i) S t)

#eval trial {0, 2} 2 2
#guard ∀ S, ∀ i q, trial S i q = (decide (q ∈ S), 1)

end Traces
