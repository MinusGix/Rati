import Rati.Market.Monitor

/-! Run with `lake env lean examples/Monitor.lean` after building the library.

Two ideas about a coin: `heads` gives heads the chance 9/10, and `tails` gives tails 9/10. -/

open Rati.Market.Monitor

namespace MonitorExamples

def coin (heads : Bool) : Row 2 := if heads then ⟨#v[9, 1], 10⟩ else ⟨#v[1, 9], 10⟩

/-- All shares are handed out again, or the part `1/16`. -/
def rates : Vector Nat 2 := #v[2 ^ 20, 2 ^ 16]

def run (xs : List Bool) : State 2 2 := (xs.map coin).foldl State.step (State.start 2 rates)

/-- The first round in which the alarm rings. -/
def alarmAt (bits : Nat) (xs : List Bool) : Option Nat :=
  (List.range (xs.length + 1)).find? fun t => (run (xs.take t)).alarm bits

def bothRefuted (xs : List Bool) : Bool := (run xs).refutesLearner 10 0

/-- How often each learner gave up each idea. -/
def conversions (xs : List Bool) : List (List Nat) :=
  (run xs).learners.toList.map fun l => l.turns.toList.map (·.1)

-- Heads, with one tail in ten: the first idea is right.
def steady : List Bool := (List.range 200).map (· % 10 != 9)
-- A hidden condition that lasts for 25 rounds.
def turns : List Bool := (List.range 200).map (· / 25 % 2 == 0)
-- Heads and tails take turns, so each idea is wrong in every second round.
def mixed : List Bool := (List.range 200).map (· % 2 == 0)

#guard alarmAt 10 steady = none
#guard (run steady).refutes 10 1
#guard !(run steady).refutes 10 0

-- Both lists have as many heads as tails. The alarm rings for both. In `mixed` the average gains
-- `log2 (0.25 / 0.09) = 1.47` bits in two rounds, and 11 bits are needed.
#eval (alarmAt 10 turns, alarmAt 10 mixed)
#guard alarmAt 10 turns = some 31
#guard alarmAt 10 mixed = some 16

-- But "both at once" is refuted only if the condition lasts.
#guard bothRefuted turns
#guard !bothRefuted mixed

-- The learner that forgets a little is converted each time. The average never is.
#eval conversions turns
#guard conversions turns = [[0, 0], [4, 3]]
#guard conversions mixed = [[0, 0], [0, 0]]

-- The scores enclose the true value, here for one round.
#guard ((run [true]).ideas[0]).lo * 10 ≤ 9 * 2 ^ ((run [true]).ideas[0]).scale
#guard 9 * 2 ^ ((run [true]).ideas[0]).scale ≤ ((run [true]).ideas[0]).hi * 10

/-- info: 'Rati.Market.Monitor.alarm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alarm_le

end MonitorExamples
