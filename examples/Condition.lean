import Rati.Market.Condition

/-! Run with `lake env lean examples/Condition.lean` after building the library.

Two ideas about a coin take turns. Which of the questions says when? -/

open Rati.Market.Monitor

namespace ConditionExamples

def coin (heads : Bool) : Row 2 := if heads then ⟨#v[9, 1], 10⟩ else ⟨#v[1, 9], 10⟩

/-- All shares are handed out again in each round, or 1/16 of them, or 1/2048. -/
def rates : Vector Nat 3 := #v[2 ^ 20, 2 ^ 16, 2 ^ 9]
/-- The belief always starts afresh, or in one of eight rounds. -/
def firsts : Vector Nat 2 := #v[2 ^ 20, 2 ^ 17]

/-- The answers to three questions before round `t`, and whether heads came up. -/
abbrev Stream := List (Vector Nat 3 × Bool)

def guides (c : Condition 3) (xs : Stream) : Vector (Guide 2) 2 := firsts.map fun rate =>
  xs.foldl (fun g x => g.step (c.look x.1) (coin x.2)) (Guide.start 2 rate)

/-- Any table gives a true bound. Equal shares are good enough here. -/
def bound (c : Condition 3) (xs : Stream) : Score :=
  ceiling (fun _ => #v[1, 1]) (xs.map fun x => (c.look x.1, coin x.2))

def learners (xs : Stream) : State 2 3 :=
  (xs.map fun x => coin x.2).foldl State.step (State.start 2 rates)

def found (c : Condition 3) (xs : Stream) : Bool :=
  matters 10 c (guides c xs) (bound [] xs) (learners xs) (guides [] xs)

/-- Numbers without any order. -/
def noise : Nat → Nat
  | 0 => 1
  | t + 1 => (noise t * 1103515245 + 12345) % 2 ^ 31

/-- The side that comes up in round `t`, if the coin is turned over in some rounds. In one of ten
rounds it lands on the other side. -/
def side (turned : Nat → Bool) (t : Nat) : Bool := turned t ^^ t % 10 == 9

/-- Question 0 tells whether the coin is turned over. Question 1 is about something else, and
question 2 is the side that came up last. -/
def stream (turned : Nat → Bool) (rounds : Nat) : Stream := (List.range rounds).map fun t =>
  (#v[(turned t).toNat, t / 7 % 2, (side turned (t - 1)).toNat], side turned t)

-- The coin is turned over after every 8 rounds.
def often := stream (· / 8 % 2 == 1) 400

#guard found [0] often
#guard !found [1] often
-- With question 0 nothing else is missing. Without it, something is.
def incomplete (c : Condition 3) (xs : Stream) : Bool :=
  outdone 10 ([0] : Condition 3) (guides [0] xs) (bound c xs)
#guard !incomplete [0] often
#guard incomplete [1] often
-- Two useless questions cost more than one.
#guard (Condition.cost ([1, 2] : Condition 3), Condition.cost ([1] : Condition 3)) = (7, 4)

-- What is given does not count twice. In each block of 8 rounds the coin lands on one side, and
-- nobody knows why. Question 0 tells whether a block begins, question 1 is the name of the block,
-- and question 2 is the place in it. Each of them says when to forget what was right before. Once
-- question 0 is given, the others have nothing to add.
def beyond (base c : Condition 3) (xs : Stream) : Bool :=
  matters 10 c (guides c xs) (bound base xs) (learners xs) (guides base xs)
def alike : Stream := (List.range 2400).map fun t =>
  (#v[(t % 8 == 0).toNat, t / 8, t % 8], noise (t / 8) / 2 ^ 16 % 2 == 0)

#guard [[0], [1], [2]].all (found · alike)
#guard [[1], [2], [0, 1], [0, 2]].all (!beyond [0] · alike)
-- A question that matters is still found if a useless one is given.
#guard beyond [1] [0] often

-- Few changes say little: a coin that is turned over once in 2000 rounds. Whoever remembers what
-- was right before needs no question, and nobody can tell which of many things changed just then.
def once := stream (· ≥ 1000) 2000
#guard !found [0] once
#guard (learners once).refutesFixed 10 (bound [] once)

-- Right all at once, but not with equal shares: about four of five rounds are heads, in no order. A
-- learner that switches beats the *average* of both ideas, but not their best mix.
def sharp (heads : Bool) : Row 2 := if heads then ⟨#v[99, 1], 100⟩ else ⟨#v[1, 99], 100⟩
def mostly : List (Row 2) := (List.range 1000).map fun t => sharp (noise t / 2 ^ 16 % 5 != 0)
def mixed : State 2 2 := mostly.foldl State.step (State.start 2 #v[2 ^ 20, 2 ^ 19])
#guard mixed.alarm 10
#guard mixed.refutesLearner 10 0
#guard !mixed.refutesFixed 10 (ceiling (fun _ => #v[80, 20]) (mostly.map fun row => ([], row)))

/-- info: 'Rati.Market.Monitor.matters_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matters_le

/-- info: 'Rati.Market.Monitor.left_out_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms left_out_le

/-- info: 'Rati.Market.Monitor.refutesFixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refutesFixed_le

end ConditionExamples
