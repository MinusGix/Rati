/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.MonitorCore
import Std.Data.HashMap

/-!
# Which Condition Is Missing: the Program

`MonitorCore.lean` says that a condition is missing, and not which one. Here one also knows
something before each round, as the answers to a list of questions, and some of them may say when to
believe which idea. This program takes a few of the questions and says how well they explain the
past.

It carries one belief from round to round. For each combination of answers it learns how often the
belief stays where it is, and where it goes otherwise. So a condition can say which idea is right,
or only when this may change.

Anybody may choose the questions, in any way and after looking at everything. `Condition.lean`
proves that the program is still seldom wrong, because it charges for the choice. All numbers are
integers, and every rounding works against the condition. This file does not import Mathlib.
-/

namespace Rati.Market.Monitor

/-- What the belief did so far after some answers, as counts in units of `1 / 2 ^ 20`: how often it
stayed, and how often it started afresh with each idea. -/
structure Habit (n : Nat) where
  stay : Nat
  go : Vector Nat n

/-- What one guesses at first, with the weight of two rounds: the belief changes with the chance
`rate / 2 ^ 20`, and then all ideas are equally likely. -/
def Habit.start (n rate : Nat) : Habit n where
  stay := 2 * (2 ^ 20 - rate)
  go := Vector.ofFn fun _ => 2 * rate / n + 1

/-- A learner that uses answers. Its belief in idea `i` is `belief[i] / total belief`. -/
structure Guide (n : Nat) where
  first : Habit n
  belief : Vector Nat n
  habits : Std.HashMap (List Nat) (Habit n)
  score : Score

def Guide.start (n rate : Nat) : Guide n where
  first := Habit.start n rate
  belief := Vector.ofFn fun _ => 2 ^ 40 / n + 1
  habits := ∅
  score := Score.one

def Guide.habit {n : Nat} (g : Guide n) (answers : List Nat) : Habit n :=
  g.habits.getD answers g.first

/-- The shares before a round, once the answers are known: what stays, and what is handed out. -/
def Guide.weights {n : Nat} (g : Guide n) (answers : List Nat) : Vector Nat n :=
  let habit := g.habit answers
  let all := total g.belief
  Vector.ofFn fun i => habit.stay * g.belief[i] + habit.go[i] * all

/-- What one should think of a round after it: the belief stayed where it was, or went to an idea.
The counts grow by the chances of this. -/
def Habit.grow {n : Nat} (habit : Habit n) (belief : Vector Nat n) (row : Row n) (got : Nat) :
    Habit n :=
  let all := total belief
  let stayed := habit.stay * total (Vector.ofFn fun i : Fin n => belief[i] * row.chance[i])
  { stay := habit.stay + stayed * 2 ^ 20 / got
    go := Vector.ofFn fun i => habit.go[i] + habit.go[i] * all * row.chance[i] * 2 ^ 20 / got }

/-- One more round. The belief follows Bayes' rule. -/
def Guide.step {n : Nat} (g : Guide n) (answers : List Nat) (row : Row n) : Guide n :=
  let weights := g.weights answers
  let parts : Vector Nat n := Vector.ofFn fun i => weights[i] * row.chance[i]
  let got := total parts
  let habit := (g.habit answers).grow g.belief row got
  let score := g.score.mul got (total weights * row.den)
  -- The table of habits is used last, so that it can be changed in place.
  match g with
  | ⟨first, _, habits, _⟩ =>
    { first := first
      belief := Vector.ofFn fun i => parts[i] * 2 ^ 40 / got + 1
      habits := habits.insert answers habit
      score := score }

/-- Some of the `q` questions, in any order. -/
abbrev Condition (q : Nat) := List (Fin q)

/-- The answers to the chosen questions. -/
def Condition.look {q : Nat} (c : Condition q) (answers : Vector Nat q) : List Nat :=
  c.map fun j => answers[j]

/-- What it costs to choose these questions, in bits. The costs of all choices add up to at most one
bet: the sum of all `2 ^ (-cost)` is at most `1`. -/
def Condition.cost {q : Nat} (c : Condition q) : Nat := c.length * (width q + 1) + 1

/-! ## All fixed shares at once

Maybe one should always believe the same after the same answers, and only does not know what. No
learner has to be beaten then, but the best shares in hindsight. Nobody has to find these exactly.
Any table of shares will do, and the program counts how much more there could have been. -/

/-- One round, with the answers that were known before it. -/
abbrev Entry (n : Nat) := List Nat × Row n

/-- What is counted for one combination of answers: in how many rounds it was given, and for each
idea how much better it was in these rounds than the table, added up in units of `1 / 2 ^ 40`. -/
structure Tally (n : Nat) where
  rounds : Nat
  sums : Vector Nat n

def Tally.none {n : Nat} : Tally n := ⟨0, Vector.ofFn fun _ => 0⟩

/-- The shares of the table, and the chance that it gives, as `got / (total shares * row.den)`. -/
def sharesIn {n : Nat} (table : List Nat → Vector Nat n) (answers : List Nat) : Vector Nat n :=
  Vector.ofFn fun i => (table answers)[i] + 1

def gotBy {n : Nat} (shares : Vector Nat n) (row : Row n) : Nat :=
  total (Vector.ofFn fun i : Fin n => shares[i] * row.chance[i])

def Tally.add {n : Nat} (x : Tally n) (shares : Vector Nat n) (row : Row n) : Tally n where
  rounds := x.rounds + 1
  sums := Vector.ofFn fun i =>
    x.sums[i] + (row.chance[i] * total shares * 2 ^ 40 / gotBy shares row + 1)

def tallies {n : Nat} (table : List Nat → Vector Nat n) (record : List (Entry n)) :
    Std.HashMap (List Nat) (Tally n) :=
  record.foldl (init := ∅) fun all x =>
    all.insert x.1 ((all.getD x.1 Tally.none).add (sharesIn table x.1) x.2)

def Tally.most {n : Nat} (x : Tally n) : Nat := x.sums.toList.foldl max 1

/-- **All Fixed Shares at Once**: no table of shares explains the record better than the upper bound
of this score, whatever `table` is. -/
def ceiling {n : Nat} (table : List Nat → Vector Nat n) (record : List (Entry n)) : Score :=
  let all := tallies table record
  record.foldl (init := Score.one) fun score x =>
    let tally := all.getD x.1 Tally.none
    let shares := sharesIn table x.1
    score.mul (gotBy shares x.2 * tally.most) (total shares * x.2.den * (tally.rounds * 2 ^ 40))

/-! ## What is certain -/

/-- One of the guides explains the past better than `x`, by the factor `2 ^ bits` and the cost of
choosing the questions and the guide. -/
def outdone {n g q : Nat} (bits : Nat) (c : Condition q) (guides : Vector (Guide n) g) (x : Score) :
    Bool :=
  (List.finRange g).any fun j => guides[j].score.beats (bits + width g + c.cost) x

/-- **The Condition Matters**: it explains the past better than every explanation that does not use
the answers. These are all mixes of the ideas with fixed shares, by their common bound `fixed`, the
learners of the monitor, and guides that have no questions. Each idea on its own is such a mix.

Some questions may be given, such as whether a new job begins. Then `fixed` and `plain` know the
answers to these, and the condition has to matter beyond them. -/
def matters {n m g q : Nat} (bits : Nat) (c : Condition q) (guides : Vector (Guide n) g)
    (fixed : Score) (s : State n m) (plain : Vector (Guide n) g) : Bool :=
  outdone bits c guides fixed &&
    ((List.finRange m).all fun j => outdone bits c guides s.learners[j].score) &&
      (List.finRange g).all fun j => outdone bits c guides plain[j].score

/-- **It Helps to Switch**: some learner explains the past better than all mixes with fixed shares,
by the factor `2 ^ bits` and the cost of watching all learners. So these ideas are not right all at
once either, whatever their shares may be. -/
def State.refutesFixed {n m : Nat} (s : State n m) (bits : Nat) (fixed : Score) : Bool :=
  (List.finRange m).any fun j => s.learners[j].score.beats (bits + width m) fixed

end Rati.Market.Monitor
