/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

/-!
# A Monitor for a List of Ideas: the Program

Several ideas predict the same stream. In each round each of them gives a chance to what then
happens. The program reads these chances and says when no idea on the list can be right throughout.
It also says what explains the stream better.

It runs learners that forget, at several rates, and compares them with each single idea. At the rate
`1` a learner quotes the average of all ideas, and at small rates it believes one of them for a
while. If a learner explains the past much better than each idea, the alarm rings.

All numbers are integers, and every rounding makes the alarm ring later, never sooner.
`Monitor.lean` proves that a false alarm has a chance of at most `2 ^ (-bits)`. This file does not
import Mathlib, so that the program is small and fast. `tools/Monitor.lean` reads the input and
prints the result.
-/

namespace Rati.Market.Monitor

/-- What the ideas said about what happened in one round: idea `i` gave it the chance
`chance[i] / den`. -/
structure Row (n : Nat) where
  chance : Vector Nat n
  den : Nat

/-! ## Products of many chances -/

/-- A number between `lo / 2 ^ scale` and `hi / 2 ^ scale`. -/
structure Score where
  lo : Nat
  hi : Nat
  scale : Nat
deriving Repr, DecidableEq

/-- Nothing has happened yet, and this has the chance `1`. -/
def Score.one : Score := ⟨2 ^ 64, 2 ^ 64, 64⟩

/-- Multiplication by `num / den`. The lower bound is rounded down and keeps at least 64 digits, and
the upper bound is rounded up. -/
def Score.mul (x : Score) (num den : Nat) : Score :=
  let k := den.log2 + 65 - (x.lo * num).log2
  ⟨x.lo * num * 2 ^ k / den, x.hi * num * 2 ^ k / den + 1, x.scale + k⟩

/-- Explanation `x` is better than `y` by at least the factor `2 ^ gain x y`. -/
def Score.gain (x y : Score) : Int :=
  (x.lo.log2 : Int) - x.scale - (y.hi.log2 + 1) + y.scale

/-- Explanation `x` is certainly better than `y` by the factor `2 ^ bits`. -/
def Score.beats (bits : Nat) (x y : Score) : Bool :=
  x.lo != 0 && decide ((bits : Int) ≤ x.gain y)

/-! ## Learners -/

/-- The sum of all entries. -/
def total {n : Nat} (v : Vector Nat n) : Nat := (List.ofFn fun i : Fin n => v[i]).sum

/-- How often the learner has been converted away from an idea, and whether it believes in it now.
A conversion is a fall of the idea's share from at least 19/20 to at most 1/20. -/
abbrev Turns := Nat × Bool

/-- A learner that forgets the part `rate / 2 ^ 20` of all shares after each round. Idea `i` has the
share `weights[i] / total weights`. -/
structure Learner (n : Nat) where
  rate : Nat
  weights : Vector Nat n
  score : Score
  turns : Vector Turns n

/-- One looks at the share `w / all` of an idea and counts. -/
def turn (x : Turns) (w all : Nat) : Turns :=
  if x.2 then (if 20 * w ≤ all then (x.1 + 1, false) else x)
  else (if 19 * all ≤ 20 * w then (x.1, true) else x)

def Learner.start (n rate : Nat) : Learner n where
  rate := rate
  weights := Vector.ofFn fun _ => 1
  score := Score.one
  turns := Vector.ofFn fun _ => turn (0, false) 1 (total (Vector.ofFn fun _ : Fin n => 1))

/-- The new weights: Bayes' rule, and then the part `rate / 2 ^ 20` is handed out again. They add up
to about `2 ^ 60`, and none of them is `0`. -/
def Learner.next {n : Nat} (l : Learner n) (row : Row n) : Vector Nat n :=
  let parts : Vector Nat n := Vector.ofFn fun i => l.weights[i] * row.chance[i]
  let got := total parts
  Vector.ofFn fun i => (2 ^ 20 - l.rate) * parts[i] * 2 ^ 40 / got + l.rate * 2 ^ 40 / n + 1

def Learner.step {n : Nat} (l : Learner n) (row : Row n) : Learner n :=
  let weights := l.next row
  let all := total weights
  { rate := l.rate
    weights := weights
    score := l.score.mul (total (Vector.ofFn fun i : Fin n => l.weights[i] * row.chance[i]))
      (total l.weights * row.den)
    turns := Vector.ofFn fun i => turn l.turns[i] weights[i] all }

/-! ## The monitor -/

/-- How well each idea and each learner has explained what happened so far. -/
structure State (n m : Nat) where
  ideas : Vector Score n
  learners : Vector (Learner n) m

def State.start (n : Nat) {m : Nat} (rates : Vector Nat m) : State n m where
  ideas := Vector.ofFn fun _ => Score.one
  learners := Vector.ofFn fun j => Learner.start n rates[j]

def State.step {n m : Nat} (s : State n m) (row : Row n) : State n m where
  ideas := Vector.ofFn fun i => s.ideas[i].mul row.chance[i] row.den
  learners := Vector.ofFn fun j => s.learners[j].step row

/-- What it costs to watch `m` learners at once, in bits. -/
def width (m : Nat) : Nat := (m - 1).log2 + 1

/-- Some learner explains the past better than idea `i`, by the factor `2 ^ bits` and the cost of
watching all learners. So `i` is not right throughout. -/
def State.refutes {n m : Nat} (s : State n m) (bits : Nat) (i : Fin n) : Bool :=
  (List.finRange m).any fun j => s.learners[j].score.beats (bits + width m) s.ideas[i]

/-- Some learner explains the past better than learner `j`, by the same factor. -/
def State.refutesLearner {n m : Nat} (s : State n m) (bits : Nat) (j : Fin m) : Bool :=
  (List.finRange m).any fun l => s.learners[l].score.beats (bits + width m) s.learners[j].score

/-- **The Alarm**: no idea on the list is right throughout. -/
def State.alarm {n m : Nat} (s : State n m) (bits : Nat) : Bool :=
  (List.finRange n).all fun i => s.refutes bits i

end Rati.Market.Monitor
