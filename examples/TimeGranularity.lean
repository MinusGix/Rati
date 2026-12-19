import Rati.Bridge.TimeGranularity

/-! Run with `lake build examples/TimeGranularity.lean`. -/

open Rati.Bridge.TimeGranularity Rati.Bridge.HistoryOrder

namespace TimeGranularityExamples

-- Two equal periods. The first period is then recorded in two halves.
def first : List (ℕ × ℕ) := [(2, 2), (2, 0)]
def second : List (ℕ × ℕ) := [(2, 0), (2, 3)]
def firstSplit : List (ℕ × ℕ) := [(1, 2), (1, 2), (2, 0)]
def secondSplit : List (ℕ × ℕ) := [(1, 0), (1, 0), (2, 3)]

def rows (s : List (ℕ × ℕ)) := (s.map Prod.snd).sum
def duration (s : List (ℕ × ℕ)) := (ticks s).sum

#guard ticks first = ticks firstSplit
#guard ticks second = ticks secondSplit
#guard rows first < rows second
#guard rows secondSplit < rows firstSplit
#guard duration first = 4 ∧ duration second = 6
#guard duration firstSplit = 4 ∧ duration secondSplit = 6

-- Value a change of activity, including the boundary from yesterday.
def changes (last : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (if last = a then 0 else 1) + changes a rest

#guard changes 2 (ticks first) = 1
#guard changes 0 (ticks firstSplit) = 2

-- The mean alone cannot tell these pairs apart.
#guard (0 + 2 : ℕ) = 1 + 1
#guard (0 ^ 2 + 2 ^ 2 : ℕ) > 1 ^ 2 + 1 ^ 2

/-- Alternating gains of two and losses of two, with a one-time fee of one. -/
def net (t : ℕ) : ℤ := if t = 0 then 1 else cycle 2 (-2) t

/-- Both clocks retain at least one boundary in every two ticks. They make
opposite strict recommendations at every positive sampled horizon. -/
theorem opposite_phases (k : ℕ) :
    total net (2 * k + 1) = 1 ∧ total net (2 * k + 2) = -1 := by
  have step (n : ℕ) : total net (n + 1) = total net n + net n :=
    Finset.sum_range_succ _ _
  have odd (n : ℕ) : net (2 * n + 1) = -2 := by simp [net, cycle]
  have even (n : ℕ) : net (2 * n + 2) = 2 := by simp [net, cycle]
  have lead : total net (2 * k + 1) = 1 := by
    induction k with
    | zero => simp [total, net]
    | succ k ih =>
      rw [Nat.mul_succ, step, even, step (2 * k + 1), odd, ih]
      decide
  exact ⟨lead, by rw [step (2 * k + 1), odd, lead]; decide⟩

end TimeGranularityExamples
