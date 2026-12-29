import Rati.Bridge.DemandSignal

/-!
# Four purchase plans for two operations

Two independent fair requests arrive. A helper saves ten units if its
operation appears at least once. Each helper costs `p`. The buyer can pass,
buy one, or buy both. Seeing the first request still leaves the second
request unknown. These are illustrative payoffs.
-/

namespace DemandSignalExamples

open Rati.Math Rati.Learning Rati.Bridge.DemandSignal

abbrev Requests := Bool × Bool
abbrev Plan := Bool × Bool

def law : ProbDist Requests ℚ := .uniform

def net (gain price : ℚ) (buy : Bool) : ℚ := if buy then gain - price else 0

def utility (p : ℚ) (x : Requests) (a : Plan) : ℚ :=
  net (if x.1 || x.2 then 10 else 0) p a.1 +
  net (if !x.1 || !x.2 then 10 else 0) p a.2

theorem before (p : ℚ) : blind law (utility p) = 2 * max (15/2 - p) 0 := by
  have eq : (fun a => law.expect fun x => utility p x a) =
      fun a => net (15/2) p a.1 + net (15/2) p a.2 := by
    funext a
    rcases a with ⟨i, j⟩
    cases i <;> cases j <;>
      norm_num [law, utility, net, ProbDist.expect, Fintype.sum_prod_type] <;> ring
  rw [blind, eq, finMax_prod_add, finMax_bool, two_mul]
  rfl

theorem first (p : ℚ) :
    value law (utility p) Prod.fst = max (10 - p) 0 + max (5 - p) 0 := by
  have eq (s : Bool) : score law (utility p) Prod.fst s =
      fun a => net (if s then 5 else 5/2) (p/2) a.1 + net (if s then 5/2 else 5) (p/2) a.2 := by
    funext a
    rcases a with ⟨i, j⟩
    cases s <;> cases i <;> cases j <;>
      norm_num [score, law, utility, net, Finset.sum_filter, Fintype.sum_prod_type] <;> ring
  rw [value_eq, Fintype.sum_bool, eq, eq, finMax_prod_add, finMax_prod_add]
  simp [finMax_bool, net, max_def]
  grind

/-- The signal has value only at intermediate prices. At low prices
buying both is optimal on either signal. At high prices always pass. -/
theorem premium (p : ℚ) :
    value law (utility p) Prod.fst - blind law (utility p) = max 0 (min (p - 5) (10 - p)) := by
  rw [before, first]
  simp only [max_def, min_def]
  grind

theorem worth (p fee : ℚ) (nonneg : 0 ≤ fee) :
    (∃ d : Bool → Plan, ∀ a, (law.expect fun x => utility p x a) <
        payoff law (utility p) Prod.fst d - fee) ↔ 5 + fee < p ∧ p + fee < 10 := by
  rw [worth_iff, premium, lt_max_iff, or_iff_right (not_lt.mpr nonneg), lt_min_iff]
  grind

/-- At price four, even a free first look cannot improve on buying both.
Seeing both requests would save another two units in expectation. -/
theorem partial_information :
    blind law (utility 4) = 7 ∧ value law (utility 4) Prod.fst = 7 ∧
      value law (utility 4) id = 9 := by
  rw [before, first, perfect_eq]
  decide +kernel

end DemandSignalExamples
