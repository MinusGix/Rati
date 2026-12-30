import Rati.Bridge.DemandSignal
import Rati.Bridge.ReuseHorizon

/-!
# How well must the first operation predict the majority?

The four rows are the two orderings of each 19-to-1 workload in the first
mixed replay. A pair of Booleans records (majority join, first join).
Equal prior on the two majorities. The first operation predicts the
majority with the same probability q in each direction.

Entries are measured raw allocation counts including setup. All actions
solved every problem. The first five columns are fixed plans. Column six
is the running first-request policy, which pays its own inspection cost.
The numbers are inputs to the theorems, cross-checked by mixed_demand.py.
-/

namespace DemandReceipts

open Rati.Math Rati.Learning Rati.Bridge.DemandSignal

abbrev World := Bool × Bool

/-- Pass, all four, join, meet, both notation rules, then the live policy. -/
def bill : World → Fin 6 → ℚ
  | (true, true) => ![5520364, 5113640, 4748743, 5541450, 4771449, 4757911]
  | (true, false) => ![5520424, 5114104, 4748919, 5541601, 4771515, 5554516]
  | (false, true) => ![5572683, 5450725, 5595140, 5083848, 5108428, 5604407]
  | (false, false) => ![5573086, 5450878, 5595507, 5083819, 5108746, 5096703]

def utility (x : World) (a : Fin 5) : ℚ := -bill x a.castSucc

variable (q : ℚ) (h : 1 / 2 ≤ q) (k : q ≤ 1)

def law (q : ℚ) (h : 1 / 2 ≤ q) (k : q ≤ 1) : ProbDist World ℚ where
  prob x := if x.1 = x.2 then q/2 else (1-q)/2
  nonneg x := by split <;> linarith
  sum_eq_one := by simp [Fintype.sum_prod_type]; ring

/-- Both notation rules are the best fixed plan throughout this family. -/
theorem fixed :
    blind (law q h k) utility = (law q h k).expect (fun x => utility x 4) := by
  unfold blind
  refine le_antisymm (finMax_le_iff.mpr ?_)
    (le_finMax (fun a => (law q h k).expect fun x => utility x a) 4)
  intro a
  fin_cases a <;>
    norm_num [utility, bill, law, ProbDist.expect, Fintype.sum_prod_type] <;> linarith

/-- A free observation first changes the best plan when join alone
beats the pair conditional on the stream starting with join. -/
theorem free_iff :
    blind (law q h k) utility < value (law q h k) utility Prod.snd ↔
      486712 / 509418 < q := by
  rw [fixed]
  constructor
  · intro better
    by_contra! small
    have ok : payoff (law q h k) utility Prod.snd (fun _ => 4) =
        value (law q h k) utility Prod.snd := by
      apply (attains_iff _ _ _ _).mpr
      intro s a
      cases s <;> fin_cases a <;>
        norm_num [score, law, utility, bill, Fintype.sum_prod_type, Finset.sum_filter] <;> linarith
    exact better.ne ok
  · intro large
    let d : Bool → Fin 5 := fun first => if first then 2 else 4
    apply lt_of_lt_of_le _ (le_finMax (payoff (law q h k) utility Prod.snd) d)
    norm_num [d, payoff, utility, bill, law, ProbDist.expect, Fintype.sum_prod_type]
    linarith

/-- The measured first-request rule needs higher reliability. It buys
the matching rule on *either* observation and pays to inspect the request. -/
theorem live_iff :
    blind (law q h k) utility < (law q h k).expect (fun x => -bill x 5) ↔
      1278980 / 1304561 < q := by
  rw [fixed]
  norm_num [utility, bill, law, ProbDist.expect, Fintype.sum_prod_type]
  constructor <;> intro <;> linarith

end DemandReceipts
