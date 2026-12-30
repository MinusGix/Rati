import examples.QuoteAudit
import Rati.LogicalInduction.AdaptiveRepair
import Rati.LogicalInduction.QuotePrecision

/-!
# Test the balanced forecast with no solution as input

The orders use the published prices, the two rows of the table and
the update budget. The exact pilot solution is used only in the proof.
-/

namespace QuoteLearning

open Rati.LogicalInduction AdaptiveDescent QuoteDescent
open ActivationQuotes QuoteAudit

def schedule : AdaptiveHull.Schedule Claim := fun _ _ => panel

theorem unit : UnitPrices panel hybrid := by
  refine ⟨?_, ?_, le_of_lt zero_lt_one⟩
  · change ∀ i : Fin 2, ∀ j : Fin 5, _
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · change ∀ j : Fin 5, _
    intro j
    fin_cases j <;> decide +kernel

theorem loss_eq (n : ℕ) : loss schedule market n = radius ^ 2 := by
  change (max 0 (panel.distance hybrid - 0)) ^ 2 = _
  rw [sub_zero, exact_distance, max_eq_right (show 0 ≤ radius from solution.nonneg)]

/-- On every prefix the critic earns at least the number of dates
times the squared distance, less one unit of startup capital. -/
theorem lower (rule : Blend) (w : Bool) (N : ℕ) :
    ((N : ℚ) + 1) * radius ^ 2 ≤
      worldProfit market payoff ((critic rule schedule).toTrader market) w N + 1 := by
  have p := prefix_bound rule schedule (P := market) (W := worlds) (eval := payoff)
    (fun _ => unit) (fun _ z _ => covered z) N w (Set.mem_univ _)
  simpa only [loss_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_succ] using p

/-- Non-exploitation by even one of the two rules rules out a constant
publication of these prices. -/
theorem exploit (rule : Blend) :
    ExploitsStream worlds payoff market ((critic rule schedule).toTrader market) := by
  have pos : 0 < radius ^ 2 := by decide +kernel
  constructor
  · refine ⟨1, fun N w _ => ?_⟩
    have h := lower rule w N
    have nonneg : 0 ≤ ((N : ℚ) + 1) * radius ^ 2 :=
      mul_nonneg (by positivity) pos.le
    linarith only [h, nonneg]
  · intro M
    obtain ⟨N, h⟩ := exists_nat_gt ((M+1) / radius ^ 2)
    refine ⟨N, false, Set.mem_univ _, ?_⟩
    linarith only [lower rule false N, (div_lt_iff₀ pos).mp h, pos]

def gains (b : Blend) (T : ℕ) : List ℚ :=
  let h := positions b panel T hybrid
  [false,true].map fun w =>
    ∑ j, h.get j * (panel.read hybrid j - panel.read (payoff w) j)

/- Symbolic and direct evaluation agree on a short run. The symbolic
tree expands shared computations, so use direct evaluation thereafter. -/
#guard ((terms .proportional panel 0 2).get 1).val.eval market == 46753341 / 3502000000
#guard (positions .proportional panel 2 hybrid).get 1 == 46753341 / 3502000000
#guard ((terms .priority panel 0 2).get 1).val.eval market == 0
#guard (positions .priority panel 2 hybrid).get 1 == 0
#guard (gains .proportional 2).any (· < 0)
#guard (gains .proportional 3).all (0 < ·)
#guard (gains .priority 64).any (· < 0)
#guard (gains .priority 256).all (1/1000 < ·)

/-- The actual returned mixture can reverse the quoted decision before
the portfolio has made a positive profit on every row. -/
def chooseRight (b : Blend) (T : ℕ) : Bool :=
  let z := (result b panel hybrid T).2
  decide (z.get 3 < z.get 2)

#guard chooseRight .proportional 1
#guard (List.range 7).all (fun i => !(chooseRight .priority (i+1)))
#guard chooseRight .priority 8
#guard chooseRight .priority 256
#guard (result .priority panel hybrid 8).1 == positions .priority panel 8 hybrid

end QuoteLearning
