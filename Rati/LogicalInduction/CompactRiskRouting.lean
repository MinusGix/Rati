/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskQuotes

/-!
# Reading prices at a precision chosen before the current row

Trading on the selected copy is exactly equivalent to trading
on the original claim. All copies have the original payoff.
We also keep the equality when the very same orders are charged
a different price. This lets a single finite comparison cover
the cumulative profit through any fixed horizon.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open AdaptiveGraded GradedClaims
open Load (Schedule)
open Uniform (Recode Described Supplies)

variable {a : ℕ → ℚ} {C V : Type*} {i k : ℕ}
  {X Y : Market (ℕ × Φ) ℚ} {e : (C → V) → ℕ → Policy Φ}

namespace Routing

open Adaptive (freeze)
variable (p : ℕ → Policy Φ) (Q Z : Market (ℕ × Φ) ℚ)

def extract (n : ℕ) (j : Φ) := Z n (slot p (readout p Q) n, j)

theorem extract_eq : extract p Q Q = readout p Q := diagonal_eq ..

private theorem book (d : DayStrategy Φ ℚ) (seen : d.rank ≤ n)
    (eval : World → Φ → ℚ) (w : World) :
    portfolioProfit Z (copy eval)
        ((ordersAt (slot p (past p Q n)) n d).toPortfolio Q) w n =
      portfolioProfit (extract p Q Z) eval (d.toPortfolio (readout p Q)) w n := by
  have agree (i) (hi : i ≤ n) := slot_agree p (past_eq p Q n) i hi
  have look (x : ExpressibleFeature Φ ℚ) (valid : x.rank ≤ n) :
      (tagAt (slot p (past p Q n)) x).eval Q = x.eval (readout p Q) := by
    rw [tagAt_eval]
    apply x.eval_causal
    intro i hi
    rw [agree i (hi.trans valid)]
    exact congrFun (extract_eq p Q) i
  obtain ⟨l⟩ := d
  unfold DayStrategy.toPortfolio ordersAt
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨left, right⟩ := max_le_iff.mp seen
    simp only [List.map_cons, List.foldr_cons, portfolioProfit_add, portfolioProfit_single] at ih ⊢
    rw [ih right, look _ left, agree n le_rfl]
    rfl

theorem replay (eval : World → Φ → ℚ) (i n : ℕ) (w : World) :
    dayProfit Z (copy eval) ((route p i).toTrader Q) w n =
      dayProfit (extract p Q Z) eval (shiftTrader i ((p i).toTrader (readout p Q))) w n := by
  by_cases le : i ≤ n
  · simp only [dayProfit, shiftTrader, Policy.toTrader, route, ite_eq_left le]
    change portfolioProfit Z (copy eval) ((ordersAt (slot p (past p Q n)) n
      ((freeze p (past p Q n) i).day n)).toPortfolio Q) w n = _
    rw [Adaptive.freeze_agree p (past_eq p Q n) i n le_rfl]
    exact book p Q Z _ ((freeze p _ i).causal n) eval w
  simp [dayProfit, shiftTrader, Policy.toTrader, route, le, DayStrategy.toPortfolio]

theorem exploit (h : Cube W eval) (prices : Reader.UnitPrices Q)
    (win : ExploitsStream W eval (readout p Q) ((p i).toTrader (readout p Q))) :
    ExploitsStream W (copy eval) Q ((route p i).toTrader Q) := by
  let d := (p i).freeze (readout p Q)
  have delayed : ExploitsStream W eval (readout p Q)
      (shiftTrader i ((p i).toTrader (readout p Q))) := by
    apply Construction.shiftTrader_exploits i
      (C := ∑ n ∈ range i, (d.day n).l1Bound) _ _ win
    · exact sum_nonneg fun n _ => (d.day n).l1Bound_nonneg
    intro n before w live
    exact (d.dayProfit_le_l1Bound _ _ _ _ (readout_unit p Q prices) (h.unit w live)).trans
      (single_le_sum (fun n _ => (d.day n).l1Bound_nonneg) (mem_range.mpr before))
  refine GradedClaims.transfer ?_ delayed
  intro n w _
  rw [replay, extract_eq, sub_self]
  positivity

end Routing

end Risk

end Rati.LogicalInduction.Compact
