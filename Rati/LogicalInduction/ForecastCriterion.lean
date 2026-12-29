/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastComplexity

/-!
# A polynomial-time logical induction criterion

On the fair disclosure market, the original all-worlds criterion against
uniform polynomial-time desks is exactly the success test for polynomial
rational martingales. A third equivalent test uses predictors alone.
For general interior quotes the fresh-claim criterion tests likelihood
ratios on both children of each observed prefix.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

/-- All finite rational order lists computed in polynomial time, with
access to the entire disclosed history. -/
def desks (x : Path) : Set (Trader ℕ ℚ) := {T | ∃ F : Desk, Fast F ∧ run F x = T}

/-- Wagers placed only on the bit settling next. -/
def wagers (x : Path) : Set (Trader ℕ ℚ) := {T | ∃ q : Rule, Fast q ∧ wager x q = T}

def Safe (x : Path) := IsLogicalInductorStream (live x) payoff (desks x) (fair x)

/-- Rational martingale randomness in the bit-cost model.
No time bound is required of the sequence itself. -/
def Random (x : Path) := ∀ d : Rule, Fast d → Martingale coin d → ¬ Wins d x

def Unpredictable (p : Rule) (x : Path) :=
  ∀ f : Rule, Fast f → Proper f → ¬ Wins (capital p f) x

variable {x : Path} {p : Rule} {P : Market ℕ ℚ}

theorem wagers_subset (x : Path) : wagers x ⊆ desks x := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨_, fast_place hq, run_place q x⟩

theorem wagers_iff (h : Quotes x P p) (hp : Interior p) (hc : Fast p) :
    IsLogicalInductorStream (live x) payoff (wagers x) P ↔
      ∀ f : Rule, Fast f → Proper f → ¬ Peaks (capital p f) x := by
  constructor
  · intro safe f hf good hu
    exact safe _ ⟨_, fast_invest hc hf, rfl⟩ ((invest_iff h hp good).mpr hu)
  · rintro no _ ⟨q, hq, rfl⟩ he
    obtain ⟨a, _, hu⟩ := recover_wager h hp he
    exact no _ (fast_predict hc (fast_account hc hq a)) (predict_proper _ _) hu

theorem interior_iff (h : Quotes x P p) (hp : Interior p) (hc : Fast p)
    {δ : ℚ} (hδ : 0 < δ) (gap : ∀ n b, δ ≤ mass (p (past x n)) b) :
    IsLogicalInductorStream (live x) payoff (wagers x) P ↔ Unpredictable p x := by
  rw [wagers_iff h hp hc]
  exact forall_congr' fun f => forall_congr' fun _ => forall_congr' fun hf =>
    not_congr ((capital_game hp hf).peaks_iff hδ gap)

theorem safe_iff_prediction : Safe x ↔ Unpredictable coin x := by
  constructor
  · intro safe f hf good hu
    exact safe _ ⟨_, fast_place (fast_invest fast_coin hf), rfl⟩
      ((trade_forecast good).mpr hu)
  · rintro no _ ⟨F, hF, rfl⟩ he
    obtain ⟨a, _, hu⟩ := recover_book he
    exact no _ (fast_recover hF a) (recover_proper F a) hu

theorem safe_iff_wagers : Safe x ↔
    IsLogicalInductorStream (live x) payoff (wagers x) (fair x) := by
  rw [safe_iff_prediction, interior_iff (fair_quotes x) coin_interior fast_coin
    (δ := 1/2) (by norm_num) (fun _ b => by cases b <;> norm_num [coin, mass])]

theorem prediction_iff_game (hp : Interior p) (hc : Fast p) :
    Unpredictable p x ↔ ∀ d : Rule, Fast d → Martingale p d → ¬ Wins d x := by
  constructor
  · intro no d hd g hu
    exact no _ (fast_predict hc hd) (predict_proper _ _) (g.wins_predict hp hu)
  · intro no f hf good
    exact no _ (fast_capital hc hf) (capital_game hp good)

/-- The characterization concerns the actual logical induction
definition, including outstanding claims in all live worlds. -/
theorem criterion : Safe x ↔ Random x :=
  safe_iff_prediction.trans (prediction_iff_game coin_interior fast_coin)

end Rati.LogicalInduction.Forecast
