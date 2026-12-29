/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastRecovery
import Rati.LogicalInduction.EffectiveTrader

/-!
# Eliminating positions in distant maturities

An algorithm prints an entire finite list of orders at each prefix.
To recover its effective stake, replay it on every prefix up to the
present and sum all orders for the current claim. This is a uniform
reduction. The only extra constant needed to recover a forecast is a
rational loss bound.
-/

namespace Rati.LogicalInduction.Forecast

open Universal Universal.Effective

abbrev Orders := Order ℕ
abbrev Desk := Word → Orders

noncomputable def run (F : Desk) (x : Path) : Trader ℕ ℚ := fun n => shares (F (past x n))

/-- A forecast's trading strategy prints just one order on each date. -/
def place (q : Rule) : Desk := fun w => [(w.length, q w)]

theorem run_place (q : Rule) (x : Path) : run (place q) x = wager x q := by
  funext n
  simp [run, place, wager]

def quantity (o : Orders) (i : ℕ) : ℚ :=
  (o.map fun u => if u.1 = i then u.2 else 0).sum

theorem quantity_eq (o : Orders) (i : ℕ) : quantity o i = shares o i := by
  induction o with
  | nil => simp [quantity]
  | cons u o ih =>
    simp [quantity] at ih
    simp [quantity, Finsupp.single_apply, ih]

def settle (F : Desk) : Rule := fun w =>
  ∑ j ∈ Finset.range (w.length + 1), quantity (F (w.take j)) w.length

theorem settle_eq (F : Desk) (x : Path) (n : ℕ) :
    settle F (past x n) = net (run F x) n := by
  rw [settle, past_length, net, holdings, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun j hj => by
    rw [quantity_eq, take_past x (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rfl

theorem cash_eq (F : Desk) (x : Path) (n : ℕ) :
    balance coin (settle F) (past x n) = cash x (net (run F x)) n := by
  simp only [balance_past, settle_eq, cash, coin, edge]

variable {F : Desk} {x : Path} {B : ℚ}

/-- Discard all pending positions except the one that is about to settle.
The lower bound transfers even on the other branch. -/
theorem backed_settle
    (h : ∀ n, reserve (holdings (run F x) n) n ≤ B + cash x (net (run F x)) n) :
    Backed coin (account coin (settle F) B) x := by
  refine ⟨fun _ => account_fair .., fun n b => ?_⟩
  rw [account_snoc, account, cash_eq, settle_eq]
  have l : |net (run F x) n| / 2 ≤ B + cash x (net (run F x)) n :=
    (reserve_le _ n).trans (h n)
  have a := le_abs_self (net (run F x) n)
  have c := neg_le_abs (net (run F x) n)
  cases b <;> norm_num [edge, bit, coin] <;> linarith

/-- The normalized forecasting rule. -/
def recover (F : Desk) (B : ℚ) := predict coin (account coin (settle F) B)

theorem recover_proper (F : Desk) (B : ℚ) : Proper (recover F B) := predict_proper coin _

theorem book_capital
    (h : ∀ n, reserve (holdings (run F x) n) n ≤ B + cash x (net (run F x)) n)
    (n : ℕ) :
    B * capital coin (recover F B) (past x n) = B + cash x (net (run F x)) n := by
  simpa only [account, balance_nil, add_zero, cash_eq, recover] using
    (backed_settle h).recover coin_interior n

/-- No appeal to an oracle giving the signs of future outcomes is used. -/
theorem recover_book (he : ExploitsStream (live x) payoff (fair x) (run F x)) :
    ∃ a : ℚ, 0 < a ∧ Wins (capital coin (recover F a)) x := by
  obtain ⟨⟨b, h⟩, hu⟩ := book_iff.mp he
  let a := |b| + 1
  have ha : 0 < a := by unfold a; positivity
  have hb : b ≤ a := by unfold a; linarith [le_abs_self b]
  refine ⟨a, ha, fun M => ?_⟩
  obtain ⟨n, hn⟩ := hu (a*M-a)
  refine ⟨n, lt_of_mul_lt_mul_left ?_ ha.le⟩
  rw [book_capital (fun i => (h i).trans (add_le_add_left hb _))]
  linarith

theorem trade_forecast {f : Rule} (hf : Proper f) :
    ExploitsStream (live x) payoff (fair x) (run (place (invest coin f)) x) ↔
      Wins (capital coin f) x := by
  rw [run_place, fair_invest_iff hf]

end Rati.LogicalInduction.Forecast
