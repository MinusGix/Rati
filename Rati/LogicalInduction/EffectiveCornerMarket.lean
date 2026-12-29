/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerBooks
import Rati.LogicalInduction.Adaptive

/-!
# Clearing two firms that read different prices

The firms must be solvent on every unit price path. To use the grid
argument we need control only over the number of shares of the newly
listed copy, and only as a function of the other firm's price.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open OpenFrontier Existence Finset Adaptive Reader

variable {P Q : Prices} {n : ℕ}

structure Desk where
  trade : Prices → Trader Claim ℚ
  causal : ∀ {P Q : Prices} {n : ℕ}, (∀ d ≤ n, P d = Q d) → trade P n = trade Q n
  listed : ∀ P, Listed (trade P)
  funded : ∀ P, UnitPrices P → Funded P (trade P)

namespace Desk

variable (l r : Desk)

def assets (P : Prices) (n : ℕ) := start P (l.trade P) n

theorem before (past : ∀ d < n, P d = Q d) : l.assets P n = l.assets Q n := by
  have same (w) : ∑ i ∈ range n, dayProfit P payout (l.trade P) w i =
      ∑ i ∈ range n, dayProfit Q payout (l.trade Q) w i := by
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [dayProfit, dayProfit, profit_value, profit_value,
      l.causal (fun _ h => past _ (h.trans_lt lt)), past i lt]
  exact congrArg₂ Balance.mk (same none) (same all)

def request (P : Prices) (n : ℕ) (a b : ℚ) :=
  l.trade (spliceMarket P n (row n a b)) n (some n)

def next (P : Prices) (n : ℕ) (a b : ℚ) :=
  l.assets (spliceMarket P n (row n a b)) (n + 1)

theorem next_entry (prices : UnitPrices P) (n : ℕ) (a : ℚ) (ha : Box a) (b : ℚ) (hb : Box b) :
    Entry (l.assets P n) (l.next P n a b) a b (l.request P n a b) := by
  let Q := spliceMarket P n (row n a b)
  have hq : UnitPrices Q := spliceMarket_01 prices (row_unit n ha hb)
  rw [← l.before (Q := P) (P := Q) (fun d hd => spliceMarket_eq_of_lt P n _ hd)]
  exact entry (spliceMarket_self P n _) (l.listed Q) (l.funded Q hq)

/-- Profits on the two permanent worlds are checked together. -/
def Good (P : Prices) (n : ℕ) : Prop :=
  (l.assets P n).mean + (r.assets P n).mean ≤ 0

def Pass (P : Prices) (n : ℕ) : Prop :=
  Good l r P (n + 1) ∧ -241 ≤ l.trade P n (some n) ∧ -241 ≤ r.trade P n (some n)

theorem pass_congr (past : ∀ d ≤ n, P d = Q d) :
    Pass l r P n ↔ Pass l r Q n := by
  have through : ∀ d < n + 1, P d = Q d := fun d h => past d (Nat.le_of_lt_succ h)
  unfold Pass Good
  rw [l.before through, r.before through, l.causal past, r.causal past]

def Left : Prop := ∀ P, UnitPrices P → ∀ n, Vertical (l.request P n)

def Right : Prop := ∀ P, UnitPrices P → ∀ n, Vertical (fun b a => l.request P n a b)

variable {l r}

theorem post (left : l.Left) (right : r.Right) (n : ℕ) (h : History Claim) :
    ∃ q : Proposer.Quote Claim, Good l r h.val n →
      Pass l r (spliceMarket h.val n q.val) n := by
  by_cases good : Good l r h.val n
  · obtain ⟨a, ha, b, hb, ok⟩ := clear ((l.funded _ h.property).start_ok n)
      ((r.funded _ h.property).start_ok n) good (l.next_entry h.property n)
      (r.next_entry h.property n) (left _ h.property n) (right _ h.property n)
    exact ⟨⟨row n a b, row_unit n ha hb⟩, fun _ => ok⟩
  exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun yes => (good yes).elim⟩

theorem market (left : l.Left) (right : r.Right) :
    ∃ P : Prices, UnitPrices P ∧
      (∀ n, ∀ w ∈ stream.atDay n, worldProfit P payout (l.trade P) w n ≤ 250) ∧
      (∀ n, ∀ w ∈ stream.atDay n, worldProfit P payout (r.trade P) w n ≤ 250) := by
  choose rule daily using post left right
  let P := Rule.market rule
  have prices : UnitPrices P := Rule.unit rule
  have step (n) (ok : Good l r P n) : Pass l r P n := by
    let h := Rule.history rule n
    have past : ∀ d < n, h.val d = P d := Rule.past rule n
    have good : Good l r h.val n := by
      unfold Good
      rw [l.before past, r.before past]
      exact ok
    refine (pass_congr l r ?_).mp (daily n h good)
    intro d hd
    rcases hd.eq_or_lt with rfl | lt
    · rw [spliceMarket_self]
      exact (Rule.market_eq rule d).symm
    rw [spliceMarket_eq_of_lt _ _ _ lt, past d lt]
  have good (n) : Good l r P n := by
    induction n with
    | zero => simp [Good, assets, Balance.mean, start]
    | succ n ih => exact (step n ih).1
  have ready (n) : (l.assets P n).ready ∧ (r.assets P n).ready :=
    ⟨Balance.ready_of_sum ((l.funded P prices).start_ok n)
      ((r.funded P prices).start_ok n) (good n),
      Balance.ready_of_sum ((r.funded P prices).start_ok n)
        ((l.funded P prices).start_ok n) ((add_comm ..).trans_le (good n))⟩
  exact ⟨P, prices, fun n => upper (l.listed P) (ready _).1 (step n (good n)).2.1,
    fun n => upper (r.listed P) (ready _).2 (step n (good n)).2.2⟩

end Desk

end Rati.LogicalInduction.Universal.Effective.Corner
