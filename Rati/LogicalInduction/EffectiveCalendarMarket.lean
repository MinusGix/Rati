/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCalendarBook
import Rati.LogicalInduction.Adaptive

/-!
# Clearing a calendar with bounded overlap

The invariant records both firms' reference balances and weighted
positions after every date. The pricing rule only consults the earlier
part of that record to control the inherited positions.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Calendar

open Existence Finset Adaptive Reader

variable {h : ℕ → ℕ} {K n : ℕ} {P Q : Prices}

structure Desk (h : ℕ → ℕ) where
  trade : Prices → Trader Claim ℚ
  causal : ∀ {P Q : Prices} {n : ℕ}, (∀ d ≤ n, P d = Q d) → trade P n = trade Q n
  listed : ∀ P, Listed h (trade P)
  funded : ∀ P, UnitPrices P → Funded P (trade P)

namespace Desk

variable (l r : Desk h)

theorem inherited (past : ∀ d < n, P d = Q d) (K : ℕ) :
    carry h K (l.trade P) n = carry h K (l.trade Q) n := by
  apply congrArg (value (weight h K n))
  exact sum_congr rfl fun _ hi => l.causal fun _ le => past _ (le.trans_lt (mem_range.mp hi))

theorem balances (past : ∀ d < n, P d = Q d) :
    start P (l.trade P) n = start Q (l.trade Q) n := by
  have same (w) : ∑ i ∈ range n, dayProfit P payout (l.trade P) w i =
      ∑ i ∈ range n, dayProfit Q payout (l.trade Q) w i := by
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [dayProfit, dayProfit, profit_value, profit_value,
      l.causal (fun _ h => past _ (h.trans_lt lt)), past i lt]
  exact congrArg₂ Balance.mk (same none) (same all)

def Good (K : ℕ) (P : Prices) (n : ℕ) : Prop :=
  (start P (l.trade P) (n + 1)).mean + (start P (r.trade P) (n + 1)).mean ≤ 0 ∧
    -512 ≤ exposure h K (l.trade P) n ∧ -512 ≤ exposure h K (r.trade P) n

theorem good_congr (past : ∀ i ≤ n, P i = Q i) :
    Good l r K P n ↔ Good l r K Q n := by
  have through := fun i lt => past i (Nat.le_of_lt_succ lt)
  have same (t : Desk h) : exposure h K (t.trade P) n = exposure h K (t.trade Q) n := by
    rw [exposure_eq, exposure_eq, t.causal past, t.inherited (fun i lt => past i lt.le)]
  unfold Good
  rw [l.balances through, r.balances through, same l, same r]

theorem books (prices : UnitPrices P) (good : Good l r K P n) :
    Cleared h K P (l.trade P) n ∧ Cleared h K P (r.trade P) n := by
  have fl := (l.funded P prices).start_ok (n + 1)
  have fr := (r.funded P prices).start_ok (n + 1)
  exact ⟨⟨Balance.ready_of_sum fl fr good.1, good.2.1⟩,
    ⟨Balance.ready_of_sum fr fl ((add_comm ..).trans_le good.1), good.2.2⟩⟩

noncomputable def request (K : ℕ) (P : Prices) (n : ℕ) (a b : ℚ) :=
  exposure h K (l.trade (spliceMarket P n (row h K n a b))) n

def close (K : ℕ) (P : Prices) (n : ℕ) (a b : ℚ) :=
  let Q := spliceMarket P n (row h K n a b)
  start Q (l.trade Q) (n + 1)

def Left (K : ℕ) : Prop := ∀ P, UnitPrices P → ∀ n, Vertical (l.request K P n)

def Right (K : ℕ) : Prop := ∀ P, UnitPrices P → ∀ n, Vertical (fun b a => l.request K P n a b)

theorem next_entry (bound : Bounded h K) (prices : UnitPrices P)
    (earlier : ∀ i < n, Cleared h K P (l.trade P) i)
    (a : ℚ) (ha : Box a) (b : ℚ) (hb : Box b) :
    Horizon.Entry (level h K n n) (start P (l.trade P) n)
      (l.close K P n a b) a b (l.request K P n a b) := by
  let Q := spliceMarket P n (row h K n a b)
  have past : ∀ d < n, Q d = P d := fun _ lt => spliceMarket_eq_of_lt P n _ lt
  have hq : UnitPrices Q := spliceMarket_01 prices (row_unit h K n ha hb)
  rw [← l.balances past]
  apply entry (l.funded Q hq) (spliceMarket_self P n _) ha hb
  rw [l.inherited past]
  exact opening bound (l.listed P) (l.funded P prices) earlier

variable {l r} (bound : Bounded h K) (left : l.Left K) (right : r.Right K)
include bound left right

theorem post (n : ℕ) (hist : History Claim) :
    ∃ q : Proposer.Quote Claim, (∀ i < n, Good l r K hist.val i) →
      Good l r K (spliceMarket hist.val n q.val) n := by
  by_cases good : ∀ i < n, Good l r K hist.val i
  · have hl := (l.funded _ hist.property).start_ok n
    have hr := (r.funded _ hist.property).start_ok n
    have budget :
        (start hist.val (l.trade hist.val) n).mean +
        (start hist.val (r.trade hist.val) n).mean ≤ 0 := by
      cases n with
      | zero => simp [Balance.mean, start]
      | succ i => exact (good i (Nat.lt_succ_self _)).1
    have old := fun i lt => books l r hist.property (good i lt)
    obtain ⟨a, ha, b, hb, ok⟩ := Horizon.clear hl hr budget
      (l.next_entry bound hist.property (fun i lt => (old i lt).1))
      (r.next_entry bound hist.property (fun i lt => (old i lt).2))
      (left _ hist.property n) (right _ hist.property n)
    exact ⟨⟨row h K n a b, row_unit h K n ha hb⟩, fun _ => ok⟩
  exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun yes => (good yes).elim⟩

theorem market :
    ∃ P : Prices, UnitPrices P ∧
      (∀ n, ∀ w ∈ stream.atDay n, worldProfit P payout (l.trade P) w n ≤ ceiling K) ∧
      (∀ n, ∀ w ∈ stream.atDay n, worldProfit P payout (r.trade P) w n ≤ ceiling K) := by
  choose rule daily using post bound left right
  let P := Rule.market rule
  have prices : UnitPrices P := Rule.unit rule
  have good (n) : Good l r K P n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let hist := Rule.history rule n
      have past : ∀ d < n, hist.val d = P d := Rule.past rule n
      have before (i : ℕ) (lt : i < n) : Good l r K hist.val i :=
        (good_congr l r (fun _ le => past _ (le.trans_lt lt))).mpr (ih i lt)
      refine (good_congr l r ?_).mp (daily n hist before)
      intro d le
      rcases le.eq_or_lt with rfl | lt
      · rw [spliceMarket_self]
        exact (Rule.market_eq rule d).symm
      rw [spliceMarket_eq_of_lt _ _ _ lt, past d lt]
  exact ⟨P, prices, fun n => (books l r prices (good n)).1.upper bound (l.funded P prices),
    fun n => (books l r prices (good n)).2.upper bound (r.funded P prices)⟩

end Desk

end Rati.LogicalInduction.Universal.Effective.Corner.Calendar
