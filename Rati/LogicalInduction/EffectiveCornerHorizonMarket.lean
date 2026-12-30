/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerHorizonBooks
import Rati.LogicalInduction.Adaptive

/-!
# A market for two firms with a common finite lookahead

Each firm may depend discontinuously on one observed price. Across
the other coordinate we need uniform control of just the weighted
position at the close. Existing orders enter that position through
the carry, which is already known when quoting starts.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Horizon

open Existence Finset Adaptive Reader

variable {H n : ℕ} {P Q : Prices}

structure Desk (H : ℕ) where
  trade : Prices → Trader Claim ℚ
  causal : ∀ {P Q : Prices} {n : ℕ}, (∀ d ≤ n, P d = Q d) → trade P n = trade Q n
  listed : ∀ P, Listed H (trade P)
  funded : ∀ P, UnitPrices P → Funded P (trade P)

namespace Desk

variable (l r : Desk H)

theorem positions (past : ∀ i < n, P i = Q i) :
    ∑ i ∈ range n, l.trade P i = ∑ i ∈ range n, l.trade Q i :=
  sum_congr rfl fun _ hi => l.causal fun _ le => past _ (le.trans_lt (mem_range.mp hi))

theorem balances (past : ∀ i < n, P i = Q i) :
    start P (l.trade P) n = start Q (l.trade Q) n := by
  have same (w) : ∑ i ∈ range n, dayProfit P payout (l.trade P) w i =
      ∑ i ∈ range n, dayProfit Q payout (l.trade Q) w i := by
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [dayProfit, dayProfit, profit_value, profit_value,
      l.causal (fun _ h => past _ (h.trans_lt lt)), past i lt]
  exact congrArg₂ Balance.mk (same none) (same all)

/-- The invariant through all trades strictly before day `n`. -/
def Good (P : Prices) (n : ℕ) : Prop :=
  (start P (l.trade P) n).mean + (start P (r.trade P) n).mean ≤ 0 ∧
    ∀ i, n = i + 1 → -512 ≤ exposure H (l.trade P) i ∧ -512 ≤ exposure H (r.trade P) i

theorem good_congr (past : ∀ i < n, P i = Q i) : Good l r P n ↔ Good l r Q n := by
  have same (t : Desk H) (i : ℕ) (eq : n = i + 1) :
      exposure H (t.trade P) i = exposure H (t.trade Q) i := by
    subst n
    simp only [exposure, holdings, t.positions past]
  unfold Good
  rw [l.balances past, r.balances past]
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun eq => by rw [same l i eq, same r i eq]

noncomputable def request (P : Prices) (n : ℕ) (a b : ℚ) :=
  exposure H (l.trade (spliceMarket P n (row H n a b))) n

def close (P : Prices) (n : ℕ) (a b : ℚ) :=
  let Q := spliceMarket P n (row H n a b)
  start Q (l.trade Q) (n + 1)

theorem request_eq (P : Prices) (n : ℕ) (a b : ℚ) :
    l.request P n a b = carry H (l.trade P) n +
      value (weight H n) (l.trade (spliceMarket P n (row H n a b)) n) := by
  rw [request, exposure_eq, carry, carry,
    l.positions (fun i lt => spliceMarket_eq_of_lt P n (row H n a b) lt)]

def Left : Prop := ∀ P, UnitPrices P → ∀ n, Vertical (l.request P n)

def Right : Prop := ∀ P, UnitPrices P → ∀ n, Vertical (fun b a => l.request P n a b)

theorem next_entry (prices : UnitPrices P) (ready : (start P (l.trade P) n).ready)
    (limit : ∀ i, n = i + 1 → -512 ≤ exposure H (l.trade P) i)
    (a : ℚ) (ha : Box a) (b : ℚ) (hb : Box b) :
    Entry H (start P (l.trade P) n) (l.close P n a b) a b (l.request P n a b) := by
  let Q := spliceMarket P n (row H n a b)
  have past : ∀ d < n, Q d = P d := fun _ lt => spliceMarket_eq_of_lt P n _ lt
  have hq : UnitPrices Q := spliceMarket_01 prices (row_unit H n ha hb)
  have low : -66 ≤ carry H (l.trade P) n := by
    cases n with
    | zero => norm_num [carry]
    | succ i => exact overnight (l.listed P) (l.funded P prices) ready (limit i rfl)
  rw [← l.balances past]
  apply entry (l.funded Q hq) (spliceMarket_self P n _) ha hb
  rwa [carry, l.positions past]

variable {l r}

theorem post (left : l.Left) (right : r.Right) (n : ℕ) (h : History Claim) :
    ∃ q : Proposer.Quote Claim,
      Good l r h.val n → Good l r (spliceMarket h.val n q.val) (n + 1) := by
  by_cases good : Good l r h.val n
  · have hl := (l.funded _ h.property).start_ok n
    have hr := (r.funded _ h.property).start_ok n
    have rl := Balance.ready_of_sum hl hr good.1
    have rr := Balance.ready_of_sum hr hl ((add_comm ..).trans_le good.1)
    obtain ⟨a, ha, b, hb, ok, x, y⟩ := clear hl hr good.1
      (l.next_entry h.property rl (fun i eq => (good.2 i eq).1))
      (r.next_entry h.property rr (fun i eq => (good.2 i eq).2))
      (left _ h.property n) (right _ h.property n)
    refine ⟨⟨row H n a b, row_unit H n ha hb⟩, fun _ => ⟨ok, fun i eq => ?_⟩⟩
    cases Nat.succ.inj eq
    exact ⟨x, y⟩
  exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun yes => (good yes).elim⟩

/-- The bound on all live marks grows with the common trading horizon. -/
theorem market (left : l.Left) (right : r.Right) :
    ∃ P : Prices, UnitPrices P ∧
      (∀ n, ∀ w ∈ stream.atDay n, worldProfit P payout (l.trade P) w n ≤ 9 + 524 / scale H) ∧
      (∀ n, ∀ w ∈ stream.atDay n, worldProfit P payout (r.trade P) w n ≤ 9 + 524 / scale H) := by
  choose rule daily using post left right
  let P := Rule.market rule
  have prices : UnitPrices P := Rule.unit rule
  have good (n) : Good l r P n := by
    induction n with
    | zero => simp [Good, Balance.mean, start]
    | succ n ih =>
      let h := Rule.history rule n
      have past : ∀ d < n, h.val d = P d := Rule.past rule n
      refine (good_congr l r ?_).mp (daily n h ((good_congr l r past).mpr ih))
      intro d hd
      rcases (Nat.le_of_lt_succ hd).eq_or_lt with rfl | lt
      · rw [spliceMarket_self]
        exact (Rule.market_eq rule d).symm
      rw [spliceMarket_eq_of_lt _ _ _ lt, past d lt]
  have fl := l.funded P prices
  have fr := r.funded P prices
  refine ⟨P, prices, fun n => upper fl ?_ ((good _).2 n rfl).1,
    fun n => upper fr ?_ ((good _).2 n rfl).2⟩
  · exact Balance.ready_of_sum (fl.start_ok _) (fr.start_ok _) (good _).1
  exact Balance.ready_of_sum (fr.start_ok _) (fl.start_ok _) ((add_comm ..).trans_le (good _).1)

end Desk

end Rati.LogicalInduction.Universal.Effective.Corner.Horizon
