/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixedLedger
import Rati.LogicalInduction.EffectiveMixedSoft
import Rati.LogicalInduction.EffectiveMixedHard

/-!
# One market across both kinds of date

The actual listing calendar h can reach farther than the accounting
calendar g. On any date where they differ at least one firm's choice
must be independent of its private quote. Hold the other price fixed
on that date. The two procedures share a single record of balances.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Calendar Existence Adaptive Reader Finset

variable {g h : ℕ → ℕ} {K n i : ℕ} {P Q : Prices} {l r : Team h} {T : Trader Claim ℚ}

theorem mean_agree (l r : Team h) (past : ∀ j < n, P j = Q j) :
    mean l r P n = mean l r Q n := by
  unfold mean book
  rw [Calendar.Desk.balances _ past, Calendar.Desk.balances _ past]

theorem exposure_agree (s : Bool) (m : Team h) (g : ℕ → ℕ) (K : ℕ)
    (same : ∀ j ≤ n, P j = Q j) :
    exposure g K (book s m P) n = exposure g K (book s m Q) n := by
  unfold exposure holdings book
  apply congrArg
  exact sum_congr rfl fun i hi => (Calendar.Menu.desk s m).causal fun j le =>
    same j (le.trans (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem cleared_agree (same : ∀ j ≤ n, P j = Q j) :
    ClearedDay g K l r P n ↔ ClearedDay g K l r Q n := by
  have old := mean_agree (n := n) l r fun j hj => same j hj.le
  have next := mean_agree (n := n + 1) l r fun j lt => same j (Nat.le_of_lt_succ lt)
  have t : total l r P n = total l r Q n := by
    unfold total book
    rw [Calendar.Desk.causal _ same, Calendar.Desk.causal _ same]
  unfold ClearedDay Checks
  rw [next, old, t, exposure_agree _ _ _ _ same, exposure_agree _ _ _ _ same]

theorem pre_agree (past : ∀ j < n, P j = Q j) :
    Prefix g K l r P n → Prefix g K l r Q n :=
  fun pre i hi => (cleared_agree fun _ le => past _ (le.trans_lt hi)).mp (pre i hi)

def Switch (g : ℕ → ℕ) (l r : Team h) : Prop :=
  ∀ n, g n = h n ∨ ∃ pin, Simple l r n pin

theorem post (cap : Bounded g K) (schedule : Switch g l r) (n : ℕ) (hist : History Claim) :
    ∃ q : Proposer.Quote Claim, Prefix g K l r hist.val n →
      ClearedDay g K l r (spliceMarket hist.val n q.val) n := by
  rcases schedule n with eq | ⟨pin, simple⟩
  · by_cases prev : Prefix g K l r hist.val n
    · obtain ⟨x, y⟩ := prev.inherit_positions hist.property cap
      obtain ⟨V, legal, profit, low, other⟩ := hard l r hist.property prev.budget x y
      have past : ∀ i < n, hist.val i = spliceMarket hist.val n V i :=
        fun i lt => (spliceMarket_eq_of_lt _ _ _ lt).symm
      exact ⟨⟨V, legal⟩, fun _ => .inl ⟨eq, profit.trans_eq (mean_agree _ _ past), low, other⟩⟩
    exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun yes => (prev yes).elim⟩
  obtain ⟨V, legal, test⟩ := soft l r hist.property simple (eps_pos n)
  exact ⟨⟨V, legal⟩, fun _ => .inr ⟨pin, test⟩⟩

theorem build (cap : Bounded g K) (schedule : Switch g l r) :
    ∃ P : Prices, UnitPrices P ∧ ∀ n, Prefix g K l r P n := by
  choose rule step using post cap schedule
  let P := Rule.market rule
  refine ⟨P, Rule.unit rule, fun n => ?_⟩
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | before
    · let hist := Rule.history rule i
      have past : ∀ j < i, hist.val j = P j := Rule.past rule i
      have okay := step i hist (pre_agree (P := P) (fun j lt => (past j lt).symm) ih)
      apply (cleared_agree ?_).mp okay
      intro j le
      rcases le.eq_or_lt with rfl | lt
      · rw [spliceMarket_self]
        exact (Rule.market_eq rule j).symm
      rw [spliceMarket_eq_of_lt _ _ _ lt, past j lt]
    exact ih _ before

/-- Protection on the true listing using the overlap of just the dates
that retain two independent choices. -/
theorem market (cap : Bounded g K) (schedule : Switch g l r) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout (Set.range fun j => (l j).run false P) P ∧
      IsLogicalInductorStream stream payout (Set.range fun j => (r j).run true P) P := by
  obtain ⟨P, prices, yes⟩ := build cap schedule
  have low := fun n => (yes (n+1)).closing prices cap
  have ready := fun n => (yes n).maxed prices
  refine ⟨P, prices, ?_, ?_⟩
  · apply firm_safe projection (Calendar.Menu.frozen false l P) P unit prices
    exact ⟨limit K, fun n => upper (raised prices false l) (ready _).1 cap (low n).1⟩
  apply firm_safe projection (Calendar.Menu.frozen true r P) P unit prices
  exact ⟨limit K, fun n => upper (raised prices true r) (ready _).2 cap (low n).2⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed
