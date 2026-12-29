/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonalDay

/-!
# A common market for the personal accounts

Run the pricing step on each actual history. A reset does not change
previous trades in any of the simulations. It only changes the start
date of the simulation used in the next pricing step.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos scale_le)

variable {i n : ℕ} {a b d : ℚ}
variable {P Q : Prices} {T : Trader Claim ℚ}

variable (l r : Family)

def Ready (P : Prices) (n : ℕ) : Prop :=
  debit (column false l P n) n ≤ 4096 ∧ debit (column true r P n) n ≤ 4096

def Published (P : Prices) (n : ℕ) : Prop :=
  ∃ a b, P n = row n a b ∧ Cleared (column false l P n) (column true r P n) n a b

theorem ready_zero (P : Prices) : Ready l r P 0 := by
  have zero (s : Bool) (m : Family) : debit (column s m P 0) 0 = 0 := by
    simp [debit, column, (fresh s (m 0) P le_rfl).2]
  unfold Ready
  rw [zero, zero]
  norm_num

theorem published_next (prices : UnitPrices P) (posted : Published l r P n) :
    Ready l r P (n + 1) := by
  obtain ⟨a, b, eq, ok⟩ := posted
  have left := follows false l prices n
  have right := follows true r prices n
  rw [gap_eq ok.boxL ok.boxR eq] at left right
  exact ⟨left.carry ok.validL ok.boxL ok.boxR ok.floorL,
    right.carry ok.validR ok.boxL ok.boxR ok.floorR⟩

theorem post (n : ℕ) (hist : History Claim) :
    ∃ q : Proposer.Quote Claim, Ready l r hist.val n →
      Published l r (spliceMarket hist.val n q.val) n := by
  by_cases old : Ready l r hist.val n
  · obtain ⟨a, b, ok⟩ := quote l r hist.property old.1 old.2
    exact ⟨⟨row n a b, row_unit n ok.boxL ok.boxR⟩, fun _ =>
      ⟨a, b, spliceMarket_self .., ok⟩⟩
  exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun yes => (old yes).elim⟩

theorem publish : ∃ P : Prices, UnitPrices P ∧ ∀ n, Published l r P n := by
  choose rule step using post l r
  let P := Rule.market rule
  have prices : UnitPrices P := Rule.unit rule
  refine ⟨P, prices, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ready : Ready l r P n := by
      cases n with
      | zero => exact ready_zero l r P
      | succ j => exact published_next l r prices (ih j (Nat.lt_succ_self _))
    let hist := Rule.history rule n
    have past : ∀ i < n, hist.val i = P i := Rule.past rule n
    have old : Ready l r hist.val n := by
      rw [Ready, debit_agree _ _ past, debit_agree _ _ past]
      exact ready
    have same : ∀ j ≤ n, spliceMarket hist.val n (rule n hist).val j = P j := by
      intro j le
      rcases le.eq_or_lt with rfl | lt
      · rw [spliceMarket_self]
        exact (Rule.market_eq rule j).symm
      rw [spliceMarket_eq_of_lt _ _ _ lt, past j lt]
    have ok := step n hist old
    rw [Published, same _ le_rfl, column_agree _ _ same, column_agree _ _ same] at ok
    exact ok

theorem build :
    ∃ (P : Prices) (u v : ℕ → ℚ), UnitPrices P ∧ (∀ n, gap P n = u n + v n) ∧
      Run (column false l P) (column true r P) u v := by
  obtain ⟨P, prices, posted⟩ := publish l r
  unfold Published at posted
  choose u v eq ok using posted
  have same (n) := gap_eq (ok n).boxL (ok n).boxR (eq n)
  refine ⟨P, u, v, prices, same, ok, fun n => ?_, fun n => ?_⟩
  · rw [← same n]
    exact follows false l prices n
  rw [← same n]
  exact follows true r prices n

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
