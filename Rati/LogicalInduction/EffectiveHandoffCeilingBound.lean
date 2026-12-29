/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCeilingBudget
import Rati.LogicalInduction.EffectiveHandoffSolvency

/-!
# A square root upper bound

A single market gives everyone except helper k an upper profit
bound of 2H whenever H is at least one and its square is at least k.
In particular this protects the two principals and the first k helpers.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State} {H : ℚ}

theorem Plan.opening_le (prices : UnitPrices P) (set : ∀ r, Plan k H (play many P r) P)
    (hp : 1 ≤ H) (size : (k : ℚ) ≤ H ^ 2) (keep : p ≠ .helper k)
    (yes : w ∈ stream.atDay (play many P r).day) :
    let q := play many P r
    balance many P q.day w p ≤ limit H q.stage p := by
  induction r with
  | zero =>
    dsimp only
    rw [before many p w le_rfl]
    exact lower hp _ _
  | succ r ih =>
    let q := play many P r
    have le := (growing many P (Nat.lt_succ_self r)).le
    have late : q.date (q.last P) < (play many P (r + 1)).day :=
      before_next many (r := r) le_rfl
    have old := stream.anti le yes
    have small : balance many P q.day w p ≤ limit H q.stage p := ih old
    have next : (play many P (r+1)).stage = after q P := by
      rw [Block.stage, next_money]
      rfl
    dsimp only
    rw [balance_step many p w le le_rfl, q.count_full late, q.settled _ P yes
      (separated many P r), next]
    split
    next who =>
      have eq := (opening many prices (r := r) old).amount who
      rw [eq]
      exact ((set r).prefix prices (good many prices r) hp size (Plan.stage prices set r)
        who keep (eq.symm.trans_le small) (le_refl (q.last P + 1)) w).1
    rw [add_zero]
    exact small.trans (limit_step hp p q P)

theorem Plan.profit (prices : UnitPrices P) (set : ∀ r, Plan k H (play many P r) P)
    (hp : 1 ≤ H) (size : (k : ℚ) ≤ H ^ 2) (keep : p ≠ .helper k)
    (live : w ∈ stream.atDay n) :
    worldProfit P payout (run many p P) w n ≤ 2 * H := by
  suffices balance many P (n+1) w p ≤ 1 + 2 * H from
    le_of_add_le_add_left ((started many P w n p).symm.trans_le this)
  by_cases early : n < (play many P 0).day
  · rw [before many p w early]
    linarith only [hp]
  obtain ⟨r, lo, hi⟩ := cover many P n (le_of_not_gt early)
  let q := play many P r
  have yes := stream.anti lo live
  have small : balance many P q.day w p ≤ limit H q.stage p :=
    Plan.opening_le prices set hp size keep (r := r) yes
  rw [balance_step many p w (lo.trans (Nat.le_succ _)) (show n + 1 ≤ _ from hi)]
  split
  next who =>
    have eq := (opening many prices (r := r) yes).amount who
    rw [eq]
    exact ((set r).prefix prices (good many prices r) hp size (Plan.stage prices set r)
      who keep (eq.symm.trans_le small) (show q.count P (n+1) ≤ q.last P + 1 from
        min_le_left ..) w).2
  exact (add_le_add small (mul_nonneg (by norm_num) (room_pos hp p))).trans (total hp _ _)

theorem omit_helper (many : Long h) (hp : 1 ≤ H) (size : (k : ℚ) ≤ H ^ 2) :
    ∃ P : Prices, UnitPrices P ∧ ∀ p : Person, p ≠ .helper k →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ 2 * H := by
  obtain ⟨P, prices, set⟩ := market many k H
  exact ⟨P, prices, fun _ keep _ _ live => Plan.profit prices set hp size keep live⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
