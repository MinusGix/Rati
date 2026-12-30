/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOmissionCash

/-!
# A common ceiling for the remaining accounts

Bounded stages, no positive payments on completed blocks and a fixed
bound on nominal marks suffice. The scale of every surviving active
account stays bounded, regardless of the omitted account's balance.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State}

private theorem scale {a : Account} (ok : a.Good) (cap : a.stage ≤ k)
    {s : Role} (small : a.gross s ≤ 1) : a.scale s ≤ 1 / Relay.fee k := by
  have weight : Relay.fee k ≤ a.weight s := by
    unfold Account.weight
    split
    · exact pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2)
        (by norm_num) (Nat.add_le_add_right cap _)
    exact (Relay.fee_le _).trans (by norm_num)
  have sq : a.gross s ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_of_le_one_left (ok.pos s).le small).trans small
  exact div_le_div₀ zero_le_one
    ((mul_le_of_le_one_left ok.ζ_pos.le sq).trans (ok.ζ_le.trans (by norm_num)))
    (Relay.fee_pos k) weight

theorem control (prices : UnitPrices P) (cap : ∀ r, (play many P r).stage ≤ k)
    (pay : ∀ r, let q := play many P r
                p.works q.stage → q.net P p.role ≤ 0)
    (risk : ∀ r, let q := play many P r
                 p.works q.stage → ∀ (n : ℕ) (w : State),
                   q.mark P p.role w (q.count P n) ≤ q.money.scale p.role * (2 * stake k))
    (n : ℕ) (live : w ∈ stream.atDay n) :
    worldProfit P payout (run many p P) w n ≤ 1 / Relay.fee k * (2 * stake k) := by
  have start (r : ℕ) (yes : w ∈ stream.atDay (play many P r).day) :
      balance many P (play many P r).day w p ≤ 1 := by
    induction r with
    | zero => exact (before many p w le_rfl).le
    | succ r ih =>
      let q := play many P r
      have le := (growing many P (Nat.lt_succ_self r)).le
      have late : q.date (q.last P) < (play many P (r + 1)).day :=
        before_next many (r := r) le_rfl
      rw [balance_step many p w le le_rfl, q.count_full late,
        q.settled _ P yes (separated many P r)]
      refine (add_le_of_nonpos_right ?_).trans (ih (stream.anti le yes))
      split
      next who =>
        exact mul_nonpos_of_nonneg_of_nonpos ((good many prices r).scale_pos _).le (pay r who)
      exact le_rfl
  have nn : 0 ≤ 1 / Relay.fee k * (2 * stake k) :=
    mul_nonneg (one_div_pos.mpr (Relay.fee_pos _)).le (mul_pos (by norm_num) (stake_pos _)).le
  suffices balance many P (n+1) w p ≤ 1 + 1 / Relay.fee k * (2 * stake k) from
    le_of_add_le_add_left ((started many P w n p).symm.trans_le this)
  by_cases early : n < (play many P 0).day
  · rw [before many p w early]
    exact le_add_of_nonneg_right nn
  obtain ⟨r, lo, hi⟩ := cover many P n (le_of_not_gt early)
  have yes := stream.anti lo live
  have small := start r yes
  rw [balance_step many p w (lo.trans (Nat.le_succ _)) (show n + 1 ≤ _ from hi)]
  apply add_le_add small
  split
  next who =>
    rw [(opening many prices (r := r) yes).amount who] at small
    exact (risk r who _ _).trans (mul_le_mul_of_nonneg_right
      (scale (good many prices r) (cap r) small) (mul_pos (by norm_num) (stake_pos _)).le)
  exact nn

theorem omit_helper_bound (many : Long h) (k : ℕ) :
    ∃ (P : Prices) (B : ℚ), UnitPrices P ∧ ∀ p : Person, p ≠ .helper k →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ B := by
  obtain ⟨P, prices, set⟩ := build many k
  refine ⟨P, 1 / Relay.fee k * (2 * stake k), prices, fun p other n _ live =>
    control prices (set.cap prices) ?_ ?_ n live⟩
  · exact fun r who => Held.net (set r) prices (good many prices r) who other
  exact fun r who => Held.mark (set r) prices (good many prices r) (set.cap prices r) who other

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission
