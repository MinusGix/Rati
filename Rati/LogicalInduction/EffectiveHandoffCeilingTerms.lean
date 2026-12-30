/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffAccounts

/-!
# Trading the early stages with a small discount

Offering a discount equal to the stage installment almost eliminates
short positions of the auxiliary account. Its inverse installment in
the order scale then costs only a constant in the mark.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P : Prices} {q : Block h} {H : ℚ}

/-- The opening threshold is much smaller than the stage installment.
Only a quadratic estimate is needed. -/
theorem first (ok : q.money.Good) : q.first ≤ Relay.fee q.stage ^ 2 := by
  have mp := one_le_stake q.stage
  have le : q.money.fee / (4 * stake q.stage) ≤ Relay.fee q.stage := by
    refine (div_le_self ok.fee_pos.le ?_).trans ok.fee_le
    linarith only [mp]
  have many (j) : j + 2 ≤ length j - 0 - 1 := by
    have low : 1 ≤ (512 * (j + 1)) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul_right (j + 1) low
    simp only [one_mul] at this
    unfold length middle
    omega
  have rp : 2 ≤ Relay.ratio q.stage := le_trans (by norm_num) (Relay.large_ratio _)
  have den : (2 : ℚ) ^ (q.stage + 2) ≤ Relay.ratio q.stage ^ (length q.stage - 0 - 1) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (many q.stage)).trans
      (pow_le_pow_left₀ (by norm_num) rp _)
  unfold Block.first level
  calc
    _ ≤ Relay.fee q.stage / (2 : ℚ) ^ (q.stage + 2) :=
      div_le_div₀ (Relay.fee_pos _).le le (by positivity) den
    _ = _ := by rw [sq, div_eq_mul_inv, ← one_div, Relay.fee, one_div_pow]

theorem sale (ok : q.money.Good) (prices : UnitPrices P)
    (gap : (q.tape P 0).discount false = Relay.fee q.stage) :
    -Relay.fee q.stage ≤ (q.tape P 0).quantity false := by
  have cost := (q.paid prices ok 0 ((Nat.zero_le _).trans_lt (q.inside P))).costLeft
  rw [gap] at cost
  have sm : level q.stage q.money.fee 0 ≤ Relay.fee q.stage ^ 2 := first ok
  apply le_of_mul_le_mul_right _ (Relay.fee_pos q.stage)
  nlinarith only [sm, cost, sq_nonneg (Relay.fee q.stage)]

/-- Even the principal short of a whole stake has small exposure once
the lead account has sufficient capital. -/
theorem risk {a : Account} (ok : a.Good) (pos : 0 < H)
    (left : H ≤ a.gross .left) (right : a.gross .right ≤ 1)
    (small : stake a.stage ≤ H ^ 2) : a.scale .right * stake a.stage ≤ H := by
  have one : a.gross .right ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_of_le_one_left (ok.pos _).le right).trans right
  have sc : a.scale .right ≤ a.ζ := by
    simp only [Account.scale, Account.weight, reduceCtorEq, ite_false, div_one]
    exact mul_le_of_le_one_left ok.ζ_pos.le one
  have bound : a.ζ ≤ 1 / H := by
    apply div_le_div_of_nonneg_left zero_le_one pos
    linarith only [pos, ok.pos .right, left]
  refine (mul_le_mul (sc.trans bound) small (stake_pos _).le (by positivity)).trans_eq ?_
  field_simp

theorem low {a : Account} (ok : a.Good) (small : a.gross .aux ≤ 1) :
    a.scale .aux * Relay.fee a.stage ≤ 1 := by
  have one : a.gross .aux ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_of_le_one_left (ok.pos _).le small).trans small
  simp only [Account.scale, Account.weight, ite_true, div_mul_cancel₀ _
    (Relay.fee_pos a.stage).ne']
  exact (mul_le_of_le_one_left ok.ζ_pos.le one).trans (ok.ζ_le.trans (by norm_num))

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
