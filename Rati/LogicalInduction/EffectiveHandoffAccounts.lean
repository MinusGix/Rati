/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffBlock
import Rati.LogicalInduction.EffectiveHandoffProgress
import Rati.LogicalInduction.EffectiveHandoffGame

/-!
# Account bounds on the actual play

The opening reserve determines the threshold scale. Advancing starts
a different fixed-horizon reader with one unit of its own capital.
The two principal accounts retain their existing balances.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)

namespace Block

variable (q : Block h)

def first := level q.stage q.money.fee 0

theorem first_pos (good : q.money.Good) : 0 < q.first :=
  Tape.level_pos q.stage good.fee_pos 0

theorem paid (prices : UnitPrices P) (good : q.money.Good) :
    (q.tape P).Valid q.stage q.money.fee := by
  have ok := q.valid prices
  rwa [budget, ite_eq_left good.fee_pos] at ok

theorem result (prices : UnitPrices P) (good : q.money.Good) :
    Result q.money (q.net P) (q.advance P) q.first :=
  ⟨(q.paid prices good).reserve good.fee_pos, (q.paid prices good).restart good.fee_pos⟩

theorem first_low {B : ℚ} (good : q.money.Good) (cap : q.money.gross .aux ≤ B) :
    level q.stage (Relay.fee q.stage / (8 * (1+B))) 0 ≤ q.first := by
  have large := Relay.large_ratio q.stage
  have pos : 0 < Relay.ratio q.stage := by linarith
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (good.fee_low cap)
      (mul_pos (by norm_num) (stake_pos _)).le) (pow_pos pos _).le

end Block

theorem good (prices : UnitPrices P) (r : ℕ) : (play many P r).money.Good := by
  induction r with
  | zero => exact Account.start
  | succ r ih =>
    rw [next_money]
    exact ih.close ((play many P r).result prices ih) ((play many P r).first_pos ih)

/-- The two principal accounts cannot have bounded peaks if each
individual auxiliary account has bounded capital in its own stage. -/
theorem impossible (prices : UnitPrices P) {B : ℚ}
    (left : ∀ r, (play many P r).money.gross .left ≤ B)
    (right : ∀ r, (play many P r).money.gross .right ≤ B)
    (witness : ∀ r, (play many P r).advance P → stake (play many P r).stage ≤ B)
    (aux : ∀ k, ∃ C : ℚ, 0 < C ∧
      ∀ r, (play many P r).stage = k → (play many P r).money.gross .aux ≤ C) : False := by
  refine progress (fun r => (play many P r).money) (fun r => (play many P r).net P)
    (fun r => (play many P r).advance P) (fun r => (play many P r).first)
    (good many prices) (fun r => (play many P r).result prices (good many prices r))
    (next_money many P) left right witness ?_
  intro k
  obtain ⟨C, pos, cap⟩ := aux k
  refine ⟨level k (Relay.fee k / (8 * (1+C))) 0,
    Tape.level_pos k (div_pos (Relay.fee_pos k) (by positivity)) 0, fun r eq => ?_⟩
  exact (show (play many P r).stage = k from eq) ▸
    (play many P r).first_low (good many prices r) (cap r eq)

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
