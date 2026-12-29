/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCapitalDefs

/-!
# Funding an order from its own account

The common multiplier leaves each core account room for a full purchase.
A stake in the auxiliary account can be larger, but its purchases only
cover earlier sales. The fee keeps the fractional loss of every account
below one thirty-second.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Account

def rate (a : Account) (j : Role) : ℚ := a.gross j * a.ζ / a.weight j

theorem scale_eq (a : Account) (j : Role) : a.scale j = a.gross j * a.rate j := by
  rw [scale, rate, pow_two, mul_assoc, mul_div_assoc]

theorem paid_eq (a : Account) (g : Amounts) (j : Role) :
    a.paid g j = a.gross j * (1 + a.rate j * g j) := by
  rw [paid, scale_eq, mul_add, mul_one, mul_assoc]

theorem weight_pos (a : Account) (j : Role) : 0 < a.weight j := by
  unfold weight
  split
  · exact Relay.fee_pos _
  exact one_pos

namespace Good

variable {a : Account} (good : a.Good)

include good

theorem ζ_pos : 0 < a.ζ := by
  have lp := good.pos .left
  have rp := good.pos .right
  unfold ζ
  positivity

theorem ζ_le : a.ζ ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [good.pos .left, good.pos .right]

theorem ζ_low {B : ℚ} (left : a.gross .left ≤ B) (right : a.gross .right ≤ B) :
    1 / (4 * (1 + 2 * B)) ≤ a.ζ := by
  apply one_div_le_one_div_of_le
  · linarith only [good.pos .left, good.pos .right]
  linarith only [left, right]

theorem fee_pos : 0 < a.fee :=
  div_pos (Relay.fee_pos _) (mul_pos (by norm_num) (add_pos one_pos (good.pos .aux)))

theorem fee_le : a.fee ≤ Relay.fee a.stage :=
  div_le_self (Relay.fee_pos _).le (by linarith only [good.pos .aux])

theorem rate_pos (j : Role) : 0 < a.rate j :=
  div_pos (mul_pos (good.pos j) good.ζ_pos) (a.weight_pos j)

theorem scale_pos (j : Role) : 0 < a.scale j := by
  rw [scale_eq]
  exact mul_pos (good.pos j) (good.rate_pos j)

private theorem rate_core (j : Role) (core : j ≠ .aux) : a.rate j ≤ 1 / 4 := by
  have add := good.pos .left
  have other := good.pos .right
  rw [rate, weight, ite_eq_right core, div_one, ζ, mul_one_div,
    div_le_iff₀ (by positivity)]
  cases j <;> first | contradiction | linarith only [add, other]

theorem core (j : Role) (core : j ≠ .aux) : a.scale j ≤ a.gross j / 4 := by
  rw [scale_eq, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (good.rate_core j core) (good.pos j).le

theorem rate_fee (j : Role) : a.rate j * a.fee ≤ 1 / 32 := by
  by_cases core : j ≠ .aux
  · have cap : a.fee ≤ 1 / 8 := by
      rw [fee, div_le_iff₀ (by linarith only [good.pos .aux])]
      linarith only [good.pos .aux, Relay.fee_le a.stage]
    exact (mul_le_mul (good.rate_core j core) cap good.fee_pos.le
      (by norm_num)).trans_eq (by norm_num)
  obtain rfl := not_ne_iff.mp core
  have pos := good.pos .aux
  have eps := Relay.fee_pos a.stage
  rw [rate, weight, ite_eq_left rfl, fee, div_mul_div_comm]
  rw [div_le_iff₀ (by positivity)]
  have le : a.gross .aux * a.ζ ≤ a.gross .aux / 4 := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left good.ζ_le pos.le
  linarith only [eps, mul_le_mul_of_nonneg_right le eps.le]

theorem room (j : Role) {v : ℚ} (lo : -a.fee ≤ v) : 31 / 32 ≤ 1 + a.rate j * v := by
  linarith only [good.rate_fee j, mul_le_mul_of_nonneg_left lo (good.rate_pos j).le]

theorem funded (j : Role) {v : ℚ} (lo : -a.fee ≤ v) :
    3 * a.gross j / 4 ≤ a.gross j + a.scale j * v := by
  rw [scale_eq, mul_assoc, ← mul_one_add]
  exact (show 3 * a.gross j / 4 = a.gross j * (3 / 4) by ring).trans_le
    (mul_le_mul_of_nonneg_left ((by norm_num : (3 : ℚ) / 4 ≤ 31 / 32).trans (good.room j lo))
      (good.pos j).le)

theorem paid_pos {g : Amounts} (j : Role) (lo : -a.fee ≤ g j) : 0 < a.paid g j :=
  lt_of_lt_of_le (by linarith only [good.pos j]) (good.funded j lo)

private theorem gross_low (j : Role) (core : j ≠ .aux) : 1 / 4 ≤ a.gross j := by
  have cap := good.bound
  unfold score at cap
  have lp := one_div_pos.mpr (good.pos .left)
  have rp := one_div_pos.mpr (good.pos .right)
  have fp := Relay.fee_pos a.stage
  have ap := div_pos fp (good.pos .aux)
  have le : 1 / a.gross j ≤ 4 := by
    cases j <;> first | contradiction | linarith only [lp, rp, fp, ap, cap]
  rw [div_le_iff₀ (good.pos j)] at le
  linarith only [le]

theorem scale_low {B : ℚ} (left : a.gross .left ≤ B) (right : a.gross .right ≤ B)
    (j : Role) (core : j ≠ .aux) : 1 / (64 * (1 + 2 * B)) ≤ a.scale j := by
  rw [scale, weight, ite_eq_right core, div_one]
  have pos := (good.pos .left).trans_le left
  have bound := mul_le_mul (pow_le_pow_left₀ (by norm_num) (good.gross_low j core) 2)
    (good.ζ_low left right) (by positivity) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) bound
  field_simp
  ring

end Good
end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Account
