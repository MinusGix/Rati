/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCapitalFunding

/-!
# The change in reciprocal capital

For a nominal gain `g` and fractional stake `r`, divide the gain by
`1 + r g`. Multiplication by the common scale gives exactly the decrease
in weighted reciprocal capital. The fee bounds the distortion on losses.
On a restart one gain pays for both losses with room to spare.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Account

variable {a : Account} {g : Amounts} {up : Prop} {t : ℚ}

private def reward (a : Account) (g : Amounts) (j : Role) : ℚ :=
  g j / (1 + a.rate j * g j)

namespace Good

variable (good : a.Good)

include good

private theorem identity (ok : Result a g up t) (j : Role) :
    a.weight j / a.paid g j = a.weight j / a.gross j - a.ζ * reward a g j := by
  have hp := good.pos j
  have D : 0 < 1 + a.rate j * g j :=
    lt_of_lt_of_le (by norm_num) (good.room j (ok.reserve j))
  have eq : a.rate j * a.weight j = a.gross j * a.ζ :=
    div_mul_cancel₀ _ (a.weight_pos j).ne'
  rw [paid_eq, reward]
  field_simp
  linarith only [congrArg (fun x : ℚ => x * g j) eq]

private theorem loss (ok : Result a g up t) {x : ℚ} (pos : 0 < x)
    (j : Role) (lo : -x ≤ g j) : -(9 / 8) * x ≤ reward a g j := by
  have room := good.room j (ok.reserve j)
  rw [reward, le_div_iff₀ (lt_of_lt_of_le (by norm_num) room)]
  linarith only [pos, lo, mul_le_mul_of_nonneg_left room pos.le]

private theorem gain (ok : Result a g up t) {x : ℚ} (pos : 0 < x) (le : x ≤ a.fee)
    (j : Role) (hi : 3 * x ≤ g j) : 5 / 2 * x ≤ reward a g j := by
  have room := good.room j (ok.reserve j)
  have small := (mul_le_mul_of_nonneg_left le (good.rate_pos j).le).trans (good.rate_fee j)
  have nn : 0 ≤ g j := by linarith only [hi, pos]
  rw [reward, le_div_iff₀ (lt_of_lt_of_le (by norm_num) room)]
  linarith only [hi, pos, mul_le_mul_of_nonneg_right small nn]

/-- Even replacing the auxiliary account costs at most twice the
installment at the current stage. -/
theorem advance (ok : Result a g up t) (step : up) :
    (a.close g up).score ≤ a.score + 2 * Relay.fee a.stage := by
  have charge (j : Role) :
      a.weight j / a.paid g j ≤ a.weight j / a.gross j + Relay.fee a.stage / 2 := by
    rw [good.identity ok j]
    have risk := good.loss ok good.fee_pos j (ok.reserve j)
    have cost := mul_le_mul_of_nonneg_left risk good.ζ_pos.le
    linarith only [cost, mul_le_mul_of_nonneg_right good.ζ_le good.fee_pos.le,
      good.fee_le, good.fee_pos]
  have left := charge .left
  have right := charge .right
  have next : Relay.fee (a.stage + 1) = Relay.fee a.stage / 2 := by
    rw [Relay.fee, Relay.fee, show a.stage + 1 + 2 = a.stage + 2 + 1 by omega, pow_succ]
    ring
  have pos := Relay.fee_pos a.stage
  have credit := div_pos pos (good.pos .aux)
  simp [weight] at left right
  simp [score, Account.close, step, next]
  linarith only [left, right, credit, pos]

/-- Keeping the same three accounts decreases the score by a common
positive amount whenever the opening stakes and first threshold are fixed. -/
theorem restart (ok : Result a g up t) (tp : 0 < t) (stay : ¬up) :
    (a.close g up).score + a.ζ * t / 16 ≤ a.score := by
  obtain ⟨x, first, le, j, hi, lo⟩ := ok.restart stay
  have xp : 0 < x := lt_of_lt_of_le (by positivity) first
  have refund := good.gain ok xp le j hi
  have cost (i) := good.loss ok xp i (lo i)
  have total : t / 16 ≤ reward a g .left + reward a g .right + reward a g .aux := by
    cases j <;> linarith only [first, refund, cost .left, cost .right, cost .aux]
  have l := good.identity ok .left
  have r := good.identity ok .right
  have s := good.identity ok .aux
  simp [weight] at l r s
  simp [score, Account.close, stay]
  linarith only [l, r, s, mul_le_mul_of_nonneg_left total good.ζ_pos.le]

end Good
end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Account
