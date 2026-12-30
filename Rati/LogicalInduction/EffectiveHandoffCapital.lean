/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCapitalScore

/-!
# Preserving a reserve across changes of stage

Each stage has its own auxiliary account. On an advance the new
account starts with one unit while the two core accounts carry their
wealth forward. The unused geometric installments cover all such resets.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Account

variable {a : Account} {g : Amounts} {up : Prop} {t : ℚ}

theorem close_core (a : Account) (g : Amounts) (up : Prop) (j : Role) (core : j ≠ .aux) :
    (a.close g up).gross j = a.paid g j := by simp [close, core]

theorem stages (a : Account) (g : Amounts) (up : Prop) :
    a.stage ≤ (a.close g up).stage ∧ (a.close g up).stage ≤ a.stage + 1 := by
  unfold close
  dsimp only
  split <;> omega

namespace Good

variable (good : a.Good)

include good

theorem score_pos : 0 < a.score :=
  add_pos (add_pos (one_div_pos.mpr (good.pos .left)) (one_div_pos.mpr (good.pos .right)))
    (div_pos (Relay.fee_pos _) (good.pos .aux))

theorem fee_low {B : ℚ} (cap : a.gross .aux ≤ B) :
    Relay.fee a.stage / (8 * (1 + B)) ≤ a.fee :=
  div_le_div_of_nonneg_left (Relay.fee_pos _).le (by linarith only [good.pos .aux])
    (by linarith only [cap])

/-- A restart improves the score. An advance can spend the current
installment, preserving the bound with the next installment reserved. -/
theorem close (ok : Result a g up t) (tp : 0 < t) : (a.close g up).Good := by
  constructor
  · intro j
    simp only [Account.close]
    split
    · exact one_pos
    exact good.paid_pos j (ok.reserve j)
  by_cases step : up
  · have next : Relay.fee (a.close g up).stage = Relay.fee a.stage / 2 := by
      simp only [Account.close, ite_eq_left step, Relay.fee]
      rw [show a.stage + 1 + 2 = a.stage + 2 + 1 by omega, pow_succ]
      ring
    rw [next]
    linarith only [good.advance ok step, good.bound]
  have same : (a.close g up).stage = a.stage := by simp [Account.close, step]
  rw [same]
  linarith only [good.restart ok tp step, good.bound, mul_pos good.ζ_pos tp]

end Good
end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Account
