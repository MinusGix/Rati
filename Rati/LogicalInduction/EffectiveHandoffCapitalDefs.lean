/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoff

/-!
# Capital for three accounts

The two core accounts survive a stage change. A third account trades
at a single stage, with a fresh replacement at the next stage. Weight
its reciprocal capital by a geometric installment so that all replacements
together can cost only a bounded amount.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

structure Account where
  stage : ℕ
  gross : Amounts

namespace Account

def initial : Account := ⟨0, fun _ => 1⟩

variable (a : Account)

def weight (j : Role) : ℚ := if j = .aux then Relay.fee a.stage else 1

def ζ : ℚ := 1 / (4 * (1 + a.gross .left + a.gross .right))

/-- A nominal trade changes wealth in proportion to the square of its
opening value. This makes the first-order change in score common to
all three accounts. -/
def scale (j : Role) : ℚ := (a.gross j) ^ 2 * a.ζ / a.weight j

def score : ℚ :=
  1 / a.gross .left + 1 / a.gross .right + Relay.fee a.stage / a.gross .aux

def fee : ℚ := Relay.fee a.stage / (8 * (1 + a.gross .aux))

def paid (g : Amounts) (j : Role) : ℚ := a.gross j + a.scale j * g j

open Classical in
noncomputable def close (g : Amounts) (up : Prop) : Account where
  stage := if up then a.stage + 1 else a.stage
  gross j := if up ∧ j = .aux then 1 else a.paid g j

structure Good : Prop where
  pos : ∀ j, 0 < a.gross j
  bound : a.score ≤ 4 - 4 * Relay.fee a.stage

theorem start : initial.Good := by
  constructor
  · exact fun _ => one_pos
  norm_num [score, initial, Relay.fee]

end Account

/-- On a restart one gain is at least three times a common upper bound
on each loss. All gains here are in units of the corresponding scale. -/
structure Result (a : Account) (g : Amounts) (up : Prop) (t : ℚ) : Prop where
  reserve : ∀ j, -a.fee ≤ g j
  restart : ¬up → ∃ x : ℚ, t / 4 ≤ x ∧ x ≤ a.fee ∧ ∃ j, 3 * x ≤ g j ∧ ∀ i, -x ≤ g i

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
