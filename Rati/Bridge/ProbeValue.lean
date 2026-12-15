/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.Deadline

/-!
# The price of a fresh probe

Compare the best expected payoff available from the deadline record
with and without buying a trial, holding the other resources fixed.
-/

namespace Rati.Bridge.ProgramChoice.Deadline

open Rati.LogicalInduction.Decision

variable {X : Type} [DecidableEq X]

def expected (q : ℚ) (record : Opponent → X) (read : X → ActionPD) : ℚ :=
  q * pay .fair (install (read (record .fair))) +
    (1 - q) * pay .kind (install (read (record .kind)))

def value (q : ℚ) (record : Opponent → X) : ℚ :=
  if record .fair = record .kind then max (net q 0 .cooperate) (net q 0 .defect)
  else net q 0 .prudent

/-- Cooperating on an ambiguous record is optimal only for some priors.
Use the better fixed commitment in that case. -/
def best (q : ℚ) (record : Opponent → X) (x : X) : ActionPD :=
  if record .fair = record .kind then
    if net q 0 .defect ≤ net q 0 .cooperate then .C else .D
  else if x = record .fair then .C else .D

theorem best_attains (q : ℚ) (record : Opponent → X) :
    expected q record (best q record) = value q record := by
  by_cases same : record .fair = record .kind
  · simp only [expected, best, value, same, ↓reduceIte]
    split
    · rw [max_eq_left (by assumption)]
      simp [net, priced, install]
    · rw [max_eq_right (by grind)]
      simp [net, priced, install]
  · simp [expected, best, value, same, Ne.symm same, net, priced, install, pay, game]

theorem expected_le {q : ℚ} (hq : 0 ≤ q) (h₁ : q ≤ 1) (record : Opponent → X)
    (read : X → ActionPD) : expected q record read ≤ value q record := by
  unfold expected value
  split
  · rename_i same
    rw [same]
    cases read (record .kind)
    · apply le_max_of_le_left
      simp [net, priced, install]
    · apply le_max_of_le_right
      simp [net, priced, install]
  · cases read (record .fair) <;> cases read (record .kind) <;>
      norm_num [net, priced, install, pay, game, pdGame] <;> linarith

namespace Setup

variable (s : Setup) {M : Type} [DecidableEq M]

def record (store : Opponent → M) (t : ℕ) (w : Opponent) :=
  (store w, s.readout t w)

/-- Gross marginal benefit of a fresh trial. The first setup has no trial
and the second gets its answer after L ticks. Subtract the quoted cost
once, even if the answer is late. -/
def gain (store : Opponent → M) (q : ℚ) (L t : ℕ) :=
  value q ({s with latency := some L}.record store t) -
    value q ({s with latency := none}.record store t)

/-- Only a timely, otherwise unavailable distinction has positive
value for an interior prior. -/
theorem gain_eq (store : Opponent → M) (q : ℚ) (L t : ℕ) :
    s.gain store q L t =
      if L ≤ t ∧ store .fair = store .kind ∧
          t * s.simRate < min (s.delay .fair + 2) (s.delay .kind + 2) ∧
          t * s.proofRate < 3
      then min (q / 2) ((1 - q) / 4) else 0 := by
  have gap : net q 0 .prudent - max (net q 0 .cooperate) (net q 0 .defect) =
      min (q / 2) ((1 - q) / 4) := by
    norm_num [net, priced, pay, game, pdGame]
    cases le_total (q / 2) ((1 - q) / 4) with
    | inl h => rw [min_eq_left h, max_eq_right (by linarith)]; ring
    | inr h => rw [min_eq_right h, max_eq_left (by linarith)]; ring
  simp only [gain, value, record, Prod.mk.injEq, readout_same, delivered]
  simp only [Option.any_some, decide_eq_false_iff_not, not_le, Option.any_none, true_and]
  split_ifs <;> first | exact gap | grind

end Setup

end Rati.Bridge.ProgramChoice.Deadline
