/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayPolicy

/-!
# Accounting at arbitrary dates and worlds

An active order contributes the price difference in cash and one
liability if its copy fails while the reference pays. Each block is
followed by a wait until all its positions have settled.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

open OpenFrontier

def loss (w : State) (j : ℕ) := payout w none - payout w (some j)

theorem loss_unit (w : State) (j : ℕ) : 0 ≤ loss w j ∧ loss w j ≤ 1 := by
  cases w with
  | none => simp [loss, payout, Spread.pay]
  | some w => cases e : w j <;> simp [loss, payout, Spread.pay, bitPayoff, e]

theorem resolved {n j : ℕ} {w : State} (live : w ∈ stream.atDay n)
    (past : j < n) : loss w j = 0 := by
  cases w with
  | none => simp [loss, payout, Spread.pay]
  | some w =>
    have yes : w j = true := live w rfl j past
    simp [loss, payout, Spread.pay, bitPayoff, yes]

/-- On this world every currently open copy fails together. -/
def downturn (n : ℕ) : State := some (fun i => decide (i < n))

theorem downturn_live (n : ℕ) : downturn n ∈ stream.atDay n :=
  Spread.some_mem.mpr fun _ lt => decide_eq_true lt

theorem downturn_loss {n j : ℕ} (later : n ≤ j) : loss (downturn n) j = 1 := by
  simp [downturn, loss, payout, Spread.pay, bitPayoff, not_lt.mpr later]

namespace Plan

variable {h a b : ℕ → ℕ} {P Q : Prices} {r k i n : ℕ}
variable (p : Game h a b)

noncomputable def record (P : Prices) (r : ℕ) := p.tape P r (p.account P r).stage

noncomputable def due (P : Prices) (r : ℕ) (s : Bool) (w : State) (i : ℕ) :=
  (p.record P r i).quantity s * loss w (dest h (p.date r i) s)

theorem day (w : State) (s : Bool) (hi : i ≤ p.last P r) :
    dayProfit P payout (p.run P s) w (p.date r i) =
      (p.account P r).scale s * ((p.record P r i).cash s - p.due P r s w i) := by
  have onDay : p.Active P (p.date r i) (r, i) := ⟨hi, rfl⟩
  rw [dayProfit, p.run_eq, p.output_on onDay]
  simp only [post, DayStrategy.toPortfolio, List.foldr_cons, List.foldr_nil, portfolioProfit_add,
    portfolioProfit_single, portfolioProfit_zero, ExpressibleFeature.eval_neg, due, Record.cash,
    record, tape, ExpressibleFeature.eval, gap, loss]
  ring

theorem idle (w : State) (s : Bool) (off : ¬ ∃ ri, p.Active P n ri) :
    dayProfit P payout (p.run P s) w n = 0 := by
  simp only [dayProfit, p.run_eq, p.output_off off, DayStrategy.toPortfolio, List.foldr_nil,
    portfolioProfit_zero]

/-- Active slots strictly before the indicated endpoint. -/
noncomputable def slots (P : Prices) (r n : ℕ) :=
  (range (p.last P r + 1)).filter fun i => p.date r i < n

theorem slot_iff : i ∈ p.slots P r n ↔ i ≤ p.last P r ∧ p.date r i < n := by
  simp [slots]

theorem slots_full (P : Prices) (r : ℕ) (hi : p.date r (p.last P r) < n) :
    p.slots P r n = range (p.last P r + 1) := by
  ext i
  rw [slot_iff, mem_range, Nat.lt_succ_iff]
  exact and_iff_left_of_imp fun le => ((p.order r).monotone le).trans_lt hi

theorem slot_image (P : Prices) (r n : ℕ) :
    (p.slots P r n).image (p.date r) ⊆ Ico (p.start r) n := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
  exact mem_Ico.mpr ⟨p.early r i, (p.slot_iff.mp hi).2⟩

theorem sum_slots (P : Prices) (w : State) (s : Bool) (hi : n ≤ p.start (r + 1)) :
    ∑ d ∈ Ico (p.start r) n, dayProfit P payout (p.run P s) w d =
      (p.account P r).scale s * ((∑ i ∈ p.slots P r n, (p.record P r i).cash s) -
        ∑ i ∈ p.slots P r n, p.due P r s w i) := by
  rw [← sum_subset (p.slot_image P r n) ?_, sum_image (p.order r).injective.injOn,
    ← sum_sub_distrib, mul_sum]
  · exact sum_congr rfl fun i hi => p.day w s (p.slot_iff.mp hi).1
  intro d hd miss
  obtain ⟨lo, early⟩ := mem_Ico.mp hd
  apply p.idle
  rintro ⟨⟨q, i⟩, le, eq⟩
  change i ≤ p.last P q at le
  change p.date q i = d at eq
  have next := p.earlier (le.trans_lt (p.last_lt P q))
  have same := p.index_eq lo (early.trans_le hi) ((p.early _ _).trans_eq eq) (eq ▸ next)
  subst q
  exact miss (mem_image.mpr ⟨i, p.slot_iff.mpr ⟨le, eq.trans_lt early⟩, eq⟩)

variable {w : State}

theorem block (s : Bool) (live : w ∈ stream.atDay (p.start (r + 1))) :
    ∑ d ∈ Ico (p.start r) (p.start (r + 1)), dayProfit P payout (p.run P s) w d =
      (p.account P r).scale s * (p.record P r).net (p.account P r).stage s := by
  rw [p.sum_slots P w s le_rfl, p.slots_full P r (p.earlier (p.last_lt P r))]
  have zero (i) (hi : i ∈ range (p.last P r + 1)) : p.due P r s w i = 0 := by
    have lt := (Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt (p.last_lt P r)
    have done : dest h (p.date r i) s < p.start (r + 1) := by
      cases s
      · exact p.closed _ _ lt
      exact p.earlier lt
    rw [due, resolved live done, mul_zero]
  rw [sum_eq_zero zero, sub_zero]
  rfl

/-- Scale is half of the account's current capital, starting from two. -/
theorem opening (P : Prices) (s : Bool) (live : w ∈ stream.atDay (p.start r)) :
    ∑ d ∈ range (p.start r), dayProfit P payout (p.run P s) w d =
      2 * ((p.account P r).scale s - 1) := by
  induction r with
  | zero => simp [p.zero, account, Account.initial]
  | succ r ih =>
    have le := (p.inc (Nat.lt_succ_self r)).le
    rw [← sum_range_add_sum_Ico _ le, ih (stream.anti le live), p.block s live,
      account, Account.close]
    simp only [record, Tape.factor]
    ring

theorem mark (P : Prices) (s : Bool) (live : w ∈ stream.atDay n)
    (lo : p.start r ≤ n) (hi : n < p.start (r + 1)) :
    worldProfit P payout (p.run P s) w n =
      2 * ((p.account P r).scale s - 1) +
      (p.account P r).scale s * ((∑ i ∈ p.slots P r (n+1), (p.record P r i).cash s) -
        ∑ i ∈ p.slots P r (n+1), p.due P r s w i) := by
  rw [worldProfit, ← sum_range_add_sum_Ico _ (le_trans lo (Nat.le_succ _)),
    p.opening _ _ (stream.anti lo live), p.sum_slots _ _ _ hi]

end Plan
end Rati.LogicalInduction.Universal.Effective.Corner.Relay
