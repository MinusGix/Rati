/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayMarks

/-!
# Lower bounds and peaks of both realized price readers

Only the last order in the advance account can be a purchase.
Only today's purchase can lose in the current account. A common
downturn gives a large mark to the account responsible for a stage
change, even when its sales were spread across many different dates.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

namespace Plan

variable {h a b : ℕ → ℕ} {P Q : Prices} {r k i n : ℕ}
variable (p : Game h a b)
variable {w : State}

theorem valid_record (prices : UnitPrices P) (r : ℕ) :
    (p.record P r).Valid (p.account P r).stage := p.valid prices (p.stage_le P r)

theorem due_le (prices : UnitPrices P) (s : Bool) (w : State) (le : i ≤ p.last P r) :
    p.due P r s w i ≤ 1 := by
  have ok := p.valid_record prices r i (le.trans_lt (Tape.inside ..))
  have small : (p.record P r i).quantity s ≤ 1 := by
    cases s
    · exact ok.left.2
    exact ok.right.2
  exact (mul_le_of_le_one_left (loss_unit ..).1 small).trans (loss_unit ..).2

theorem prior_due (prices : UnitPrices P) (w : State) (lt : i < p.last P r) :
    p.due P r false w i ≤ 0 := by
  have sold := (p.valid_record prices r).sale (lt.trans (Tape.inside ..)) (Tape.before lt).2
  rw [due, sold]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lot_pos _).le) (loss_unit ..).1

theorem one_due (prices : UnitPrices P) (s : Bool) (live : w ∈ stream.atDay n) (r : ℕ) :
    ∑ i ∈ p.slots P r (n+1), p.due P r s w i ≤ 1 := by
  have onlyOne : ∃ l, ∀ i ∈ p.slots P r (n+1), i ≠ l → p.due P r s w i ≤ 0 := by
    cases s
    · exact ⟨p.last P r, fun i hi ne =>
        p.prior_due prices w (lt_of_le_of_ne (p.slot_iff.mp hi).1 ne)⟩
    have clear (i) (hi : i ∈ p.slots P r (n+1)) (ne : p.date r i ≠ n) :
        p.due P r true w i ≤ 0 := by
      have lt := lt_of_le_of_ne (Nat.le_of_lt_succ (p.slot_iff.mp hi).2) ne
      simp [due, dest, resolved live lt]
    by_cases day : ∃ l, p.date r l = n
    · obtain ⟨l, eq⟩ := day
      exact ⟨l, fun i mem ne => clear i mem fun hit =>
        ne ((p.order r).injective (hit.trans eq.symm))⟩
    exact ⟨0, fun i mem _ => clear i mem fun hit => day ⟨i, hit⟩⟩
  obtain ⟨l, unique⟩ := onlyOne
  calc
    _ ≤ ∑ i ∈ p.slots P r (n+1), if i = l then (1 : ℚ) else 0 := by
      apply sum_le_sum
      intro i hi
      split
      · exact p.due_le prices s w (p.slot_iff.mp hi).1
      next ne => exact unique i hi ne
    _ ≤ 1 := by rw [sum_ite_eq']; split <;> norm_num

theorem partial_loss (prices : UnitPrices P) (r n : ℕ) (s : Bool) :
    -(1 / 4) ≤ ∑ i ∈ p.slots P r n, (p.record P r i).cash s :=
  (neg_le_neg (fee_le _)).trans ((p.valid_record prices r).loss s _ (filter_subset _ _))

theorem risk (prices : UnitPrices P) (s : Bool) (live : w ∈ stream.atDay n) :
    -2 ≤ worldProfit P payout (p.run P s) w n := by
  obtain ⟨r, lo, hi⟩ := p.cover n
  rw [p.mark P s live lo hi]
  have low := p.partial_loss prices r (n+1) s
  have high := p.one_due prices s live r
  have pos := (p.good prices r).1 s
  linarith only [pos, mul_le_mul_of_nonneg_left low pos.le,
    mul_le_mul_of_nonneg_left high pos.le]

/-- The closing mark on the last active date sees the whole block. -/
noncomputable def finalDay (P : Prices) (r : ℕ) := p.date r (p.last P r)

theorem due_right (P : Prices) (r : ℕ) :
    ∑ i ∈ p.slots P r (p.finalDay P r + 1),
        p.due P r true (downturn (p.finalDay P r)) i =
      (p.record P r (p.last P r)).quantity true := by
  unfold finalDay
  rw [p.slots_full _ _ (Nat.lt_succ_self _), sum_range_succ]
  have gone (i) (hi : i ∈ range (p.last P r)) :
      p.due P r true (downturn (p.date r (p.last P r))) i = 0 := by
    have lt := p.order r (mem_range.mp hi)
    simp only [due, dest, ite_true, resolved (downturn_live _) lt, mul_zero]
  rw [sum_eq_zero gone, zero_add]
  simp [due, dest, downturn_loss le_rfl]

theorem due_left (P : Prices) (r : ℕ) :
    ∑ i ∈ p.slots P r (p.finalDay P r + 1),
        p.due P r false (downturn (p.finalDay P r)) i =
      ∑ i ∈ range (p.last P r + 1), (p.record P r i).quantity false := by
  unfold finalDay
  rw [p.slots_full _ _ (Nat.lt_succ_self _)]
  apply sum_congr rfl
  intro i hi
  have lt := (Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt (p.last_lt P r)
  have later := p.openAt r i _ lt (p.last_lt P r)
  simp [due, dest, downturn_loss later]

theorem peak (prices : UnitPrices P) (up : (p.record P r).Advance (p.account P r).stage) :
    ∃ s, (p.account P r).scale s * stake (p.account P r).stage ≤
      worldProfit P payout (p.run P s) (downturn (p.finalDay P r)) (p.finalDay P r) + 2 := by
  let n := p.finalDay P r
  have wins : ∃ s, ∑ i ∈ p.slots P r (n+1), p.due P r s (downturn n) i =
      -stake (p.account P r).stage := by
    rcases (p.valid_record prices r).large up with hit | many
    · exact ⟨true, (p.due_right _ _).trans hit⟩
    exact ⟨false, (p.due_left _ _).trans many⟩
  obtain ⟨s, eq⟩ := wins
  have pos := (p.good prices r).1 s
  refine ⟨s, ?_⟩
  rw [p.mark P s (downturn_live n) (p.early r _) (p.earlier (p.last_lt P r)), eq]
  linarith only [pos, mul_le_mul_of_nonneg_left (p.partial_loss prices r (n+1) s) pos.le]

theorem funds (prices : UnitPrices P) (r : ℕ) (s : Bool) :
    (p.account P r).scale s ≤
      worldProfit P payout (p.run P s) none (p.finalDay P r) + 2 := by
  let n := p.finalDay P r
  have pos := (p.good prices r).1 s
  have none_due (i : ℕ) : p.due P r s none i = 0 := by
    simp [due, loss, payout, Spread.pay]
  rw [p.mark P s (none_live n) (p.early r _) (p.earlier (p.last_lt P r)),
    sum_eq_zero (fun i _ => none_due i), sub_zero]
  linarith only [pos, mul_le_mul_of_nonneg_left (p.partial_loss prices r (n+1) s) pos.le]

end Plan
end Rati.LogicalInduction.Universal.Effective.Corner.Relay
