/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOmitOpening
import Rati.LogicalInduction.EffectiveHandoffOmissionBound

/-!
# A uniform profit bound after either principal is removed

The market restarts stage zero immediately on every block. All
remaining readers have nonpositive settled cash gains and at most
one unit of outstanding short exposure in the block's own units.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Reader Finset
open Relay (lot stake)

variable {h : ℕ → ℕ} {P : Prices} {q : Block h} {s : Bool} {p : Person}

namespace Principals

theorem stage {many : Long h} (rule : ∀ r, Restart s (play many P r) P) (r : ℕ) :
    (play many P r).stage = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold Block.stage
    rw [next_money, Account.close, ite_eq_right (rule r).stay]
    exact ih

theorem Restart.net (rule : Restart s q P) (other : p ≠ missing s) : q.net P p.role ≤ 0 := by
  change ∑ i ∈ range (q.last P + 1), (q.tape P).cash q.stage i p.role ≤ 0
  rw [rule.stop, sum_range_one]
  exact rule.cash p other

private theorem units (prices : UnitPrices P) (base : q.stage = 0) (j : Role) :
    -(1 : ℚ) ≤ (q.tape P).shares q.stage 0 j := by
  have hit := q.valid prices 0 ((Nat.zero_le _).trans_lt (q.inside P))
  cases j with
  | left =>
    simp only [Tape.shares, Tape.part, mult, assign, factor, reduceCtorEq, ite_false,
      ite_true, one_mul]
    exact (neg_nonpos.mpr zero_le_one).trans (le_max_left ..)
  | right =>
    simpa [stake, Tape.shares, Tape.part, mult, assign, base] using hit.right.1
  | aux =>
    simp only [Tape.shares, Tape.part, mult, assign, factor, reduceCtorEq, ite_false,
      ite_true, one_mul]
    exact le_min (by norm_num) ((neg_le_neg ((lot_small q.stage).trans
      (by norm_num : (1 : ℚ) / 4 ≤ 1))).trans hit.left.1)

theorem Restart.mark (rule : Restart s q P) (prices : UnitPrices P) (ok : q.money.Good)
    (base : q.stage = 0) (other : p ≠ missing s) (n : ℕ) (w : State) :
    q.mark P p.role w (q.count P n) ≤ q.money.scale p.role * (2 * stake 0) := by
  rw [Block.mark]
  apply mul_le_mul_of_nonneg_left _ (ok.scale_pos p.role).le
  have one : q.count P n ≤ 1 := by
    rw [Block.count, rule.stop]
    exact min_le_left ..
  rcases one.eq_or_lt with eq | lt
  · rw [eq, sum_range_one, sum_range_one, Block.liability]
    have loss := Relay.loss_unit w (q.copy p.role 0)
    have floor := mul_le_mul_of_nonneg_right (units prices base p.role) loss.1
    rw [show stake 0 = 1 by norm_num [stake]]
    linarith only [floor, loss.2, rule.cash p other]
  rw [show q.count P n = 0 by omega]
  norm_num [stake]

/-- Both markets give the same ceiling, independently of the horizons
and capital scales of the auxiliary readers. -/
theorem bound (many : Long h) (s : Bool) :
    ∃ P : Prices, UnitPrices P ∧ ∀ p : Person, p ≠ missing s →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ 8 := by
  obtain ⟨P, prices, rule⟩ := market many s
  refine ⟨P, prices, fun p other n w live => ?_⟩
  have cap := fun r => (stage rule r).le
  have high := Omission.control (p := p) prices cap
    (fun r _ => (rule r).net other)
    (fun r _ => (rule r).mark prices (good many prices r) (stage rule r) other) n live
  norm_num [Relay.fee, stake] at high
  exact high

end Principals

theorem omit_lead_bound (many : Long h) :
    ∃ (P : Prices) (B : ℚ), UnitPrices P ∧ ∀ p : Person, p ≠ .lead →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ B := by
  obtain ⟨P, prices, safe⟩ := Principals.bound many false
  exact ⟨P, 8, prices, safe⟩

theorem omit_current_bound (many : Long h) :
    ∃ (P : Prices) (B : ℚ), UnitPrices P ∧ ∀ p : Person, p ≠ .current →
      ∀ n w, w ∈ stream.atDay n → worldProfit P payout (run many p P) w n ≤ B := by
  obtain ⟨P, prices, safe⟩ := Principals.bound many true
  exact ⟨P, 8, prices, safe⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
