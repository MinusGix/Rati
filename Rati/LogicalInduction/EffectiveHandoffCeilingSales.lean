/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCeilingLead

/-!
# Marking the two sellers

Only the current account can sell a whole stake. A full sale occurs
only with enough capital in the lead account. The small discount on
the later copy keeps the helper's possible gain below one unit.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State} {H : ℚ}

theorem Plan.current (plan : Plan k H q P) (prices : UnitPrices P) (ok : q.money.Good)
    (hp : 1 ≤ H) (size : (k : ℚ) ≤ H ^ 2) (small : q.money.gross .right ≤ 1)
    (le : q.stage ≤ k) (yes : i ≤ q.last P) :
    (q.tape P).cash q.stage i .right ≤ 0 ∧
      -H ≤ q.money.scale .right * (q.tape P).shares q.stage i .right := by
  have partialSale (lo : 0 ≤ (q.tape P i).discount true)
      (lower : -1 < (q.tape P i).quantity true) (hi : (q.tape P i).quantity true < 0) :
      (q.tape P).cash q.stage i .right ≤ 0 ∧
        -H ≤ q.money.scale .right * (q.tape P).shares q.stage i .right := by
    refine ⟨mul_nonpos_of_nonpos_of_nonneg hi.le lo, ?_⟩
    have cap := ok.core .right (by decide)
    simp only [Tape.shares, mult, ite_true, one_mul, Tape.part, assign]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lower.le (ok.scale_pos .right).le)
    linarith only [cap, small, hp]
  rcases plan with ⟨eq, hold⟩ | ⟨_, _, seed⟩ | ⟨ne, left, move⟩
  · have info := hold _ yes
    rw [Omission.Desired, ite_eq_left eq] at info
    obtain ⟨lo, _, low, hi⟩ := info (yes.trans (hold.short prices ok))
    exact partialSale lo low hi
  · have stop := (Principals.restart seed prices ok).stop
    have eq := Nat.eq_zero_of_le_zero (yes.trans_eq stop)
    subst i
    obtain ⟨lo, _, low, hi⟩ := seed
    exact partialSale lo low hi
  obtain ⟨stop, _, sell⟩ := move.out prices
  have eq := Nat.eq_zero_of_le_zero (yes.trans_eq stop)
  subst i
  have amount : stake q.stage ≤ H ^ 2 := by
    have lt : q.stage + 1 ≤ k := lt_of_le_of_ne le ne
    refine le_trans ?_ size
    unfold stake
    exact_mod_cast lt
  have bound := risk ok (zero_lt_one.trans_le hp) left small amount
  simp only [Tape.cash, Tape.part, Tape.shares, assign, mult, ite_true, one_mul, decide_true,
    sell, move.1, mul_zero, mul_neg]
  exact ⟨le_rfl, neg_le_neg bound⟩

theorem Plan.aux (plan : Plan k H q P) (prices : UnitPrices P) (ok : q.money.Good)
    (hp : 1 ≤ H) (small : q.money.gross .aux ≤ 1) (ne : q.stage ≠ k) (yes : i ≤ q.last P) :
    (q.tape P).cash q.stage i .aux ≤ 0 ∧
      -H ≤ q.money.scale .aux * (q.tape P).shares q.stage i .aux := by
  have data : q.last P = 0 ∧ 0 ≤ (q.tape P 0).discount false ∧
      -Relay.fee q.stage ≤ (q.tape P 0).quantity false := by
    rcases plan with ⟨eq, _⟩ | ⟨_, _, seed⟩ | ⟨_, _, move⟩
    · exact (ne eq).elim
    · refine ⟨(Principals.restart seed prices ok).stop, ?_⟩
      obtain ⟨_, gap, lo, hi⟩ := seed
      rw [gap, Principals.purchase ok prices gap lo hi]
      exact ⟨by norm_num, (neg_nonpos.mpr (Relay.fee_pos _).le).trans zero_le_one⟩
    exact ⟨(move.out prices).1, (Relay.fee_pos _).le.trans_eq move.2.symm,
      sale ok prices move.2⟩
  obtain ⟨stop, nn, bound⟩ := data
  have eq := Nat.eq_zero_of_le_zero (yes.trans_eq stop)
  subst i
  simp only [Tape.cash, Tape.part, Tape.shares, assign, mult, reduceCtorEq,
    ite_false, factor, ite_true, one_mul, decide_false]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (min_le_left ..) nn, ?_⟩
  have le := le_min (neg_nonpos.mpr (Relay.fee_pos q.stage).le) bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (ok.scale_pos .aux).le)
  rw [mul_neg]
  exact neg_le_neg ((low ok small).trans hp)

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
