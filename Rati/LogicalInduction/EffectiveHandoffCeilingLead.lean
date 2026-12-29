/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCeilingMarket

/-!
# Charging all lead purchases to a bounded allowance

At stage j the lead account has allowance H times two minus H times
the remaining installment. If it has not yet reached H, its next gain
is at most H/8. A change of stage frees half of the installment and
exactly covers the largest payment on that date.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State} {H : ℚ}

def limit (H : ℚ) (s : ℕ) (p : Person) : ℚ :=
  if p = .lead then H * (2 - Relay.fee s) else 1

noncomputable def after (q : Block h) (P : Prices) :=
  (q.money.close (q.net P) (q.advance P)).stage

theorem after_stay (no : ¬ q.advance P) : after q P = q.stage := by
  unfold after
  simp only [Account.close, ite_eq_right no, Block.stage]

theorem after_move (up : q.advance P) : after q P = q.stage + 1 := by
  unfold after
  simp only [Account.close, ite_eq_left up, Block.stage]

theorem lower (hp : 1 ≤ H) (s : ℕ) (p : Person) : 1 ≤ limit H s p := by
  unfold limit
  split
  · exact one_le_mul_of_one_le_of_one_le hp (by linarith only [Relay.fee_le s])
  exact le_rfl

theorem upper (hp : 1 ≤ H) (s : ℕ) : limit H s .lead ≤ 2 * H := by
  rw [limit, ite_eq_left rfl, mul_sub, mul_comm H 2]
  exact sub_le_self _ (mul_nonneg (zero_le_one.trans hp) (Relay.fee_pos _).le)

theorem limit_step (hp : 1 ≤ H) (p : Person) (q : Block h) (P : Prices) :
    limit H q.stage p ≤ limit H (after q P) p := by
  unfold limit
  split
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
        (Nat.add_le_add_right (Account.stages q.money (q.net P) (q.advance P)).1 _)) _)
      (zero_le_one.trans hp)
  exact le_rfl

theorem Plan.bounds (plan : Plan k H q P) (prices : UnitPrices P) (ok : q.money.Good)
    (le : q.stage ≤ k) : q.last P ≤ 1 ∧ after q P ≤ k := by
  rcases plan with ⟨eq, hold⟩ | ⟨_, _, seed⟩ | ⟨ne, _, move⟩
  · exact ⟨hold.short prices ok, (after_stay (hold.stay prices ok eq)).trans_le le⟩
  · have turn := Principals.restart seed prices ok
    exact ⟨turn.stop.trans_le (Nat.zero_le _), (after_stay turn.stay).trans_le le⟩
  obtain ⟨stop, up, _⟩ := move.out prices
  exact ⟨stop.trans_le (Nat.zero_le _), (after_move up).trans_le (lt_of_le_of_ne le ne)⟩

theorem Plan.stage (prices : UnitPrices P) (set : ∀ r, Plan k H (play many P r) P)
    (r : ℕ) : (play many P r).stage ≤ k := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [Block.stage, next_money]
    exact ((set r).bounds prices (good many prices r) ih).2

private theorem Plan.credit (plan : Plan k H q P) (prices : UnitPrices P) (ok : q.money.Good)
    (hp : 1 ≤ H) (small : q.money.gross .left ≤ limit H q.stage .lead) :
    q.money.gross .left + q.money.scale .left * (q.tape P).cash q.stage 0 .left ≤
      limit H (after q P) .lead := by
  have cap := ok.core .left (by decide)
  have pos := (ok.scale_pos .left).le
  have bound := small.trans (upper hp _)
  have grant (e : ℚ) (nn : 0 ≤ e) (eq : (q.tape P 0).discount false = e) :
      q.money.scale .left * (q.tape P).cash q.stage 0 .left ≤ q.money.gross .left / 4 * e := by
    have le := (q.valid prices 0 ((Nat.zero_le _).trans_lt (q.inside P))).left.2
    change _ * (max 0 ((q.tape P 0).quantity false) * (q.tape P 0).discount false) ≤ _
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left nn
      (max_le zero_le_one le)) pos).trans (mul_le_mul_of_nonneg_right cap nn)
  rcases plan with ⟨eq, hold⟩ | ⟨_, low, seed⟩ | ⟨_, _, move⟩
  · have info := hold 0 (Nat.zero_le _)
    rw [Omission.Desired, ite_eq_left eq] at info
    have gap := (info (Nat.zero_le _)).2.1
    rw [ite_eq_left rfl] at gap
    have pay := grant 0 le_rfl gap
    rw [mul_zero] at pay
    exact (add_le_of_nonpos_right pay).trans (small.trans (limit_step hp _ _ _))
  · obtain ⟨_, gap, _⟩ := seed
    have edge : H * (7/4) ≤ limit H (after q P) .lead := by
      rw [limit, ite_eq_left rfl]
      exact mul_le_mul_of_nonneg_left (by linarith only [Relay.fee_le (after q P)])
        (zero_le_one.trans hp)
    exact le_trans (by linarith only [grant _ (by norm_num) gap, low, hp]) edge
  have up := (move.out prices).2.1
  have pay := (grant _ (Relay.fee_pos _).le move.2).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right bound (by norm_num))
      (Relay.fee_pos _).le)
  refine (add_le_add small pay).trans_eq ?_
  have half : Relay.fee (q.stage + 1) = Relay.fee q.stage / 2 := by
    simp only [Relay.fee, show q.stage + 1 + 2 = q.stage + 2 + 1 by omega, pow_succ]
    ring
  rw [after_move up, limit, limit, ite_eq_left rfl, ite_eq_left rfl, half]
  ring


theorem Plan.lead (plan : Plan k H q P) (prices : UnitPrices P) (ok : q.money.Good)
    (hp : 1 ≤ H) (small : q.money.gross .left ≤ limit H q.stage .lead)
    (le : q.stage ≤ k) (yes : i ≤ q.last P) :
    q.money.scale .left * (q.tape P).cash q.stage i .left ≤
      (if i = 0 then limit H (after q P) .lead - q.money.gross .left else 0) ∧
    0 ≤ q.money.scale .left * (q.tape P).shares q.stage i .left := by
  have ne : i ≠ middle q.stage + 1 := by
    have hi := yes.trans (plan.bounds prices ok le).1
    have := Omission.middle_large q.stage
    omega
  by_cases start : i = 0
  · subst i
    rw [ite_eq_left rfl, le_sub_iff_add_le', Tape.shares]
    refine ⟨plan.credit prices ok hp small, mul_nonneg (ok.scale_pos _).le ?_⟩
    simp [mult, factor, Tape.part, assign]
  simp [Tape.shares, Tape.cash, Tape.part, assign, start, ne]

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
