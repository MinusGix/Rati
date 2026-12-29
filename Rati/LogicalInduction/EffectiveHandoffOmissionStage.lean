/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOmissionMarket

/-!
# The market never passes the omitted helper

The cost bound on the distant order rules out a full sale at slot
one. The current sale is partial, so the only remaining possibility
is a full purchase on the distant leg. The stage then restarts.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h}

def Held (k : ℕ) (q : Block h) (P : Prices) : Prop :=
  ∀ i ≤ q.last P, Desired k q i (q.tape P i)

private theorem small (ok : q.money.Good) :
    level q.stage q.money.fee 1 ≤ lot q.stage ^ 2 := by
  have large := one_le_stake q.stage
  have rp : 1 ≤ Relay.ratio q.stage := le_trans (by norm_num) (Relay.large_ratio _)
  have l : q.money.fee / (4 * stake q.stage) ≤ 1 / 16 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) (stake_pos _))]
    linarith only [large, ok.fee_le.trans (Relay.fee_le _)]
  have length' : length q.stage - 1 - 1 = middle q.stage := by unfold length; omega
  unfold level
  rw [length']
  calc
    _ ≤ (1 / 16) / (Relay.ratio q.stage ^ middle q.stage) :=
      div_le_div_of_nonneg_right l (pow_nonneg (by linarith only [rp]) _)
    _ ≤ (1 / 16) / (Relay.ratio q.stage ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num)
        (pow_pos (by linarith only [rp]) _) (pow_le_pow_right₀ rp (middle_large _))
    _ = _ := by
      unfold Relay.ratio lot
      have pos := stake_pos q.stage
      field_simp
      ring

theorem Held.first (hold : Held k q P) (prices : UnitPrices P) (ne : q.stage ≠ k) :
    q.last P = 0 := by
  have gap := hold 0 (Nat.zero_le _)
  rw [Desired, ite_eq_right ne] at gap
  have sale := (q.valid prices 0 ((Nat.zero_le _).trans_lt (q.inside P))).low
    (gap.1.trans_le (Tape.level_pos q.stage (budget_pos _) _).le)
  exact Nat.eq_zero_of_not_pos fun lt => (Tape.before (u := q.tape P) (k := q.stage) lt).2.1 sale

theorem Held.short (hold : Held k q P) (prices : UnitPrices P) (ok : q.money.Good) :
    q.last P ≤ 1 := by
  by_cases eq : q.stage = k
  · by_contra! lt
    have rule := hold 1 lt.le
    rw [Desired, ite_eq_left eq] at rule
    have gap := (rule le_rfl).2.1
    rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at gap
    have valid := q.paid prices ok
    have sale := valid.sale (lt.trans (q.inside P)) (Tape.before lt).2
    have loss := (valid 1 (lt.trans (q.inside P))).costLeft
    rw [gap, sale] at loss
    nlinarith only [small ok, loss, pow_pos (lot_pos q.stage) 2]
  rw [hold.first prices eq]
  decide

theorem Held.stay (hold : Held k q P) (prices : UnitPrices P) (ok : q.money.Good)
    (eq : q.stage = k) : ¬ q.advance P := by
  have last := hold.short prices ok
  have gap := hold _ le_rfl
  rw [Desired, ite_eq_left eq] at gap
  have partialSale := (gap last).2.2.1
  have bound : q.last P + 1 < length q.stage := by
    have := middle_large q.stage
    unfold length
    omega
  rintro (sale | cont)
  · exact (lt_of_le_of_lt (neg_le_neg (one_le_stake q.stage)) partialSale).ne sale.symm
  exact (q.tape P).ends q.stage ⟨bound, cont⟩

theorem SetUp.cap (set : SetUp many k P) (prices : UnitPrices P) (r : ℕ) :
    (play many P r).stage ≤ k := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    let q := play many P r
    unfold Block.stage
    rw [next_money]
    rcases ih.eq_or_lt with same | low
    · have stay := Held.stay (set r) prices (good many prices r) same
      simp only [Account.close, ite_eq_right stay]
      exact same.le
    exact (Account.stages q.money _ _).2.trans low

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission
