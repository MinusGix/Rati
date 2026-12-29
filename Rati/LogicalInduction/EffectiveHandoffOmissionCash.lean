/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOmissionStage
import Rati.LogicalInduction.EffectiveHandoffSolvency

/-!
# Bounds on the other orders

Before the omitted stage all payments vanish. In that stage only
the missing account can earn positive cash. The others have at most
two active dates per block and a fixed lower bound on their shares.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State}

theorem Held.cash (hold : Held k q P) (prices : UnitPrices P) (ok : q.money.Good)
    (who : p.works q.stage) (other : p ≠ .helper k) (le : i ≤ q.last P) :
    (q.tape P).cash q.stage i p.role ≤ 0 := by
  have info := hold i le
  by_cases eq : q.stage = k
  · rw [Desired, ite_eq_left eq] at info
    have hi := le.trans (hold.short prices ok)
    obtain ⟨lo, gap, _, neg⟩ := info hi
    rcases who with rfl | rfl | rfl
    · exact (other (congrArg Person.helper eq)).elim
    · have ne : i ≠ middle q.stage + 1 := by have := middle_large q.stage; omega
      by_cases start : i = 0
      · rw [ite_eq_left start] at gap
        simp [Tape.cash, Person.role, gap]
      simp [Tape.cash, Tape.part, assign, Person.role, ne, start]
    exact mul_nonpos_of_nonpos_of_nonneg neg.le lo
  rw [Desired, ite_eq_right eq] at info
  have zero (s : Bool) : (q.tape P i).discount s = 0 := by
    cases s
    · exact info.2
    exact info.1
  rw [Tape.cash, zero, mul_zero]

theorem Held.net (hold : Held k q P) (prices : UnitPrices P) (ok : q.money.Good)
    (who : p.works q.stage) (other : p ≠ .helper k) : q.net P p.role ≤ 0 := by
  unfold Block.net Tape.net
  apply sum_nonpos
  exact fun _ hi => hold.cash prices ok who other (Nat.le_of_lt_succ (mem_range.mp hi))

theorem Held.shares (hold : Held k q P) (prices : UnitPrices P) (ok : q.money.Good)
    (cap : q.stage ≤ k) (who : p.works q.stage) (other : p ≠ .helper k) (le : i ≤ q.last P) :
    -stake k ≤ (q.tape P).shares q.stage i p.role := by
  have st := q.valid prices i (le.trans_lt (q.inside P))
  have sm : stake q.stage ≤ stake k := by unfold stake; gcongr
  have nn := (neg_nonpos.mpr (stake_pos k).le)
  have hi := le.trans (hold.short prices ok)
  have ne : i ≠ middle q.stage + 1 := by have := middle_large q.stage; omega
  rcases who with rfl | rfl | rfl
  · have no : q.stage ≠ k := fun yes => other (congrArg Person.helper yes)
    have eq := Nat.eq_zero_of_le_zero (le.trans_eq (hold.first prices no))
    subst i
    have low : lot q.stage ≤ 1 := by
      unfold lot
      rw [div_le_iff₀ (mul_pos (by norm_num) (stake_pos _))]
      linarith only [one_le_stake q.stage]
    simp only [Person.role, Tape.shares, mult, factor, Tape.part, assign, ite_true,
      reduceCtorEq, ite_false, one_mul]
    exact le_min nn ((neg_le_neg (low.trans (one_le_stake k))).trans st.left.1)
  · simp only [Person.role, Tape.shares, mult, Tape.part, assign, ite_eq_right ne,
      reduceCtorEq, ite_false]
    apply nn.trans
    exact mul_nonneg (by unfold factor; split_ifs <;>
        first | exact zero_le_one | exact (lot_pos _).le)
      (by split <;> first | exact le_max_left .. | exact le_rfl)
  simp only [Person.role, Tape.shares, mult, ite_true, one_mul]
  exact (neg_le_neg sm).trans st.right.1

theorem Held.mark (hold : Held k q P) (prices : UnitPrices P) (ok : q.money.Good)
    (cap : q.stage ≤ k) (who : p.works q.stage) (other : p ≠ .helper k) (n : ℕ) (w : State) :
    q.mark P p.role w (q.count P n) ≤ q.money.scale p.role * (2 * stake k) := by
  rw [Block.mark, ← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (ok.scale_pos p.role).le
  have hi : q.count P n ≤ 2 := (min_le_left ..).trans (Nat.succ_le_succ (hold.short prices ok))
  refine (sum_le_sum (g := fun _ => stake k) ?_).trans ?_
  · intro i mem
    have le := (q.count_iff.mp (mem_range.mp mem)).1
    have unit := Relay.loss_unit w (q.copy p.role i)
    have bound : -stake k ≤ q.liability P p.role w i := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (hold.shares prices ok cap who other le) unit.1)
      rw [neg_mul]
      exact neg_le_neg (mul_le_of_le_one_right (stake_pos k).le unit.2)
    linarith only [bound, hold.cash prices ok who other le]
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (stake_pos k).le

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission
