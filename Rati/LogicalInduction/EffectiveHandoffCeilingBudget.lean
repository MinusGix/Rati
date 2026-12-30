/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCeilingSales
import Rati.LogicalInduction.EffectiveHandoffLedger

/-!
# Paying for each partial block

The lead account has a larger cash allowance but holds no shorts.
For each other account there are at most two open short orders, each
worth at most H. Only the account at the omitted stage is exempt.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State} {H : ℚ}

def room (H : ℚ) (p : Person) := if p = .lead then 0 else H

theorem room_pos (hp : 1 ≤ H) (p : Person) : 0 ≤ room H p := by
  unfold room
  split
  · exact le_rfl
  exact zero_le_one.trans hp

theorem total (hp : 1 ≤ H) (s : ℕ) (p : Person) :
    limit H s p + 2 * room H p ≤ 1 + 2 * H := by
  by_cases eq : p = .lead
  · subst p
    rw [room, ite_eq_left rfl, mul_zero, add_zero]
    exact (upper hp s).trans (le_add_of_nonneg_left zero_le_one)
  simp [limit, room, eq]

theorem Plan.order (plan : Plan k H q P) (prices : UnitPrices P) (ok : q.money.Good)
    (hp : 1 ≤ H) (size : (k : ℚ) ≤ H ^ 2) (le : q.stage ≤ k)
    (who : p.works q.stage) (keep : p ≠ .helper k)
    (small : q.money.gross p.role ≤ limit H q.stage p) (yes : i ≤ q.last P) :
    q.money.scale p.role * (q.tape P).cash q.stage i p.role ≤
      (if i = 0 then limit H (after q P) p - q.money.gross p.role else 0) ∧
    -room H p ≤ q.money.scale p.role * (q.tape P).shares q.stage i p.role := by
  have nn : 0 ≤ if i = 0 then limit H (after q P) p - q.money.gross p.role else 0 := by
    split
    · exact sub_nonneg.mpr (small.trans (limit_step hp _ _ _))
    exact le_rfl
  have pos := (ok.scale_pos p.role).le
  rcases who with rfl | rfl | rfl
  · have ne : q.stage ≠ k := fun eq => keep (congrArg Person.helper eq)
    obtain ⟨cash, qty⟩ := plan.aux prices ok hp small ne yes
    exact ⟨(mul_nonpos_of_nonneg_of_nonpos pos cash).trans nn, qty⟩
  · rw [room, ite_eq_left rfl, neg_zero]
    exact plan.lead prices ok hp small le yes
  obtain ⟨cash, qty⟩ := plan.current prices ok hp size small le yes
  exact ⟨(mul_nonpos_of_nonneg_of_nonpos pos cash).trans nn, qty⟩

theorem Plan.prefix (plan : Plan k H q P) (prices : UnitPrices P) (ok : q.money.Good)
    (hp : 1 ≤ H) (size : (k : ℚ) ≤ H ^ 2) (le : q.stage ≤ k)
    (who : p.works q.stage) (keep : p ≠ .helper k)
    (small : q.money.gross p.role ≤ limit H q.stage p) (len : j ≤ q.last P + 1) (w : State) :
    q.money.gross p.role +
      q.money.scale p.role * (∑ i ∈ range j, (q.tape P).cash q.stage i p.role) ≤
        limit H (after q P) p ∧
    q.money.gross p.role + q.mark P p.role w j ≤ 1 + 2 * H := by
  have unit (i : ℕ) (hi : i ∈ range j) := plan.order prices ok hp size le who keep small
    (Nat.le_of_lt_succ ((mem_range.mp hi).trans_le len))
  let S := q.money.scale p.role
  let G := q.money.gross p.role
  have available : G ≤ limit H (after q P) p := small.trans (limit_step hp _ _ _)
  have cash : G + S * (∑ i ∈ range j, (q.tape P).cash q.stage i p.role) ≤
      limit H (after q P) p := by
    rw [mul_sum, ← le_sub_iff_add_le']
    refine (sum_le_sum fun i hi => (unit i hi).1).trans ?_
    rw [sum_ite_eq']
    split
    · exact le_rfl
    exact sub_nonneg.mpr available
  refine ⟨cash, ?_⟩
  have each (i : ℕ) (hi : i ∈ range j) :
      -room H p ≤ S * q.liability P p.role w i := by
    have loss := Relay.loss_unit w (q.copy p.role i)
    rw [Block.liability, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (unit i hi).2 loss.1)
    rw [neg_mul]
    exact neg_le_neg (mul_le_of_le_one_right (room_pos hp _) loss.2)
  have floor : -(2 * room H p) ≤ S * ∑ i ∈ range j, q.liability P p.role w i := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum each)
    have hi : j ≤ 2 := len.trans (Nat.succ_le_succ (plan.bounds prices ok le).1)
    rw [sum_const, card_range, nsmul_eq_mul, mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (room_pos hp p))
  change G + S * (_ - _) ≤ _
  rw [mul_sub, ← add_sub_assoc]
  exact (sub_le_sub cash floor).trans (by rw [sub_neg_eq_add]; exact total hp _ _)

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
