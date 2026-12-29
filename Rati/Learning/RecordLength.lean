/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RecordIncrement

/-! # Two ways to concentrate a fixed observation budget

Record divergence has increasing increments. Transfer a block
to a longer record, or divide a fixed number of symbols into
equal records of greater length. Both operations increase KL
against a product reference, weakly.
-/

noncomputable section
namespace Rati.Learning.RecordKL
open Real

variable {E : Type*} [Fintype E] {p : ProbDist E ℝ}
    {Q : (n : ℕ) → ProbDist (Fin n → E) ℝ} {n i j m k : ℕ}

theorem empty (p : ProbDist E ℝ) (Q : (n : ℕ) → ProbDist (Fin n → E) ℝ) :
    klDiv (Q 0) (p.iid 0) = 0 := by
  have h := (Q 0).sum_eq_one
  have hp := (p.iid 0).sum_eq_one
  rw [Fintype.sum_unique] at h hp
  rw [klDiv, Fintype.sum_unique, h, hp, div_one, log_one, mul_zero]

theorem Stationary.block (h : Stationary Q) (hp : ∀ a, 0 < p a) (hij : i ≤ j) (k : ℕ) :
    klDiv (Q (i + k)) (p.iid (i + k)) - klDiv (Q i) (p.iid i) ≤
      klDiv (Q (j + k)) (p.iid (j + k)) - klDiv (Q j) (p.iid j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc j, h.chain hp (i + k), h.chain hp (j + k)]
    linarith only [ih, h.increment_mono hp (Nat.add_le_add_right hij k)]

theorem Stationary.average (h : Stationary Q) (hp : ∀ a, 0 < p a) (n : ℕ) :
    klDiv (Q n) (p.iid n) ≤ n * increment Q p n := by
  induction n with
  | zero => rw [empty, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [h.chain hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.increment_mono hp (Nat.le_succ n))
      (Nat.cast_nonneg (α := ℝ) _))
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [ih]

theorem Stationary.per_symbol (h : Stationary Q) (hp : ∀ a, 0 < p a) (hij : i ≤ j) :
    (j : ℝ) * klDiv (Q i) (p.iid i) ≤ (i : ℝ) * klDiv (Q j) (p.iid j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have he := (h.average hp i).trans (mul_le_mul_of_nonneg_left
      (h.increment_mono hp hij) (Nat.cast_nonneg i))
    rw [Nat.cast_add, Nat.cast_one, h.chain hp j]
    linarith only [ih, he]

theorem Stationary.allocate (h : Stationary Q) (hp : ∀ a, 0 < p a)
    (hij : i ≤ j) (he : m * i = k * j) :
    (m : ℝ) * klDiv (Q i) (p.iid i) ≤ (k : ℝ) * klDiv (Q j) (p.iid j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain rfl : i = 0 := by omega
    simp [empty p Q]
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hj : 0 < (j : ℝ))).mp
  have ht : (m : ℝ) * i = (k : ℝ) * j := by exact_mod_cast he
  rw [mul_left_comm, mul_left_comm (j : ℝ) (k : ℝ)]
  refine (mul_le_mul_of_nonneg_left (h.per_symbol hp hij) (Nat.cast_nonneg m)).trans_eq ?_
  rw [← mul_assoc, ht, mul_assoc]

end Rati.Learning.RecordKL
