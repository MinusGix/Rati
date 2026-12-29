/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductMoments
import Rati.Learning.EmpiricalFrequency

/-! # Scores of independent blocks of a finite sample

A table on a small block can be multiplied across disjoint blocks
to estimate powers of its mean without self-products.
-/

noncomputable section
namespace Rati.Learning.ProbDist

variable {A : Type*} [Fintype A] (p : ProbDist A ℝ) {n m : ℕ}

def joinScores (f : (Fin m → A) → ℝ) (g : (Fin n → A) → ℝ)
    (x : Fin (m + n) → A) :=
  f ((Fin.appendEquiv m n).symm x).1 * g ((Fin.appendEquiv m n).symm x).2

theorem expect_joinScores (f : (Fin m → A) → ℝ) (g : (Fin n → A) → ℝ) :
    (p.iid (m + n)).expect (joinScores f g) =
      (p.iid m).expect f * (p.iid n).expect g := by
  unfold expect joinScores
  rw [← (Fin.appendEquiv m n).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change p.iid (m + n) (Fin.append x y) * (f x * g y) = _
  simp only [iid_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

theorem expect_joinScores_sq (f : (Fin m → A) → ℝ) (g : (Fin n → A) → ℝ) :
    (p.iid (m + n)).expect (fun x => joinScores f g x ^ 2) =
      (p.iid m).expect (fun x => f x ^ 2) * (p.iid n).expect (fun y => g y ^ 2) := by
  rw [← expect_joinScores]
  simp only [joinScores, mul_pow]
  rfl

/-- Multiply the scores of k disjoint blocks, each of size m. -/
def blockProduct (f : (Fin m → A) → ℝ) : (k : ℕ) → (Fin (m * k) → A) → ℝ
  | 0 => fun _ => 1
  | k + 1 => joinScores (blockProduct f k) f

theorem expect_blockProduct (f : (Fin m → A) → ℝ) (k : ℕ) :
    (p.iid (m * k)).expect (blockProduct f k) = ((p.iid m).expect f) ^ k := by
  induction k with
  | zero => simp [blockProduct, expect_const]
  | succ k ih =>
    change (p.iid (m * k + m)).expect (joinScores (blockProduct f k) f) = _
    rw [expect_joinScores, ih, pow_succ]

theorem expect_blockProduct_sq (f : (Fin m → A) → ℝ) (k : ℕ) :
    (p.iid (m * k)).expect (fun x => blockProduct f k x ^ 2) =
      ((p.iid m).expect (fun x => f x ^ 2)) ^ k := by
  induction k with
  | zero => simp [blockProduct, expect_const]
  | succ k ih =>
    change (p.iid (m * k + m)).expect (fun x => joinScores (blockProduct f k) f x ^ 2) = _
    rw [expect_joinScores_sq, ih, pow_succ]

/-- Drop leftover entries, preserving both moments for every sampling law. -/
theorem extend_score (f : (Fin m → A) → ℝ) (h : m ≤ n) :
    ∃ g : (Fin n → A) → ℝ, ∀ p : ProbDist A ℝ,
      (p.iid n).expect g = (p.iid m).expect f ∧
      (p.iid n).expect (fun x => g x ^ 2) = (p.iid m).expect (fun x => f x ^ 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨joinScores f (fun _ : Fin r → A => 1), fun p => ?_⟩
  rw [expect_joinScores, expect_joinScores_sq]
  simp [expect_const]

end Rati.Learning.ProbDist
