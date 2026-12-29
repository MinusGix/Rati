/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularLaw
import Rati.Learning.AffinityTest

/-! # Comparing triangular discrimination with Hellinger distance

With the unnormalized squared Hellinger distance, the two
quantities are within a factor of two, including disjoint supports.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Rati.Math.Triangular Real

variable {A : Type*} [Fintype A] (p q : ProbDist A ℝ)

private theorem root_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y) ^ 2 ≤ term x y ∧ term x y ≤ 2 * (√x - √y) ^ 2 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · simp [show x = 0 by linarith, show y = 0 by linarith, term_self]
  have he : (x - y) ^ 2 = (√x - √y) ^ 2 * (√x + √y) ^ 2 := by
    rw [← mul_pow, mul_comm (√x - √y), ← sq_sub_sq, sq_sqrt hx, sq_sqrt hy]
  rw [term, le_div_iff₀ h, div_le_iff₀ h, he]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [sq_sqrt hx, sq_sqrt hy, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]
  rw [mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [sq_sqrt hx, sq_sqrt hy, sq_nonneg (√x - √y)]

theorem hellinger_le_triangular : p.hellingerSq q ≤ p.triangular q := by
  rw [hellingerSq_eq, triangular]
  exact Finset.sum_le_sum fun a _ => (root_term (p.nonneg a) (q.nonneg a)).1

theorem triangular_le_hellinger : p.triangular q ≤ 2 * p.hellingerSq q := by
  rw [hellingerSq_eq, triangular, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (root_term (p.nonneg a) (q.nonneg a)).2

theorem triangular_nonneg : 0 ≤ p.triangular q :=
  (p.hellingerSq_nonneg q).trans (p.hellinger_le_triangular q)

theorem triangular_le_log (h : 0 < bhattacharyya p q) :
    p.triangular q ≤ 4 * -log (bhattacharyya p q) := by
  apply (p.triangular_le_hellinger q).trans
  rw [hellingerSq]
  linarith [Real.log_le_sub_one_of_pos h]

theorem affinity_le_exp_triangular :
    bhattacharyya p q ≤ exp (-p.triangular q / 4) := by
  have h := p.triangular_le_hellinger q
  rw [hellingerSq] at h
  exact le_trans (by linarith only [h]) (add_one_le_exp _)

end Rati.Learning.ProbDist
