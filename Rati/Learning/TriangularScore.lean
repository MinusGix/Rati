/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularLaw

/-! # Triangular discrimination controls every bounded score -/

noncomputable section
namespace Rati.Learning.ProbDist
open Rati.Math.Triangular

variable {A : Type*} [Fintype A]

theorem triangular_le_two (p q : ProbDist A ℝ) : p.triangular q ≤ 2 := by
  have h (i) : term (p i) (q i) ≤ p i + q i := by
    have he := vote_square (p.nonneg i) (q.nonneg i)
    have hm := vote_mem (p.nonneg i) (q.nonneg i)
    have hl : vote (p i) (q i) ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
    nlinarith only [he, mul_le_mul_of_nonneg_left hl (add_nonneg (p.nonneg i) (q.nonneg i))]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq (by
    rw [Finset.sum_add_distrib, sum_eq_one, sum_eq_one, one_add_one_eq_two])

theorem triangular_score (p q : ProbDist A ℝ) (z : A → ℝ) (s : ℝ) :
    2 * s * (p.expect z - q.expect z) ≤ p.triangular q +
      s ^ 2 * (p.expect (fun i => z i ^ 2) + q.expect (fun i => z i ^ 2)) := by
  simp only [expect, triangular, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := cost_lower (p.nonneg i) (q.nonneg i) (s * z i)
  unfold cost at h
  linarith only [h]

theorem triangular_bounded (p q : ProbDist A ℝ) {z : A → ℝ} (h : ∀ i, |z i| ≤ 1) :
    (p.expect z - q.expect z) ^ 2 ≤ 2 * p.triangular q := by
  have hv (r : ProbDist A ℝ) : r.expect (fun i => z i ^ 2) ≤ 1 := by
    refine (r.expect_mono (g := fun _ => 1) ?_).trans_eq (r.expect_const 1)
    intro i
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h i)
  let s := (p.expect z - q.expect z) / 2
  have he := mul_le_mul_of_nonneg_left (add_le_add (hv p) (hv q)) (sq_nonneg s)
  have ht := p.triangular_score q z s
  unfold s at he ht
  linarith only [he, ht]

end Rati.Learning.ProbDist
