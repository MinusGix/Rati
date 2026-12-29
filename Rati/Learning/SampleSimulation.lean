/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularComparison
import Rati.Learning.SampleVariance

/-!
# Simulating repeated samples from a random estimate

A single estimated row can be used for an entire independent
sample. These bounds concern the joint law after averaging out
the randomness of that estimate.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Rati.Math.Triangular Set Real

variable {A B : Type*} [Fintype A] [Fintype B]

theorem tv_sq_triangular (P Q : ProbDist A ℝ) :
    2 * tvDist P Q ^ 2 ≤ P.triangular Q := by
  let z (i) : ℝ := if Q i ≤ P i then 1 else -1
  have he : P.expect z - Q.expect z = 2 * tvDist P Q := by
    rw [expect, expect, ← Finset.sum_sub_distrib, tvDist, ← mul_assoc,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul]
    unfold z
    split
    · rename_i hi
      rw [mul_one, abs_of_nonneg (sub_nonneg.mpr hi)]
    rename_i hi
    rw [mul_neg_one, abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))]
  have h := P.triangular_bounded Q (z := z) fun i => by unfold z; split <;> norm_num
  rw [he] at h
  linarith only [h]

theorem tv_mixture_le (P : ProbDist A ℝ) (Q : ProbDist B ℝ) (G : A → ProbDist B ℝ) :
    tvDist Q (P.bind G) ≤ P.expect (fun i => tvDist Q (G i)) := by
  have e (j) : Q j - P.bind G j = ∑ i, P i * (Q j - G i j) := by
    rw [bind_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_eq_one, one_mul]
  unfold tvDist
  simp_rw [e]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [Finset.sum_comm, Finset.mul_sum, expect]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [abs_mul, abs_of_nonneg (P.nonneg i)]
  rw [← Finset.mul_sum, mul_left_comm]

/-- The estimated law may be biased. Its average triangular
discrimination from the target suffices. -/
theorem tv_sample_le (P : ProbDist A ℝ) (Q : ProbDist B ℝ) (G : A → ProbDist B ℝ) (n : ℕ) :
    tvDist (Q.iid n) (P.bind (fun i => (G i).iid n)) ^ 2 ≤
      (n / 2 : ℝ) * P.expect (fun i => Q.triangular (G i)) := by
  let z i := tvDist (Q.iid n) ((G i).iid n)
  have he : P.expect z ^ 2 ≤ P.expect (fun i => z i ^ 2) := by
    simpa using P.mean_error_le z 0
  refine ((pow_le_pow_left₀ (tvDist_nonneg _ _)
    (P.tv_mixture_le (Q.iid n) (fun i => (G i).iid n)) 2).trans he).trans ?_
  rw [← expect_const_mul]
  apply P.expect_mono
  intro i
  unfold z
  linarith only [((Q.iid n).tv_sq_triangular ((G i).iid n)).trans (Q.triangular_iid (G i) n)]

end Rati.Learning.ProbDist
