/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularLaw
import Rati.Learning.AffinityBound

/-! # Triangular discrimination with a shared component

When a common observation law is mixed into both hypotheses,
two bounds are useful. One is linear in the remaining share.
The other uses a positive reference law and is quadratic.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Rati.Math Triangular

variable {A : Type*} [Fintype A] {t : ℝ} {r : ProbDist A ℝ}

/-- Replacing the observation by a common random draw with
probability t loses at least this fraction of the discrimination. -/
theorem triangular_shared (p q r : ProbDist A ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (mix t ht hu p r).triangular (mix t ht hu q r) ≤ (1 - t) * p.triangular q := by
  rw [triangular, triangular, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mix_apply, mix_apply, ← term_scale, term, term, add_sub_add_right_eq_sub,
    add_add_add_comm]
  have hp := mul_nonneg (sub_nonneg.mpr hu) (p.nonneg a)
  have hq := mul_nonneg (sub_nonneg.mpr hu) (q.nonneg a)
  rcases (add_nonneg hp hq).eq_or_lt with h | h
  · rw [show (1 - t) * p a = 0 by linarith, show (1 - t) * q a = 0 by linarith]
    simp
  exact div_le_div_of_nonneg_left (sq_nonneg _) h
    (le_add_of_nonneg_right (add_nonneg (mul_nonneg ht (r.nonneg a)) (mul_nonneg ht (r.nonneg a))))

/-- A positive common law can hide a small change quadratically,
with the cost measured by squared distance relative to that law. -/
theorem triangular_reference (p q : ProbDist A ℝ) (hr : ∀ a, 0 < r a)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    2 * t * (mix t ht hu p r).triangular (mix t ht hu q r) ≤
      (1 - t) ^ 2 * r.referenceDistance p q := by
  rw [triangular, referenceDistance, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mix_apply, mix_apply, term, add_sub_add_right_eq_sub, ← mul_sub, mul_pow,
    ← mul_div_assoc, ← mul_div_assoc]
  rcases ht.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_mul, zero_div]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hr a).le
  have hl : 2 * t * r a ≤
      (1 - t) * p a + t * r a + ((1 - t) * q a + t * r a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (p.nonneg a),
      mul_nonneg (sub_nonneg.mpr hu) (q.nonneg a)]
  rw [div_le_div_iff₀ ((mul_pos (by positivity) (hr a)).trans_le hl) (hr a),
    mul_right_comm _ _ (r a), mul_comm (2 * t * r a)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Rati.Learning.ProbDist
