/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FifthRatio

/-! # The cubic error off the diagonal

The law used to sample the data need not be the law in
the logarithm. Splitting off the diagonal entropy leaves a
single linear-score error proportional to their separation.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {p q : ProbDist A ℝ} {s v : unitInterval}
variable {r t u : ℝ}

theorem log_abs_linear (hr : -(1 / 2) ≤ r) : |log (1 + r)| ≤ 2 * |r| := by
  have hp : 0 < 1 + r := by linarith
  have h := log_ratio_bounds one_pos hp
  rw [div_one, add_sub_cancel_left, div_one] at h
  refine abs_le.mpr ⟨le_trans ?_ h.1, h.2.trans (by linarith [le_abs_self r, abs_nonneg r])⟩
  rw [le_div_iff₀ hp]
  linarith only [neg_le_abs r, mul_le_mul_of_nonneg_left hr (abs_nonneg r)]

theorem score_half (hp : ∀ a, 0 < p a) (q : ProbDist A ℝ) (hs : s.val ≤ 1 / 2) (a : A) :
    -(1 / 2) ≤ s.val * mixtureScore p q a := by
  unfold mixtureScore
  linarith only [hs, mul_nonneg s.property.1 (div_nonneg (q.nonneg a) (hp a).le)]

theorem abs_cube_cost (r : ℝ) : |r| ^ 3 ≤ r ^ 2 + r ^ 4 := by
  have h : |r| ≤ 1 + r ^ 2 := by nlinarith only [sq_nonneg (|r| - 1), sq_abs r]
  rw [pow_succ, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem score_cell_error (ht : 0 ≤ t) (hu : 0 ≤ u) (hr : -(1 / 2) ≤ t * r) :
    |(1 + u * r) * log (1 + t * r) - t * r - t * (u - t / 2) * r ^ 2| ≤
      4 * t ^ 2 * (u + t) * |r| ^ 3 := by
  have he := entropy_remainder hr
  have h : |u - t| ≤ u + t := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hs := mul_le_mul (mul_le_mul_of_nonneg_right h (abs_nonneg r)) (log_linear hr)
    (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_nonneg ht] at he
  rw [show (1 + u * r) * log (1 + t * r) - t * r - t * (u - t / 2) * r ^ 2 =
    ((1 + t * r) * log (1 + t * r) - t * r - (t * r) ^ 2 / 2) +
      (u - t) * r * (log (1 + t * r) - t * r) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add he hs).trans ?_
  rw [mul_pow t |r| 3, show |r| ^ 3 = |r| * r ^ 2 by rw [pow_succ', sq_abs]]
  linarith only [mul_nonneg (mul_nonneg hu (sq_nonneg t))
    (mul_nonneg (abs_nonneg r) (sq_nonneg r))]

end Rati.SLT.Switch
