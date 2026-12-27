/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FilterTrace

/-!
# A linear precision budget through one square root
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

namespace SignedFilter
variable {n t u j : ℕ} {p a c : ℝ}

private theorem decay (t : ℕ) : (8:ℝ) ^ t * (3 / 4) ^ (24 * t) ≤ 1 / 2 ^ (5 * t) := by
  rw [pow_mul,pow_mul,← mul_pow,← one_pow t (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) t

theorem precision (h : 53 * t ≤ u) :
    (2:ℝ) ^ (2 * (24 * t)) * (1 / 2 ^ u) ≤ 1 / 2 ^ (5 * t) := by
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem correct_error (v : p ∈ Icc (0 : ℝ) 1) (b : c ∈ Icc (0 : ℝ) 1)
    (l : 0 ≤ a) (k : a ≤ p ^ j) (h : p ^ j - a ≤ 1 / 2 ^ (53 * t)) (w : Fin (24 * t) → Bool) :
    |correct p c a j t w - p ^ j| ≤ 4 * (1 / 2 ^ (5 * t)) := by
  have q : p ^ j ≤ 1 := pow_le_one₀ v.1 v.2
  have y : |p ^ j - a| ≤ 1 / 2 ^ (53 * t) := by rwa [abs_of_nonneg (sub_nonneg.mpr k)]
  have x : |(-p) ^ j - a| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow,abs_neg,abs_of_nonneg v.1,abs_of_nonneg l]
    linarith only [q,k]
  have e : |a - p ^ j| ≤ 1 / 2 ^ (5 * t) := by
    rw [abs_sub_comm]
    exact y.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have f : |(p ^ j - a) * low c t w| ≤ 1 / 2 ^ (5 * t) := by
    rw [abs_mul, mul_comm]
    have d := low_bound (show |c| ≤ 1 by rw [abs_of_nonneg b.1]; exact b.2) t w
    exact (mul_le_mul d y (abs_nonneg _) (by positivity)).trans (precision le_rfl)
  have g : |((-p) ^ j - a) * low (-c) t w| ≤ 2 * (1 / 2 ^ (5 * t)) := by
    rw [abs_mul]
    exact mul_le_mul x ((tail_bound b t w).trans (decay t)) (abs_nonneg _) (by norm_num)
  rw [correct,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add e ((abs_add_le _ _).trans
    (add_le_add f g))).trans_eq (by ring))

theorem total_error (l : 0 < t) (h : 53 * t ≤ u) :
    2 * (2 * (2:ℝ) ^ (2 * (24 * t))) * (1 / 2 ^ u) + 4 * (1 / 2 ^ (5 * t)) ≤ 1 / 2 ^ t := by
  have e : 8 * (1 / (2:ℝ) ^ (5 * t)) ≤ 1 / 2 ^ t := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (8:ℝ) = 2 ^ 3 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [precision h,e]

end SignedFilter

end Rati.Condensation.Law.Marginal
