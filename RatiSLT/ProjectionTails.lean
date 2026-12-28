/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryRegression
import RatiSLT.ScoreTails

/-!
# Directional scores under an alternative

The centered score along any direction is sub-Gaussian at every vector
of predictors. These estimates do not require bounded parameters.
-/

noncomputable section
namespace Rati.SLT.BinaryRegression

open Rati.Learning DiscountProbe Finset Set

variable {ι : Type*} [Fintype ι]

/-- The shift in the mean of the score when moving away from the fair law. -/
def drift (v d : ι → ℝ) := ∑ i, d i * Real.tanh (v i)

theorem projection_shift (v d : ι → ℝ) (a : ι → Bool) :
    projection 0 d a = projection v d a + drift v d := by
  rw [projection, projection, drift, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, Real.tanh_zero]
  ring

theorem drift_sq (v d : ι → ℝ) : drift v d ^ 2 ≤ strength d * strength v := by
  unfold drift
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (strength_nonneg d))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (tanh_abs_le (v i)) 2

theorem tanh_error (x : ℝ) : |Real.tanh x - x| ≤ x ^ 2 := by
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => Real.tanh z - z) (f' := fun z => (Real.cosh z ^ 2)⁻¹ - 1) (C := |x|)
    (fun z _ => ((deriv_tanh z).sub (hasDerivAt_id' z)).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, ← tanh_sech, sub_right_comm, sub_self, zero_sub, abs_neg,
        abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
      exact (mul_le_of_le_one_right (abs_nonneg _) (tanh_abs_le_one z)).trans
        ((tanh_abs_le z).trans (abs_le.mpr hz)))
    (abs_le.mp (show |(0 : ℝ)| ≤ |x| by simp))
    (abs_le.mp (le_refl |x|))
  simpa only [Real.tanh_zero, sub_zero, Real.norm_eq_abs, ← sq, sq_abs] using h

theorem drift_error (v : ι → ℝ) {d : ι → ℝ} (hd : ∀ i, |d i| ≤ 1) :
    |drift v d - ∑ i, d i * v i| ≤ strength v := by
  rw [drift, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hd i)).trans (tanh_error (v i))

variable [DecidableEq ι]

theorem kl_global (u v : ι → ℝ) : klDiv (law u) (law v) ≤ strength (v - u) / 2 := by
  rw [kl_eq, strength, sum_div]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨z, _, he⟩ := kl_choice_taylor (u i) (v i)
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh z)))) (by norm_num)

theorem projection_mgf (v d : ι → ℝ) (θ : ℝ) :
    (law v).expect (fun a => Real.exp (θ * projection v d a)) =
      Real.exp (klDiv (law v) (law (v + θ • d))) := by
  let u := v + θ • d
  have he (a : ι → Bool) : projection v (u - v) a = θ * projection v d a := by
    simp only [u, add_sub_cancel_left, projection, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum]
  rw [ProbDist.expect]
  conv => rhs; rw [← one_mul (Real.exp _), ← (law u).sum_eq_one, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change law v a * Real.exp _ = law u a * Real.exp (klDiv (law v) (law u))
  apply Real.log_injOn_pos (mul_pos (law_pos _ _) (Real.exp_pos _))
    (mul_pos (law_pos _ _) (Real.exp_pos _))
  change Real.log (law v a * Real.exp (θ * projection v d a)) =
    Real.log (law u a * Real.exp (klDiv (law v) (law u)))
  rw [Real.log_mul (law_pos _ _).ne' (Real.exp_pos _).ne',
    Real.log_mul (law_pos _ _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, ← he]
  linarith only [log_ratio v u a]

theorem projection_exp_square (v d : ι → ℝ) {t : ℝ} (ht : 0 < t) (hd : strength d ≤ t) :
    (law v).expect (fun a => Real.exp (projection v d a ^ 2 / (4 * t))) ≤ Real.sqrt 2 := by
  refine exp_square_le _ _ ht fun θ => ?_
  rw [projection_mgf, Real.exp_le_exp]
  refine (kl_global _ _).trans ?_
  rw [add_sub_cancel_left]
  have h : strength (θ • d) = strength d * θ ^ 2 := by
    simp only [strength, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [mul_comm]
  rw [h]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) (by norm_num)

theorem projection_fourth (v d : ι → ℝ) {t : ℝ} (ht : 0 < t) (hd : strength d ≤ t) :
    (law v).expect (fun a => (1 + projection v d a ^ 2 / t) ^ 2) ≤ 64 * Real.sqrt 2 := by
  have h (s : ℝ) : (1 + s ^ 2 / t) ^ 2 ≤ 64 * Real.exp (s ^ 2 / (4 * t)) := by
    have h₀ := Real.add_one_le_exp (s ^ 2 / t / 8)
    have h₁ : 1 + s ^ 2 / t ≤ 8 * Real.exp (s ^ 2 / t / 8) := by linarith
    refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq ?_
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show s ^ 2 / t / 8 + s ^ 2 / t / 8 = s ^ 2 / (4 * t) by ring]
    norm_num
  have he := (law v).expect_mono fun a => h (projection v d a)
  rw [ProbDist.expect_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (projection_exp_square v d ht hd) (by norm_num))

end Rati.SLT.BinaryRegression
