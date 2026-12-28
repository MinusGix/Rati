/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Biases
import RatiSLT.Finite
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Binary Boltzmann observations

The log odds are twice the signal. The KL divergence between any two
signals in [-1, 1] is uniformly comparable to their squared
difference. In particular, the constants are independent of how weak
the measurement is or whether the true action law is fair.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open Rati.Irrationality Rati.Learning MeasureTheory Set

def sign (a : Bool) : ℝ := if a then 1 else -1

def choice (z : ℝ) : ProbDist Bool ℝ := boltzPolicy 1 (fun a => sign a * z)

theorem choice_pos (z : ℝ) (a : Bool) : 0 < choice z a := by
  simp only [choice, boltzPolicy_apply, Fintype.sum_bool]
  positivity

theorem choice_zero : choice 0 = ProbDist.uniform := by
  ext a
  simp [choice, ProbDist.uniform_apply]

/-- The fluctuation about the expected log likelihood ratio is linear in the observable sign. -/
theorem log_ratio (z : ℝ) (a : Bool) :
    Real.log (choice 0 a / choice z a) = Real.log (Real.cosh z) - sign a * z := by
  have heq : choice 0 a / choice z a = Real.cosh z / Real.exp (sign a * z) := by
    simp [choice, sign, Real.cosh_eq]
    field_simp
  rw [heq, Real.log_div (Real.cosh_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]

theorem kl_choice (z : ℝ) :
    klDiv (choice 0) (choice z) = Real.log (Real.cosh z) := by
  simp only [klDiv, Fintype.sum_bool, log_ratio]
  simp [choice_zero, ProbDist.uniform_apply, sign]
  ring

theorem sign_sq (a : Bool) : sign a ^ 2 = 1 := by cases a <;> norm_num [sign]

theorem expect_sign (z : ℝ) : (choice z).expect sign = Real.tanh z := by
  simp [ProbDist.expect, choice, sign, Real.tanh_eq, sub_div]
  ring

theorem log_ratio_sub (u v : ℝ) (a : Bool) :
    Real.log (choice u a / choice v a) =
      Real.log (Real.cosh v) - Real.log (Real.cosh u) - sign a * (v - u) := by
  have h (t : ℝ) := log_ratio t a
  simp only [Real.log_div (choice_pos _ _).ne' (choice_pos _ _).ne'] at h ⊢
  linarith [h u, h v]

theorem kl_choice_eq (u v : ℝ) :
    klDiv (choice u) (choice v) =
      Real.log (Real.cosh v) - Real.log (Real.cosh u) - Real.tanh u * (v - u) := by
  change (choice u).expect (fun a => Real.log (choice u a / choice v a)) = _
  simp_rw [log_ratio_sub]
  rw [ProbDist.expect_sub, ProbDist.expect_const, ProbDist.expect_mul_const, expect_sign]

theorem deriv_log_cosh (u : ℝ) :
    HasDerivAt (fun v => Real.log (Real.cosh v)) (Real.tanh u) u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'

theorem deriv_tanh (u : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh u ^ 2)⁻¹) u := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, one_div] at h
  exact h

/-- An exact second-order formula for the Bernoulli KL divergence. -/
theorem kl_choice_taylor (u v : ℝ) :
    ∃ z ∈ uIcc u v, klDiv (choice u) (choice v) = (Real.cosh z ^ 2)⁻¹ * (v - u) ^ 2 / 2 := by
  by_cases he : u = v
  · subst v
    exact ⟨u, left_mem_uIcc, by simp [kl_choice_eq]⟩
  let A := fun z => Real.log (Real.cosh z)
  have hA : ContDiff ℝ (1 + 1) A := by
    unfold A
    exact Real.contDiff_cosh.log (fun x => (Real.cosh_pos x).ne')
  obtain ⟨z, hz, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := A)
    (n := 1) he (by simpa using hA.contDiffOn)
  have hd : derivWithin A (uIcc u v) u = Real.tanh u :=
    (deriv_log_cosh u).hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc he _ left_mem_uIcc)
  have hd' : deriv A = Real.tanh := funext fun x => (deriv_log_cosh x).deriv
  rw [taylorWithinEval_succ _ 0, taylor_within_zero_eval, iteratedDerivWithin_one,
    hd, iteratedDeriv_succ, iteratedDeriv_one, hd', (deriv_tanh z).deriv] at ht
  norm_num [Nat.factorial, A] at ht
  refine ⟨z, Ioo_subset_Icc_self hz, ?_⟩
  rw [kl_choice_eq]
  linarith

/-- Half the minimum curvature of log cosh on [-1, 1]. -/
def curvature : ℝ := (Real.cosh 1 ^ 2)⁻¹ / 2

theorem curvature_pos : 0 < curvature := by
  have := Real.cosh_pos 1
  unfold curvature
  positivity

theorem kl_choice_bounds {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    curvature * (v - u) ^ 2 ≤ klDiv (choice u) (choice v) ∧
    klDiv (choice u) (choice v) ≤ (v - u) ^ 2 / 2 := by
  obtain ⟨z, hz, he⟩ := kl_choice_taylor u v
  have hz' : z ∈ Icc (-1 : ℝ) 1 := uIcc_subset_Icc (abs_le.mp hu) (abs_le.mp hv) hz
  have hcos : Real.cosh z ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.mpr (by rw [abs_one]; exact abs_le.mpr hz')
  have hl : (Real.cosh 1 ^ 2)⁻¹ ≤ (Real.cosh z ^ 2)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_left₀ (Real.cosh_pos z).le hcos 2)
  have hh : (Real.cosh z ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh z))
  rw [he, curvature]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (v - u)),
    mul_le_mul_of_nonneg_right hh (sq_nonneg (v - u))]

end Rati.SLT.DiscountProbe
