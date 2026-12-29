/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! # Best approximation after dropping the highest power

A polynomial of degree at most k can be approximated on [-1,1]
by one of degree strictly below k with uniform error equal to
the absolute coefficient of degree k divided by 2^(k-1).
The coefficient bound for Chebyshev polynomials proves optimality.
-/

public section
namespace Rati.Math

open Polynomial Polynomial.Chebyshev Set

variable {k : ℕ} {P Q : ℝ[X]} {r : ℝ}

private theorem scaled_degree (a : ℝ) (hp : P.degree ≤ k) :
    (C a * P).degree ≤ k := by
  by_cases ha : a = 0
  · simp [ha]
  rwa [degree_C_mul ha]

private theorem extremal_coeff (hp : P.degree ≤ k) (hr : 0 < r)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ r) :
    P.coeff k ≤ r * 2 ^ (k - 1) := by
  have he := coeff_le_of_forall_abs_le_one (scaled_degree r⁻¹ hp) (fun x hx => by
    rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
    exact h x hx)
  rwa [coeff_C_mul, inv_mul_le_iff₀ hr] at he

/-- No degree less than k can give a smaller uniform error. -/
theorem chebyshev_lower (hp : P.degree ≤ k) (hq : Q.degree < k) (hr : 0 < r)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x - Q.eval x| ≤ r) :
    |P.coeff k| / 2 ^ (k - 1) ≤ r := by
  have hd := (degree_sub_le P Q).trans (max_le hp hq.le)
  have he (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |(P - Q).eval x| ≤ r := by
    simpa using h x hx
  have hu := extremal_coeff hd hr he
  have hl := extremal_coeff (P := -(P - Q)) (by rwa [degree_neg]) hr
    (fun x hx => by rw [eval_neg, abs_neg]; exact he x hx)
  have hz := (degree_lt_iff_coeff_zero _ _).mp hq k le_rfl
  rw [div_le_iff₀ (by positivity), abs_le]
  simp only [coeff_neg, coeff_sub, hz, sub_zero] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Subtracting a scaled Chebyshev polynomial cancels the top
coefficient and attains the bound. -/
theorem chebyshev_upper (hp : P.degree ≤ k) :
    ∃ Q : ℝ[X], Q.degree < k ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      |P.eval x - Q.eval x| ≤ |P.coeff k| / 2 ^ (k - 1) := by
  let a := P.coeff k / 2 ^ (k - 1)
  let D := C a * T ℝ k
  have hd : D.degree ≤ k := scaled_degree a (by simp)
  have he : D.coeff k = P.coeff k := by
    have ht : (T ℝ k).coeff k = 2 ^ (k - 1) := by
      simpa [leadingCoeff] using leadingCoeff_T ℝ (k : ℤ)
    rw [show D = C a * T ℝ k from rfl, coeff_C_mul, ht]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨P - D, (degree_lt_iff_coeff_zero _ _).mpr ?_, fun x hx => ?_⟩
  · intro j hj
    rcases hj.eq_or_lt with rfl | ht
    · rw [coeff_sub, he, sub_self]
    exact coeff_eq_zero_of_degree_lt ((degree_sub_le P D).trans_lt
      ((max_le hp hd).trans_lt (by exact_mod_cast ht)))
  rw [eval_sub, sub_sub_cancel, show D = C a * T ℝ k from rfl, eval_mul, eval_C, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (abs_eval_T_real_le_one _ (abs_le.mpr hx))).trans_eq ?_
  simp only [a, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (k - 1))]

end Rati.Math
