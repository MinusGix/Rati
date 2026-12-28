/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OccupationMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor

/-! # Polynomial approximation to a characteristic function

Taylor expansion along the imaginary axis keeps the remainder
polynomial in the observation. This permits a method of moments
argument without any exponential moments of the observations.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Complex Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
variable {u x : ℝ}

private theorem exp_deriv (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => cexp (c * y)) =
      fun y : ℝ => c ^ k * cexp (c * y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext1 x
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa only [ofReal_one] using (hasDerivAt_id' x).ofReal_comp
    rw [((hx.const_mul c).cexp.const_mul _).deriv, pow_succ]
    ring

private theorem exp_within (c : ℂ) (k : ℕ) (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun y : ℝ => cexp (c * y)) (Icc (0 : ℝ) 1) x =
      c ^ k * cexp (c * x) := by
  have ho : ContDiff ℝ k (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hc : ContDiff ℝ k (fun y : ℝ => cexp (c * y)) := by fun_prop
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    hc.contDiffAt hx, exp_deriv]

theorem imaginary_remainder (u : ℝ) (k : ℕ) (hk : 0 < k) :
    ‖cexp (u * I) - ∑ j ∈ range k, (u * I) ^ j / j.factorial‖ ≤
      (k : ℝ) * |u| ^ k / k.factorial := by
  cases k with
  | zero => exact False.elim (lt_irrefl 0 hk)
  | succ k =>
    let c := (u : ℂ) * I
    let f := fun y : ℝ => cexp (c * y)
    have ho : ContDiff ℝ (k + 1) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    have hc : ContDiff ℝ (k + 1) f := by unfold f; fun_prop
    have hn (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
        ‖iteratedDerivWithin (k + 1) f (Icc (0 : ℝ) 1) y‖ ≤ |u| ^ (k + 1) := by
      rw [exp_within c _ hy, norm_mul, norm_pow]
      have he : c * y = ↑(u * y) * I := by rw [ofReal_mul]; unfold c; ring
      rw [he, norm_exp_ofReal_mul_I, mul_one]
      simp [c]
    have hh := taylor_mean_remainder_bound hc.contDiffOn
      (right_mem_Icc.mpr zero_le_one) hn
    have he : taylorWithinEval f k (Icc (0 : ℝ) 1) 0 1 =
        ∑ j ∈ range (k + 1), c ^ j / j.factorial := by
      rw [taylor_within_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [exp_within c _ (left_mem_Icc.mpr zero_le_one)]
      simp only [sub_zero, one_pow, mul_one, ofReal_zero, mul_zero, exp_zero,
        real_smul, ofReal_inv, ofReal_natCast]
      ring
    rw [he, sub_zero, one_pow, mul_one, show f 1 = cexp c by simp [f]] at hh
    refine hh.trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp

theorem moment_odd (k : ℕ) : moment (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, moment, ih, mul_zero]

theorem moment_even (k : ℕ) :
    moment (2 * k) = ((2 * k).factorial : ℝ) / (2 ^ k * k.factorial) := by
  induction k with
  | zero => norm_num [moment]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, moment, ih, pow_succ,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    push_cast
    field_simp
    ring

def coeff (u : ℝ) (j : ℕ) := ((u : ℂ) * I) ^ j / j.factorial

private theorem even_coeff (u : ℝ) (k : ℕ) :
    coeff u (2 * k) * moment (2 * k) = (-(u : ℂ) ^ 2 / 2) ^ k / k.factorial := by
  rw [moment_even, coeff, pow_mul, mul_pow, I_sq, mul_neg_one, div_pow]
  push_cast
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), div_div]

def partialChar (u : ℝ) (k : ℕ) :=
  ∑ j ∈ range (2 * k), coeff u j * moment j

theorem partialChar_eq (u : ℝ) (k : ℕ) :
    partialChar u k = ∑ j ∈ range k, (-(u : ℂ) ^ 2 / 2) ^ j / j.factorial := by
  induction k with
  | zero => simp [partialChar]
  | succ k ih =>
    rw [partialChar, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, moment_odd, ofReal_zero, mul_zero, add_zero,
      even_coeff, ← partialChar, ih, sum_range_succ]

theorem partialChar_tendsto (u : ℝ) :
    Tendsto (partialChar u) atTop (𝓝 (cexp (-(u : ℂ) ^ 2 / 2))) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tendsto_sum_nat.congr
    fun n => (partialChar_eq u n).symm

def errorCoeff (u : ℝ) (j : ℕ) := (j : ℝ) * |u| ^ j / j.factorial

theorem errorCoeff_nonneg (u : ℝ) (j : ℕ) : 0 ≤ errorCoeff u j := by unfold errorCoeff; positivity

theorem error_tendsto (u : ℝ) : Tendsto (fun k : ℕ =>
    errorCoeff u (2 * (k + 1)) * moment (2 * (k + 1))) atTop (𝓝 0) := by
  have ht := (Real.summable_pow_div_factorial (u ^ 2 / 2)).tendsto_atTop_zero
  have he := ht.const_mul (u ^ 2)
  rw [mul_zero] at he
  refine he.congr fun k => ?_
  rw [errorCoeff, moment_even, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero _)), pow_mul, sq_abs, div_pow, Nat.factorial_succ k,
    pow_succ (u ^ 2), pow_succ (2 : ℝ)]
  push_cast
  field_simp

end Rati.Learning.Occupation
