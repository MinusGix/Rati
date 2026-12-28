/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeDesign

/-!
# Differentiating the probe likelihood

The centered score controls the log likelihood at every signal. Its
decrease is bounded below by the symmetrized KL curvature.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {u v : ℝ}

theorem continuous_score (d : ι → ℝ) (a : ι → Bool) :
    Continuous (fun v => score d v a) := by
  have ht : Continuous Real.tanh := continuous_iff_continuousAt.mpr fun x =>
    (deriv_tanh x).continuousAt
  unfold score scoreTerm
  fun_prop

theorem hasDerivAt_divergence_self (d : ι → ℝ) (u : ℝ) :
    HasDerivAt (divergence d u) 0 u := by
  unfold divergence
  simp_rw [kl_choice_eq]
  have h (i : ι) : HasDerivAt (fun v =>
      Real.log (Real.cosh (d i * v)) - Real.log (Real.cosh (d i * u)) -
      Real.tanh (d i * u) * (d i * v - d i * u)) 0 u := by
    have hl : HasDerivAt (fun v => d i * v) (d i) u := by
      simpa using (hasDerivAt_id' u).const_mul (d i)
    simpa only [Function.comp_def, sub_self] using
      (((deriv_log_cosh (d i * u)).comp u hl).sub_const (Real.log (Real.cosh (d i * u)))).fun_sub
        ((hl.sub_const (d i * u)).const_mul (Real.tanh (d i * u)))
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)

/-- The finite likelihood differentiated at any candidate signal. -/
theorem hasDerivAt_likelihood (d : ι → ℝ) (a : ι → Bool) (u : ℝ) :
    HasDerivAt (likelihood d a) (likelihood d a u * score d u a) u := by
  have he : likelihood d a = fun v => Real.exp
      (score d u a * (v - u) - divergence d u v) * likelihood d a u :=
    funext fun v => (div_eq_iff (likelihood_pos d a u).ne').mp (likelihood_ratio d a u v)
  have h := (((((hasDerivAt_id' u).sub_const u).const_mul (score d u a)).fun_sub
    (hasDerivAt_divergence_self d u)).exp).mul_const (likelihood d a u)
  have hz : divergence d u u = 0 := by simp [divergence, kl_choice_eq]
  nth_rw 1 [he]
  simpa only [hz, sub_self, zero_mul, mul_zero, sub_zero, Real.exp_zero, one_mul, mul_one,
    mul_comm (score d u a)] using h

theorem score_difference (d : ι → ℝ) (a : ι → Bool) (u v : ℝ) :
    (score d u a - score d v a) * (v - u) = divergence d u v + divergence d v u := by
  unfold score divergence
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [kl_choice_eq, kl_choice_eq, scoreTerm, scoreTerm]
  ring

theorem score_decrease (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (a : ι → Bool) :
    2 * curvature * strength d * (v - u) ^ 2 ≤ (score d u a - score d v a) * (v - u) := by
  rw [score_difference]
  have h := (divergence_bounds hd hv hu).1
  rw [sub_sq_comm] at h
  linarith [(divergence_bounds hd hu hv).1]

end Rati.SLT.DiscountProbe
