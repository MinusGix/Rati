/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeRisk
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian mixtures for finite experiments

A bound for every deterministic exponential tilt implies a self-normalized
bound after integrating the tilt against a Gaussian. The variance budget may
vary with the record. For a deterministic design, the score has an exact
moment generating function in terms of KL divergence.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Rati.Learning

private theorem gaussian_tilt {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Integrable (fun s => Real.exp (s * x - b * s ^ 2 / 2)) volume ∧
    (∫ s : ℝ, Real.exp (s * x - b * s ^ 2 / 2)) =
      Real.exp (x ^ 2 / (2*b)) * Real.sqrt (Real.pi / (b/2)) := by
  have he (s : ℝ) : Real.exp (s * x - b * s ^ 2 / 2) =
      Real.exp (x ^ 2 / (2*b)) * Real.exp (-(b/2) * (s - x/b) ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [he]
  refine ⟨((integrable_exp_neg_mul_sq (half_pos hb)).comp_sub_right (x/b)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun s => Real.exp (-(b/2) * s ^ 2)), integral_gaussian]

/-- Finite-law Gaussian mixture inequality with a record-dependent variance
budget V and a deterministic regularizer r. -/
theorem gaussian_mixture {α : Type*} [Fintype α] (p : ProbDist α ℝ) (S V : α → ℝ)
    (hv : ∀ x, 0 ≤ V x)
    (h : ∀ θ : ℝ, p.expect (fun x => Real.exp (θ * S x - V x * θ ^ 2 / 2)) ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    p.expect (fun x => Real.exp (S x ^ 2 / (2 * (V x + r))) *
      Real.sqrt (r / (V x + r))) ≤ 1 := by
  let F (x : α) (s : ℝ) := Real.exp (s * S x - (V x + r) * s ^ 2 / 2)
  have hF (x : α) := gaussian_tilt (add_pos_of_nonneg_of_pos (hv x) hr) (S x)
  have hb (s : ℝ) : p.expect (fun x => F x s) ≤ Real.exp (-(r/2) * s ^ 2) := by
    have he (x : α) : F x s =
        Real.exp (-(r/2) * s ^ 2) * Real.exp (s * S x - V x * s ^ 2 / 2) := by
      unfold F
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    rw [ProbDist.expect_const_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (h s)
  have hi (x : α) (_ : x ∈ Finset.univ) : Integrable (fun s => p x * F x s) :=
    (hF x).1.const_mul _
  have he := integral_mono (integrable_finsetSum _ hi)
    (integrable_exp_neg_mul_sq (half_pos hr)) hb
  rw [integral_finsetSum _ hi, integral_gaussian] at he
  apply (mul_le_mul_iff_right₀ (show 0 < Real.sqrt (Real.pi / (r / 2)) by positivity)).mp
  rw [mul_one, ProbDist.expect, Finset.mul_sum]
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun x _ => ?_
  have he' : Real.sqrt (Real.pi / (r/2)) * Real.sqrt (r / (V x + r)) =
      Real.sqrt (Real.pi / ((V x + r)/2)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    have := hv x
    field_simp
  rw [integral_const_mul, show (∫ s, F x s) = _ from (hF x).2, ← he']
  ring

/-- A deterministic budget gives a uniform bound on an exponential
moment of the square. -/
theorem exp_square_le {α : Type*} [Fintype α] (p : ProbDist α ℝ) (S : α → ℝ)
    {t : ℝ} (ht : 0 < t) (h : ∀ θ, p.expect (fun x => Real.exp (θ * S x)) ≤
      Real.exp (t * θ ^ 2 / 2)) :
    p.expect (fun x => Real.exp (S x ^ 2 / (4 * t))) ≤ Real.sqrt 2 := by
  have hm (θ : ℝ) : p.expect (fun x => Real.exp (θ * S x - t * θ ^ 2 / 2)) ≤ 1 := by
    simp_rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    rw [ProbDist.expect_mul_const, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact h θ
  have he := gaussian_mixture p S (fun _ => t) (fun _ => ht.le) hm ht
  rw [ProbDist.expect_mul_const, show t / (t + t) = (2:ℝ)⁻¹ by field_simp; ring,
    Real.sqrt_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at he
  simpa only [show 2 * (t+t) = 4*t by ring] using he

namespace DiscountProbe

open Finset
variable {ι : Type*} [Fintype ι]

/-- The upper curvature bound is global. Large exponential tilts need
no constraint on the shifted signal. -/
theorem divergence_upper (d : ι → ℝ) (u v : ℝ) :
    divergence d u v ≤ strength d * (v - u) ^ 2 / 2 := by
  rw [strength, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨z, _, he⟩ := kl_choice_taylor (d i * u) (d i * v)
  rw [he, ← mul_sub, mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh z)))) (by norm_num)

variable [DecidableEq ι]

theorem score_mgf (d : ι → ℝ) (u θ : ℝ) :
    (probeChannel d u).expect (fun x => Real.exp (θ * score d u x)) =
      Real.exp (divergence d u (u + θ)) := by
  rw [ProbDist.expect]
  conv => rhs; rw [← one_mul (Real.exp _), ← (probeChannel d (u + θ)).sum_eq_one,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he := (div_eq_iff (likelihood_pos d x u).ne').mp (likelihood_ratio d x u (u+θ))
  rw [probeChannel_apply, probeChannel_apply, he, add_sub_cancel_left, Real.exp_sub,
    mul_comm θ, div_mul_eq_mul_div]
  field_simp

theorem score_exp_square (d : ι → ℝ) (u : ℝ) :
    (probeChannel d u).expect
      (fun x => Real.exp (score d u x ^ 2 / (4 * (2 + strength d)))) ≤ Real.sqrt 2 := by
  have hB := strength_nonneg d
  refine exp_square_le _ (score d u) (by positivity) fun θ => ?_
  rw [score_mgf, Real.exp_le_exp]
  refine (divergence_upper _ _ _).trans ?_
  rw [add_sub_cancel_left]
  nlinarith [sq_nonneg θ]

end DiscountProbe
end Rati.SLT
