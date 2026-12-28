/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductDecision

/-!
# The logarithmic mean between the geometric and arithmetic means

These bounds give a uniform quadratic remainder at both endpoints
of the observable interval, including signals of either sign.
-/

noncomputable section
namespace Rati.SLT.ProductDecision

open MeasureTheory Set

private theorem affine (a b : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1, a + b * t) = a + b/2 := by
  rw [intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
  simp
  ring

theorem mean_bounds (z : ℝ) : |z| ≤ cost z ∧ cost z ≤ (1 + z^2) / 2 := by
  by_cases hz : z = 0
  · subst z
    norm_num
  have hp := sq_pos_of_ne_zero hz
  let L := Real.log (z^2)
  have he : Real.exp L = z^2 := Real.exp_log hp
  have h₀ : Real.exp (L / 2) = |z| := by rw [Real.exp_half, he, Real.sqrt_sq_eq_abs]
  have hi : IntervalIntegrable (fun t => Real.exp (L*t)) volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hc : cost z = ∫ t : ℝ in (0 : ℝ)..1, Real.exp (L*t) := by
    rw [cost,intervalIntegral.integral_of_le zero_le_one]
    simp_rw [Real.exp_mul,he]
  rw [hc]
  constructor
  · refine le_trans (b := ∫ t : ℝ in (0 : ℝ)..1, (1-L/2)*|z| + (L*|z|)*t)
      (le_of_eq (by rw [affine]; ring)) ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop) hi ?_
    intro t _
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L*t-L/2))
      (Real.exp_pos (L/2)).le
    rw [← Real.exp_add, add_sub_cancel, h₀] at h
    linarith only [h]
  refine le_trans (b := ∫ t : ℝ in (0 : ℝ)..1, 1 + (z^2-1)*t)
    ?_ (le_of_eq (by rw [affine]; ring))
  refine intervalIntegral.integral_mono_on zero_le_one hi
    (by apply Continuous.intervalIntegrable; fun_prop) ?_
  intro t ht
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ L) (sub_nonneg.mpr ht.2)
    ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,he] at h
  rw [mul_comm L t]
  linarith only [h]

theorem endpoint_remainder {x : ℝ} (hx : |x| = 1) (z : ℝ) :
    0 ≤ 1 - cost z - (1 - z^2)/2 ∧
      1 - cost z - (1 - z^2)/2 ≤ (z-x)^2/2 := by
  obtain ⟨hl,hu⟩ := mean_bounds z
  have hs : x^2 = 1 := by rw [← sq_abs, hx, one_pow]
  have he : z*x ≤ |z| := (le_abs_self _).trans_eq (by rw [abs_mul,hx,mul_one])
  constructor <;> linarith only [hs,he,hl,hu]

end Rati.SLT.ProductDecision
