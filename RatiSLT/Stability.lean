/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision

/-!
# Stability under perturbations of the log likelihood

A single uniform comparison controls posterior means of *every*
measurable cost taking values in [0,1], including event indicators.
The reference kernel may depend on the data.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter
open scoped ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g L G : W → ℝ} {M δ : ℝ}

theorem integrableOn_exp_of_le (hS : MeasurableSet S) (hf : μ S ≠ ⊤)
    (hL : Measurable L) (hu : ∀ w ∈ S, L w ≤ M) :
    IntegrableOn (fun w => Real.exp (L w)) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hf.lt_top⟩
  refine (integrable_const (μ := μ.restrict S) (Real.exp M)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem hS] with w hw
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
  exact hu w hw

theorem setIntegral_exp_pos (hp : 0 < μ S)
    (hi : IntegrableOn (fun w => Real.exp (L w)) S μ) :
    0 < ∫ w in S, Real.exp (L w) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi]
  simpa [Function.support, Real.exp_ne_zero] using hp

private theorem exp_cost_integrable (hS : MeasurableSet S) (hg : Measurable g)
    (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hi : IntegrableOn (fun w => Real.exp (L w)) S μ) :
    IntegrableOn (fun w => g w * Real.exp (L w)) S μ := by
  refine hi.mono' (hg.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with w hw
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (hg' w hw).1]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hg' w hw).2

theorem posteriorMean_exp_mem (hS : MeasurableSet S) (hp : 0 < μ S) (hg : Measurable g)
    (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hi : IntegrableOn (fun w => Real.exp (L w)) S μ) :
    posteriorMean μ S g (fun w => Real.exp (L w)) ∈ Set.Icc (0 : ℝ) 1 := by
  have he := setIntegral_exp_pos hp hi
  unfold posteriorMean
  refine ⟨div_nonneg (setIntegral_nonneg hS fun w hw =>
    mul_nonneg (hg' w hw).1 (Real.exp_pos _).le) he.le, (div_le_one he).mpr ?_⟩
  exact setIntegral_mono_on (exp_cost_integrable hS hg hg' hi) hi hS
    (fun w hw => mul_le_of_le_one_left (Real.exp_pos _).le (hg' w hw).2)

private theorem posteriorMean_exp_le (hS : MeasurableSet S) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hL : IntegrableOn (fun w => Real.exp (L w)) S μ)
    (hG : IntegrableOn (fun w => Real.exp (G w)) S μ)
    (h : ∀ w ∈ S, |L w - G w| ≤ δ) :
    posteriorMean μ S g (fun w => Real.exp (L w)) ≤
      Real.exp (2 * δ) * posteriorMean μ S g (fun w => Real.exp (G w)) := by
  have hlo : Real.exp (-δ) * (∫ w in S, Real.exp (G w) ∂μ) ≤
      ∫ w in S, Real.exp (L w) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hG.const_mul _) hL hS fun w hw => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    exact (le_sub_iff_add_le.mp (abs_le.mp (h w hw)).1)
  have hhi : (∫ w in S, g w * Real.exp (L w) ∂μ) ≤
      Real.exp δ * (∫ w in S, g w * Real.exp (G w) ∂μ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (exp_cost_integrable hS hg hg' hL)
      ((exp_cost_integrable hS hg hg' hG).const_mul _) hS fun w hw => ?_
    rw [mul_left_comm (Real.exp δ), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (abs_le.mp (h w hw)).2)) (hg' w hw).1
  unfold posteriorMean
  refine (div_le_div₀ (mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg hS fun w hw =>
    mul_nonneg (hg' w hw).1 (Real.exp_pos _).le)) hhi
    (mul_pos (Real.exp_pos _) (setIntegral_exp_pos hp hG)) hlo).trans_eq ?_
  rw [mul_div_mul_comm, ← Real.exp_sub, sub_neg_eq_add, two_mul]

/-- A uniform log-likelihood error δ changes each posterior mean by at
most exp(2δ)-1. Both the numerator and the normalizing constant vary. -/
theorem posteriorMean_exp_stability (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hL : Measurable L) (hG : Measurable G) (hu : ∀ w ∈ S, G w ≤ M)
    (hδ : 0 ≤ δ) (h : ∀ w ∈ S, |L w - G w| ≤ δ) :
    |posteriorMean μ S g (fun w => Real.exp (L w)) -
      posteriorMean μ S g (fun w => Real.exp (G w))| ≤ Real.exp (2 * δ) - 1 := by
  have hi := integrableOn_exp_of_le hS hf hL (M := δ + M)
    fun w hw => (sub_le_iff_le_add.mp (abs_le.mp (h w hw)).2).trans
      (add_le_add le_rfl (hu w hw))
  have hj := integrableOn_exp_of_le hS hf hG hu
  have he : 0 ≤ Real.exp (2*δ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have bound (x y : ℝ) (hy : y ≤ 1) (hxy : x ≤ Real.exp (2 * δ) * y) :
      x - y ≤ Real.exp (2 * δ) - 1 := by
    nlinarith [mul_le_of_le_one_right he hy]
  exact abs_sub_le_iff.mpr
    ⟨bound _ _ (posteriorMean_exp_mem hS hp hg hg' hj).2
      (posteriorMean_exp_le hS hp hg hg' hi hj h),
     bound _ _ (posteriorMean_exp_mem hS hp hg hg' hi).2
      (posteriorMean_exp_le hS hp hg hg' hj hi fun w hw => by rw [abs_sub_comm]; exact h w hw)⟩

end Rati.SLT
