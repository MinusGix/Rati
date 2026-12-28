/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioning with a nuisance parameter

A uniform upper bound on posterior cost conditional on the nuisance
parameter survives mixing. Each conditional model is automatically
weighted by its evidence, including zero-evidence cases.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory Set Filter

variable {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
  {μ : Measure W} {ν : Measure V} {S : Set W} {T : Set V}
  {g F : W × V → ℝ} {c : ℝ}

private theorem slice_le {g F : W → ℝ} (hf : 0 ≤ F)
    (hi : IntegrableOn F S μ) (h : posteriorMean μ S g F ≤ c) :
    (∫ x in S, g x * F x ∂μ) ≤ c * ∫ x in S, F x ∂μ := by
  rcases (integral_nonneg (μ := μ.restrict S) hf).eq_or_lt with h₀ | hp
  · have he := (integral_eq_zero_iff_of_nonneg hf hi).mp h₀.symm
    have hz : (∫ x in S, g x * F x ∂μ) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      exact he.mono fun x hx => by simp [show F x = 0 from hx]
    rw [hz, ← h₀, mul_zero]
  · exact (div_le_iff₀ hp).mp h

/-- For a product prior, every conditional bound holds after mixing.
The likelihood and cost can depend on both parameters. -/
theorem posteriorMean_prod_le [SFinite μ] [SFinite ν]
    (hc : 0 ≤ c) (hf : 0 ≤ F) (hi : IntegrableOn F (S ×ˢ T) (μ.prod ν))
    (hg : IntegrableOn (fun w => g w * F w) (S ×ˢ T) (μ.prod ν))
    (h : ∀ᵐ y ∂ν.restrict T,
      posteriorMean μ S (fun x => g (x, y)) (fun x => F (x, y)) ≤ c) :
    posteriorMean (μ.prod ν) (S ×ˢ T) g F ≤ c := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hi hg
  rw [posteriorMean, ← Measure.prod_restrict]
  rcases (integral_nonneg (μ := (μ.restrict S).prod (ν.restrict T)) hf).eq_or_lt with h₀ | hp
  · rwa [← h₀, div_zero]
  rw [div_le_iff₀ hp, integral_prod_symm _ hg, integral_prod_symm _ hi, ← integral_const_mul]
  refine integral_mono_ae hg.integral_prod_right (hi.integral_prod_right.const_mul c) ?_
  filter_upwards [hi.prod_left_ae, h] with y hy hcy
  exact slice_le (fun x => hf (x, y)) hy hcy

/-- An averaged likelihood gives the same posterior for targets of
the first parameter as integrating both parameters jointly. -/
theorem posteriorMean_integral_eq {g : W → ℝ}
    [SFinite (μ.restrict S)] [SFinite (ν.restrict T)]
    (hi : Integrable F ((μ.restrict S).prod (ν.restrict T)))
    (hg : Integrable (fun w => g w.1 * F w) ((μ.restrict S).prod (ν.restrict T))) :
    posteriorMean μ S g (fun x => ∫ y in T, F (x, y) ∂ν) =
      posteriorMean ((μ.restrict S).prod (ν.restrict T)) univ (fun w => g w.1) F := by
  rw [posteriorMean, posteriorMean, setIntegral_univ, setIntegral_univ,
    integral_prod _ hi, integral_prod _ hg]
  simp_rw [integral_const_mul]

/-- A convenient form for bounded losses and finite observation laws.
Only the prior mass in the displayed parameter regions needs to be finite. -/
theorem posteriorMean_integral_le {g : W → ℝ} (hS : MeasurableSet S)
    [IsFiniteMeasure (μ.restrict S)] [IsFiniteMeasure (ν.restrict T)]
    (hc : 0 ≤ c) (hf : Measurable F) (hF : ∀ w, F w ∈ Icc (0 : ℝ) 1)
    (hg : Measurable g) (hb : ∀ x ∈ S, |g x| ≤ 1)
    (h : ∀ᵐ y ∂ν.restrict T, posteriorMean μ S g (fun x => F (x, y)) ≤ c) :
    posteriorMean μ S g (fun x => ∫ y in T, F (x, y) ∂ν) ≤ c := by
  have hi : Integrable F ((μ.restrict S).prod (ν.restrict T)) := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF w).1]
    exact (hF w).2
  have hj : Integrable (fun w => g w.1 * F w) ((μ.restrict S).prod (ν.restrict T)) := by
    refine hi.mono ((hg.comp measurable_fst).mul hf).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS)] with w hw
    rw [norm_mul, Real.norm_eq_abs (g _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _ hw)
  rw [posteriorMean_integral_eq hi hj, ← univ_prod_univ]
  refine posteriorMean_prod_le hc (fun w => (hF w).1) ?_ ?_ ?_
  · simpa only [univ_prod_univ, integrableOn_univ] using hi
  · simpa only [univ_prod_univ, integrableOn_univ] using hj
  simpa only [posteriorMean, Measure.restrict_univ] using h

end Rati.SLT
