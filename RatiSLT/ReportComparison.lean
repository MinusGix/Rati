/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorCrossing

/-!
# Transferring posterior bounds to costs

An almost everywhere bound by a constant plus a multiple of a
second loss transfers to posterior reports. In particular this
turns a posterior tail bound into a bound on a bounded cost.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open BinaryRegression MeasureTheory Set Filter
open scoped Topology ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {v : W → ℕ → ℝ} {g h : W → ℝ} {z c d : ℝ} {n : ℕ} {a : Row n}

theorem likelihood_integrable (hv : Measurable v) (a : Row n) :
    Integrable (fun w => model v n w a) μ := by
  simpa only [one_mul] using weighted_integrable hv (integrable_const (μ := μ) (1 : ℝ)) n a

theorem likelihood_positive (hμ : 0 < μ.real univ) (hv : Measurable v) (a : Row n) :
    0 < ∫ w, model v n w a ∂μ := by
  have hs : Function.support (fun w => model v n w a) = univ :=
    eq_univ_of_forall fun w => (law_pos _ a).ne'
  rw [integral_pos_iff_support_of_nonneg (fun w => (model _ _ w).nonneg _)
    (likelihood_integrable hv a), hs]
  exact (ENNReal.toReal_pos_iff.mp hμ).1

omit [IsFiniteMeasure μ] in
theorem report_nonneg (hg : ∀ᵐ w ∂μ, 0 ≤ g w) :
    0 ≤ report μ v g n a := by
  simp only [report, posteriorMean, setIntegral_univ]
  exact div_nonneg (integral_nonneg_of_ae (hg.mono fun w hw =>
    mul_nonneg hw ((model _ _ w).nonneg _))) (integral_nonneg fun w => (model _ _ w).nonneg _)

theorem report_compare (hμ : 0 < μ.real univ) (hv : Measurable v)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (he : ∀ᵐ w ∂μ, |g w - z| ≤ c + d * h w) (a : Row n) :
    |report μ v g n a - z| ≤ c + d * report μ v h n a := by
  let F w := model v n w a
  have hi : Integrable F μ := likelihood_integrable hv a
  have hp : 0 < ∫ w, F w ∂μ := likelihood_positive hμ hv a
  have ht : |∫ w, g w * F w - z * F w ∂μ| ≤ ∫ w, c * F w + d * (h w * F w) ∂μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      ((weighted_integrable hv hg n a).sub (hi.const_mul z)).abs
      ((hi.const_mul c).add ((weighted_integrable hv hh n a).const_mul d)) ?_)
    filter_upwards [he] with w hw
    have hf := (model v n w).nonneg a
    dsimp only [F]
    rw [← sub_mul, abs_mul, abs_of_nonneg hf, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right hw hf
  rw [integral_sub (weighted_integrable hv hg n a) (hi.const_mul z),
    integral_add (hi.const_mul c) ((weighted_integrable hv hh n a).const_mul d),
    integral_const_mul, integral_const_mul, integral_const_mul] at ht
  simp only [report, posteriorMean, setIntegral_univ]
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, add_mul, mul_assoc,
    div_mul_cancel₀ _ hp.ne', mul_comm _ z]
  exact ht

theorem report_of_tail {S : Set W} (hμ : 0 < μ.real univ) (hv : Measurable v)
    (hg : Measurable g) (hs : MeasurableSet S) (hc : 0 ≤ c)
    (hu : ∀ᵐ w ∂μ, |g w| ≤ d) (he : ∀ᵐ w ∂μ, w ∉ S → |g w| ≤ c) (a : Row n) :
    |report μ v g n a| ≤ c + d * probability μ v S n a := by
  have hi : Integrable g μ := (integrable_const d).mono' hg.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using hu)
  rw [← sub_zero (report _ _ _ _ _)]
  refine report_compare hμ hv hi (indicator_integrable μ hs) ?_ a
  filter_upwards [hu, he] with w hw he'
  by_cases h : w ∈ S
  · simpa [h] using hw.trans (le_add_of_nonneg_left hc)
  simpa [h] using he' h

/-- Convergence in a loss h suffices for every bounded cost that is
uniformly close to its target on small h-sublevel sets, up to null sets. -/
theorem report_tendsto {A : (n : ℕ) → Row n} (hμ : 0 < μ.real univ) (hv : Measurable v)
    (hg : Measurable g) (hb : ∀ᵐ w ∂μ, |g w| ≤ d)
    (hh : Integrable h μ) (hn : ∀ᵐ w ∂μ, 0 ≤ h w)
    (hl : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᵐ w ∂μ, h w < δ → |g w - z| ≤ ε)
    (ht : Tendsto (fun n => report μ v h n (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => report μ v g n (A n)) atTop (𝓝 z) := by
  have hi : Integrable g μ := (integrable_const d).mono' hg.aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs] using hb)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, he⟩ := hl (ε/2) (half_pos hε)
  let C := (|d| + |z|) / δ
  have hu : ∀ᵐ w ∂μ, |g w - z| ≤ ε/2 + C * h w := by
    filter_upwards [hb, he, hn] with w hw hw' hn'
    rcases lt_or_ge (h w) δ with hl' | hl'
    · exact (hw' hl').trans (le_add_of_nonneg_right (by unfold C; positivity))
    have hp : 0 ≤ C := by unfold C; positivity
    have hc : |d| + |z| ≤ C * h w := by
      rw [← div_mul_cancel₀ (|d| + |z|) hδ.ne']
      exact mul_le_mul_of_nonneg_left hl' hp
    exact (abs_sub _ _).trans ((add_le_add_left (hw.trans (le_abs_self d)) _).trans
      (hc.trans (le_add_of_nonneg_left (half_pos hε).le)))
  have hC := (ht.const_mul C).eventually (gt_mem_nhds
    (show C * 0 < ε/2 by simpa using half_pos hε))
  filter_upwards [hC] with n hn'
  rw [Real.dist_eq]
  exact (report_compare hμ hv hi hh hu (A n)).trans_lt (by linarith only [hn'])

end Rati.SLT.BinaryEvidence
