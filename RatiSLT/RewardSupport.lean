/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Measure.Support
import RatiSLT.PriorConcentration
import RatiSLT.SignalRecovery

/-! # When a prior allows learning zero

Outside the support, even the best likelihood cannot shrink the
squared error below the squared distance to the support. Inside
the support, a learner of the direct signal has local prior mass.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {x : ℝ} {K : ℕ → ℝ → ℝ}

theorem local_mass (h : 0 ∈ μ.support) :
    DiscountProbe.HasLocalMass μ unitInterval id 0 := by
  intro r hr
  refine ⟨Metric.closedBall 0 r ∩ unitInterval, inter_subset_right,
    Metric.isClosed_closedBall.measurableSet.inter measurableSet_Icc,
    (Measure.mem_support_iff_forall _).mp h _ (inter_mem
      (Metric.closedBall_mem_nhds _ hr) (Icc_mem_nhds (by norm_num) zero_lt_one)), ?_⟩
  intro x hx
  simpa only [Metric.mem_closedBall, Real.dist_eq, id_eq] using hx.1

theorem gap_of_not_supported (h : 0 ∉ μ.support) :
    ∃ r > (0 : ℝ), ∀ᵐ x ∂μ, r ≤ |x| := by
  rw [Measure.mem_support_iff_forall] at h
  push Not at h
  obtain ⟨U, hu, hn⟩ := h
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r, hr, ae_iff.mpr (measure_mono_null (fun x hx => he ?_) (nonpos_iff_eq_zero.mp hn))⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using lt_of_not_ge hx

theorem sq_mem (hx : x ∈ unitInterval) : x ^ 2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2

variable [IsFiniteMeasure μ]

theorem supported_of_infinite (hi : inverseMass μ = ∞) : 0 ∈ μ.support := by
  by_contra hn
  obtain ⟨r, hr, hh⟩ := gap_of_not_supported hn
  have ht := ae_restrict_of_ae (s := unitInterval) hh
  apply (inverseMass_finite.mpr _) hi
  refine ⟨ae_reward_ne.mp ?_, (integrable_const (μ := μ.restrict unitInterval) r⁻¹).mono'
    reciprocal_measurable.aestronglyMeasurable ?_⟩
  · filter_upwards [ht] with x hx using abs_pos.mp (hr.trans_le hx)
  filter_upwards [ht] with x hx
  rw [Real.norm_of_nonneg (reciprocal_nonneg _)]
  exact inv_anti₀ hr hx

theorem support_of_cost (hμ : μ unitInterval ≠ 0)
    (hc : ∀ n, Continuous (K n)) (hp : ∀ n x, 0 < K n x)
    (hs : Tendsto (fun n => priorCost μ (K n)) atTop (𝓝 0)) : 0 ∈ μ.support := by
  by_contra hn
  obtain ⟨r, hr, hh⟩ := gap_of_not_supported hn
  obtain ⟨n, ht⟩ := (hs.eventually (gt_mem_nhds (pow_pos hr 2))).exists
  apply ht.not_ge
  rw [priorCost, posteriorMean, le_div_iff₀ (prior_mass_pos hμ (hc n) (hp n)),
    ← integral_const_mul]
  have hi : IntegrableOn (K n) unitInterval μ := (hc n).integrableOn_Icc
  refine integral_mono_ae (hi.const_mul _) (Continuous.integrableOn_Icc (by fun_prop)) ?_
  filter_upwards [ae_restrict_of_ae hh] with x hx
  apply mul_le_mul_of_nonneg_right _ (hp _ _).le
  simpa only [sq_abs] using pow_le_pow_left₀ hr.le hx 2

end Rati.SLT.ProductModel
