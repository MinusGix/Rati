/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.VolumeMoment
import SLT.VolumeScaling.Invariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Power weighting with leading constants

Karamata's moment calculation for a sublevel volume with a power and a
logarithmic factor. The proof only uses the volume law, including when
the parameter space is singular.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {K : W → ℝ}
  {l m c r ε : ℝ}

theorem volume_dilation (h : HasLLCOn μ S K l m c) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => sublevelVol μ S K (t * a) / llcScale l m t)
      (𝓝[>] 0) (𝓝 (c * a ^ l)) := by
  have ht := tendsto_div_const_nhdsGT_zero (inv_pos.mpr ha)
  have hs := tendsto_llcScale_div_const_ratio (lam := l) (theta := m) (inv_pos.mpr ha)
  rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv] at hs
  refine ((Tendsto.comp h ht).mul hs).congr' ?_
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT zero_lt_one)] with t hta
  rw [← div_inv_eq_mul t a]
  exact div_mul_div_cancel₀ (llcScale_pos (lam := l) (theta := m) hta).ne'

theorem integrated_dilation (h : HasLLCOn μ S K l m c) (hμ : μ S ≠ ⊤)
    (hl : 0 < l) (hr : 0 < r) :
    Tendsto (fun t => (∫ s in Ioc (0 : ℝ) 1, sublevelVol μ S K (t * s ^ r⁻¹)) /
      llcScale l m t) (𝓝[>] 0) (𝓝 (c * (r / (l + r)))) := by
  have hp := div_pos hl hr
  have he : (∫ s in Ioc (0 : ℝ) 1, c * s ^ (l / r)) = c * (r / (l + r)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith)]
    field_simp
    ring
  rw [← he]
  simp_rw [← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => c + 1) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards with t
    exact (((measurable_sublevelVol hμ).comp
      (measurable_const.mul (measurable_id'.pow_const _))).div_const _).aestronglyMeasurable
  · filter_upwards [h.eventually (gt_mem_nhds (lt_add_one c)),
      Ioo_mem_nhdsGT zero_lt_one] with t ht ht'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hl' : t * s ^ r⁻¹ ≤ t := mul_le_of_le_one_right ht'.1.le
      (Real.rpow_le_one hs.1.le hs.2 (by positivity))
    have hu : sublevelVol μ S K (t * s ^ r⁻¹) ≤ sublevelVol μ S K t :=
      measureReal_mono (fun _ hw => ⟨hw.1, le_trans hw.2 hl'⟩)
        (measure_ne_top_of_subset inter_subset_left hμ)
    rw [Real.norm_of_nonneg (div_nonneg (sublevelVol_nonneg _ _ _ _) (llcScale_pos ht').le)]
    exact (div_le_div_of_nonneg_right hu (llcScale_pos ht').le).trans ht.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hu := volume_dilation h (Real.rpow_pos_of_pos hs.1 r⁻¹)
    rwa [← Real.rpow_mul hs.1.le, inv_mul_eq_div] at hu

/-- Weighting by the r-th power of the discrepancy increases the
learning coefficient by r and multiplies the constant by l/(l+r). -/
theorem weightedPrior_constant (h : HasLLCOn μ S K l m c) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hr : 0 ≤ r) :
    HasLLCOn (weightedPrior μ (fun w => K w ^ r)) S K (l + r) m (c * (l / (l + r))) := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa [weightedPrior, div_self hl.ne', withDensity_one] using h
  have he := (show Tendsto _ _ _ from h).sub (integrated_dilation h hμ hl hr)
  rw [show c - c * (r / (l + r)) = c * (l / (l + r)) by field_simp; ring] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ht : 0 < ε := hε
  rw [← sublevel_moment hS hμ hK h₀ hr ht, ← sub_div, sub_sub_cancel,
    llcScale, llcScale, Real.rpow_add ht]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Rati.SLT
