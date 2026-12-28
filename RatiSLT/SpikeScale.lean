/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LaplaceShift

/-! # Volumes on the logarithmically enlarged sublevel set

Reaching loss c log(t)/t in place of c/t multiplies volume by a
power of log(t) equal to the learning coefficient. No leading constant
in the volume law is required.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory Filter MeasureTheory Asymptotics Set
open scoped Topology

variable {l m a c : ℝ}

def cutoff (c t : ℝ) := c * Real.log t / t

theorem cutoff_tendsto (hc : 0 < c) :
    Tendsto (cutoff c) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · unfold cutoff
    simpa only [id_eq, mul_zero, ← mul_div_assoc] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul c
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_pos (mul_pos hc (Real.log_pos ht)) (zero_lt_one.trans ht)

theorem cutoff_log (hc : 0 < c) :
    Tendsto (fun t => -Real.log (cutoff c t) / Real.log t) atTop (𝓝 1) := by
  have ht := Real.tendsto_log_atTop
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h₂ := tendsto_const_nhds.div_atTop (a := Real.log c) ht
  have he := (tendsto_const_nhds (x := (1 : ℝ))).sub (h₂.add h₁)
  rw [add_zero, sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t h
  have hp := zero_lt_one.trans h
  have hq := Real.log_pos h
  simp only [Function.comp_apply, id_eq, cutoff]
  rw [Real.log_div (mul_pos hc hq).ne' hp.ne', Real.log_mul hc.ne' hq.ne']
  field_simp
  ring

theorem cutoff_scale (l m : ℝ) (hc : 0 < c) :
    Tendsto (fun t => llcScale l m (cutoff c t) / laplaceScale l (m + l) t)
      atTop (𝓝 (c ^ l)) := by
  have he := ((cutoff_log hc).rpow_const (p := m - 1)
    (Or.inl one_ne_zero)).const_mul (c ^ l)
  rw [Real.one_rpow, mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (cutoff_tendsto hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with t ht hc'
  have hp := zero_lt_one.trans ht
  have hq := Real.log_pos ht
  have hr := neg_pos.mpr (Real.log_neg hc'.1 hc'.2)
  rw [Real.div_rpow hr.le hq.le, laplaceScale, show m + l - 1 = l + (m - 1) by ring,
    Real.rpow_add hq, Real.rpow_neg hp.le, llcScale]
  have hct : cutoff c t ^ l = c ^ l * Real.log t ^ l / t ^ l := by
    rw [cutoff, Real.div_rpow (by positivity) hp.le, Real.mul_rpow hc.le hq.le]
  rw [hct]
  field_simp

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {K : W → ℝ} {S : Set W}

theorem volume_bounds (h : HasLLCExponentsOn ν S K l m) (hc : 0 < c) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ t in atTop,
      A * laplaceScale l (m + l) t ≤ sublevelVol ν S K (cutoff c t) ∧
      sublevelVol ν S K (cutoff c t) ≤ B * laplaceScale l (m + l) t := by
  have he : (sublevelVol ν S K ∘ cutoff c) =Θ[atTop] laplaceScale l (m + l) :=
    (h.comp_tendsto (cutoff_tendsto hc)).trans
      (isTheta_of_div_tendsto_nhds_ne_zero (cutoff_scale l m hc) (by positivity)).symm
  obtain ⟨A, hA, hl⟩ := he.2.exists_pos
  obtain ⟨B, hB, hu⟩ := he.1.exists_pos
  refine ⟨A⁻¹, by positivity, B, hB, ?_⟩
  filter_upwards [hl.bound, hu.bound, eventually_gt_atTop (1 : ℝ)] with t hn ht hp
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (sublevelVol_nonneg _ _ _ _),
    abs_of_pos (laplaceScale_pos hp)] at hn ht
  exact ⟨(inv_mul_le_iff₀ hA).mpr hn, ht⟩

theorem power_mul_scale (m : ℝ) (ha : a < l) :
    Tendsto (fun t : ℝ => t ^ a * laplaceScale l m t) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_rpow_atTop (m - 1) (sub_pos.mpr ha)).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [laplaceScale, Real.rpow_neg ht.le, Real.rpow_sub ht]
  field_simp

theorem small_power_le (m : ℝ) (ha : l < a) :
    ∀ᶠ t : ℝ in atTop, t ^ (-a) ≤ laplaceScale l m t := by
  have ht := power_mul_scale (a := l) (l := a) (2 - m) ha
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (1 : ℝ)] with t hn ht'
  have hp := zero_lt_one.trans ht'
  have hq := Real.log_pos ht'
  rw [laplaceScale, show 2 - m - 1 = -(m - 1) by ring, Real.rpow_neg hq.le,
    ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)] at hn
  rw [laplaceScale, Real.rpow_neg hp.le l, le_inv_mul_iff₀ (by positivity)]
  exact hn.le

end Rati.SLT.Spike
