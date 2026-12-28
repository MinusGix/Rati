/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NormalSelection
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Large odds in the Gaussian selection curve

After cancellation of the normal density against the evidence, the
rescaled integrand tends to an indicator on [-1,1]. This yields the
same large-odds constant as the moving cutoff in the binary experiment.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open Rati.Learning Selection

variable {a x : ℝ}

def normalWidth (a : ℝ) := √(2 * Real.log a)

theorem normalWidth_pos (ha : 1 < a) : 0 < normalWidth a :=
  Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos ha))

theorem normalWidth_sq (ha : 1 < a) : normalWidth a ^ 2 = 2 * Real.log a :=
  Real.sq_sqrt (mul_pos zero_lt_two (Real.log_pos ha)).le

def normalWindow (a x : ℝ) := a / (a + normalEvidence (normalWidth a * x))

theorem normalWindow_eq (ha : 1 < a) (x : ℝ) :
    normalWindow a x = 1 / (1 + normalEvidence 0 * a ^ (x ^ 2 - 1)) := by
  have hp := zero_lt_one.trans ha
  have he : normalEvidence (normalWidth a * x) = normalEvidence 0 * a ^ (x ^ 2) := by
    unfold normalEvidence mass
    rw [zero_pow (by decide), zero_div, Real.exp_zero, mul_one, mul_pow, normalWidth_sq ha,
      Real.rpow_def_of_pos hp, show 2 * Real.log a * x ^ 2 / 2 = Real.log a * x ^ 2 by ring]
    ring
  rw [normalWindow, he, Real.rpow_sub hp, Real.rpow_one, ← mul_div_assoc,
    one_add_div hp.ne', div_div_eq_mul_div, one_mul]

theorem normalWindow_bound (ha : 1 < a) (hl : 1 ≤ Real.log a) (x : ℝ) :
    normalWindow a x ∈ Icc (0 : ℝ) (Real.exp 1 * Real.exp (-(x ^ 2))) := by
  have hp := zero_lt_one.trans ha
  have he := normalEvidence_pos 0
  have hq : 1 ≤ normalEvidence 0 := by
    unfold normalEvidence mass
    rw [zero_pow (by decide), zero_div, Real.exp_zero, mul_one]
    rw [le_div_iff₀ zero_lt_two, Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [Real.pi_gt_three]
  rw [normalWindow_eq ha, ← Real.exp_add]
  refine ⟨by positivity, ?_⟩
  rcases le_total (x ^ 2) 1 with hx | hx
  · exact (one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_right (by positivity))).trans (by
        rw [div_one, Real.one_le_exp_iff]; linarith)
  have hpow := Real.rpow_pos_of_pos hp (x ^ 2 - 1)
  refine (one_div_le_one_div_of_le hpow
    ((le_mul_of_one_le_left hpow.le hq).trans (le_add_of_nonneg_left zero_le_one))).trans ?_
  rw [Real.rpow_def_of_pos hp, one_div, ← Real.exp_neg, Real.exp_le_exp]
  linarith only [le_mul_of_one_le_left (sub_nonneg.mpr hx) hl]

theorem normalWindow_limit (hx : |x| ≠ 1) :
    Tendsto (fun a => normalWindow a x) atTop
      (𝓝 ((Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x)) := by
  have hh := normalEvidence_pos 0
  have hs := pow_lt_pow_iff_left₀ (abs_nonneg x) zero_le_one (by decide : 2 ≠ 0)
  rw [sq_abs, one_pow] at hs
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [indicator_of_mem (abs_le.mp hx.le)]
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr (hs.mpr hx))).const_mul (normalEvidence 0)
    rw [neg_sub, mul_zero] at h
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).div (h.const_add 1) (by norm_num)
    rw [add_zero, div_one] at ht
    exact ht.congr' ((eventually_gt_atTop 1).mono fun a ha => (normalWindow_eq ha x).symm)
  · rw [indicator_of_notMem (fun h => hx.not_ge (abs_le.mpr h))]
    have h := pow_lt_pow_left₀ hx zero_le_one (by decide : (2 : ℕ) ≠ 0)
    rw [one_pow, sq_abs] at h
    have ht := tendsto_atTop_add_const_left _ 1
      ((tendsto_rpow_atTop (sub_pos.mpr h)).const_mul_atTop hh)
    exact (tendsto_const_nhds.div_atTop ht).congr'
      ((eventually_gt_atTop 1).mono fun a ha => (normalWindow_eq ha x).symm)

theorem normalWindow_moment (k : ℕ) :
    Tendsto (fun a => ∫ x : ℝ, x ^ k * normalWindow a x) atTop
      (𝓝 (((1 : ℝ) - (-1) ^ (k + 1)) / (k + 1))) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq zero_lt_one
    (show (-1 : ℝ) < k by linarith [Nat.cast_nonneg (α := ℝ) k])
  simp only [Real.rpow_natCast, neg_one_mul] at hi
  have he : (∫ x, (Icc (-1 : ℝ) 1).indicator (fun t => t ^ k) x) =
      (1 - (-1) ^ (k + 1)) / (k + 1) := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow, one_pow]
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hi.norm.const_mul (Real.exp 1)) ?_
  · filter_upwards with a
    have hm := normalEvidence_continuous.measurable
    unfold normalWindow
    fun_prop
  · filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with a ha hl
    filter_upwards with x
    obtain ⟨hx, hx'⟩ := normalWindow_bound ha hl x
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hx, Real.norm_eq_abs (Real.exp _),
      Real.abs_exp, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)
  · filter_upwards [Measure.ae_ne volume (1 : ℝ), Measure.ae_ne volume (-1 : ℝ)]
      with x hx hx'
    have hn : |x| ≠ 1 := fun eq => (not_or.mpr ⟨hx, hx'⟩)
      (abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp eq)
    convert (normalWindow_limit hn).const_mul (x ^ k) using 2
    by_cases h : x ∈ Icc (-1 : ℝ) 1 <;> simp [h]

theorem normal_scaled_moment (ha : 1 < a) (k : ℕ) :
    (∫ z : ℝ, z ^ k * share a (normalEvidence z) ∂gaussianReal 0 1) =
      normalWidth a ^ (k + 1) / (2 * a) * ∫ x : ℝ, x ^ k * normalWindow a x := by
  let f := fun z => gaussianPDFReal 0 1 z * (z ^ k * share a (normalEvidence z))
  have hw := normalWidth_pos ha
  have hp := zero_lt_one.trans ha
  have he (x : ℝ) :
      f (normalWidth a * x) =
        normalWidth a ^ k / (2 * a) * (x ^ k * normalWindow a x) := by
    unfold f normalWindow share
    rw [mul_pow]
    have hh := normalEvidence_cancel (normalWidth a * x)
    have hn := normalEvidence_pos (normalWidth a * x)
    field_simp
    linear_combination (2 * x ^ k) * hh
  have hi := Measure.integral_comp_mul_left f (normalWidth a)
  simp_rw [he, integral_const_mul] at hi
  rw [abs_of_pos (inv_pos.mpr hw), smul_eq_mul, ← div_eq_inv_mul, eq_div_iff hw.ne'] at hi
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change (∫ z, f z) = _
  rw [← hi, pow_succ]
  ring

theorem normalWindow_mass :
    Tendsto (fun a => ∫ x, normalWindow a x) atTop (𝓝 2) := by
  have h := normalWindow_moment 0
  norm_num at h
  exact h

theorem normalWindow_second :
    Tendsto (fun a => ∫ x : ℝ, x ^ 2 * normalWindow a x) atTop (𝓝 (2 / 3)) := by
  have h := normalWindow_moment 2
  norm_num at h ⊢
  exact h

theorem normalSelected_eq (ha : 1 < a) :
    normalSelected a / Real.log a = 1 / Real.log a +
      2 * ((∫ x : ℝ, x ^ 2 * normalWindow a x) / ∫ x, normalWindow a x) := by
  have hw := normalWidth_pos ha
  have hp := zero_lt_one.trans ha
  have hq := Real.log_pos ha
  have hi : Integrable (fun z => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have h := Selection.weight normalEvidence_continuous.measurable normalEvidence_pos hi hp.le
  have he : (∫ z : ℝ, share a (normalEvidence z) ∂gaussianReal 0 1) =
      normalWidth a / (2 * a) * ∫ x, normalWindow a x := by
    simpa only [zero_add, pow_one, pow_zero, one_mul] using normal_scaled_moment ha 0
  simp only [normalSelected, mean, weightedMean, normalRisk, add_mul, one_mul]
  rw [integral_add h.weight h.report, add_div, div_self h.pos.ne', he,
    normal_scaled_moment ha 2, add_div, pow_succ, normalWidth_sq ha]
  congr 1
  field_simp

theorem normalSelected_large :
    Tendsto (fun a => normalSelected a / Real.log a) atTop (𝓝 (2 / 3)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop
  have ht := h.add ((normalWindow_second.div normalWindow_mass
    (by norm_num)).const_mul 2)
  rw [zero_add, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
  exact ht.congr' ((eventually_gt_atTop 1).mono fun _ ha => (normalSelected_eq ha).symm)

end Rati.SLT.DiscountProbe.Local
