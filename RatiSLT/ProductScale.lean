/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductModel

/-!
# Comparing direct and product evidence at one scale

The extra amplitude contributes an integral over its absolute value.
Above a cutoff δ the integral is at most -log δ times the direct
evidence. Its shortfall is bounded by the direct second moment times
1/(2δ²). Below the cutoff we can use a local bound on the likelihood.
-/

noncomputable section
namespace Rati.SLT.ProductModel

open MeasureTheory Set ScaleIdentity Filter

variable {F : ℝ → ℝ} {t δ : ℝ}

theorem slice_even (F : ℝ → ℝ) (t : ℝ) : slice F (-t) = slice F t := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun x => F (t*x))
  simp only [mul_neg, neg_neg] at h
  simp only [slice, neg_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact h

theorem latent_eq (hF : Continuous F) :
    latent F 1 = (∫ t in (0 : ℝ)..1, slice F t) / 2 := by
  have hi := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (slice F)
  simp only [slice_even, neg_zero] at hi
  have hc := continuous_slice hF
  simp only [latent, Pi.one_apply, one_mul, unitInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1), ← hi]
  ring

theorem slice_eq (F : ℝ → ℝ) (ht : 0 ≤ t) :
    t * slice F t = ∫ x in Icc (-t) t, F x := by
  rw [slice, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (neg_le_self ht),
    intervalIntegral.mul_integral_comp_mul_left, mul_neg_one, mul_one]

theorem slice_upper (hF : Continuous F) (hf : ∀ x, 0 ≤ F x) (ht : 0 < t) (ht' : t ≤ 1) :
    slice F t ≤ (∫ x in unitInterval, F x) * t⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ ht, mul_comm, slice_eq F ht.le]
  exact setIntegral_mono_set hF.integrableOn_Icc (Eventually.of_forall hf)
    (Eventually.of_forall (Icc_subset_Icc (neg_le_neg ht') ht'))

theorem slice_lower (hF : Continuous F) (hf : ∀ x, 0 ≤ F x) (ht : 0 < t) (ht' : t ≤ 1) :
    (∫ x in unitInterval, F x) * t⁻¹ -
      (∫ x in unitInterval, x ^ 2 * F x) * t⁻¹ ^ 3 ≤ slice F t := by
  let T := Icc (-t) t
  have hs : Icc (-t) t ⊆ unitInterval := Icc_subset_Icc (neg_le_neg ht') ht'
  have hi : IntegrableOn (fun x => x ^ 2 * F x) unitInterval :=
    (show Continuous (fun x => x ^ 2 * F x) by fun_prop).integrableOn_Icc
  have hl : (∫ x in unitInterval, F x) -
      (t ^ 2)⁻¹ * (∫ x in unitInterval, x ^ 2 * F x) ≤ t * slice F t := by
    rw [slice_eq F ht.le, ← integral_const_mul, ← integral_sub hF.integrableOn_Icc
      (hi.const_mul _), ← Set.inter_eq_right.mpr hs, ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_mono_on (hF.integrableOn_Icc.sub (hi.const_mul _))
      (hF.integrableOn_Icc.indicator measurableSet_Icc) measurableSet_Icc fun x _ => ?_
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx]
      exact sub_le_self _ (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hf _)))
    rw [Set.indicator_of_notMem hx, sub_nonpos, le_inv_mul_iff₀ (by positivity)]
    have he : t ≤ |x| := (lt_of_not_ge fun h => hx (abs_le.mp h)).le
    simpa only [sq_abs] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.le he 2) (hf x)
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ ht).mpr (hl.trans_eq (mul_comm _ _)))
  field_simp

private theorem inv_integrable (hd : 0 < δ) (hd' : δ ≤ 1) :
    IntervalIntegrable (fun t => t⁻¹) volume δ 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hd']
  exact (continuousOn_id (s := Icc δ 1)).inv₀ (fun _ ht => (hd.trans_le ht.1).ne')

private theorem inv_cube_integral (hd : 0 < δ) (hd' : δ ≤ 1) :
    (∫ t in δ..1, t⁻¹ ^ 3) = ((δ ^ 2)⁻¹ - 1) / 2 := by
  have hc : ContinuousOn (fun t => t⁻¹ ^ 3) (uIcc δ 1) := by
    rw [uIcc_of_le hd']
    exact ((continuousOn_id (s := Icc δ 1)).inv₀ (fun _ ht => (hd.trans_le ht.1).ne')).pow 3
  have he (x) (hx : x ∈ uIcc δ 1) :
      HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹ / 2) (x⁻¹ ^ 3) x := by
    rw [uIcc_of_le hd'] at hx
    have hp := hd.trans_le hx.1
    convert! (((((hasDerivAt_id' x).pow 2).inv (pow_ne_zero 2 hp.ne')).neg).div_const 2) using 1
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hc.intervalIntegrable]
  ring_nf

theorem evidence_lower (hF : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    -Real.log δ * direct F 1 - (δ ^ 2)⁻¹ / 2 * direct F (fun x => x ^ 2) ≤ latent F 1 := by
  have hc := continuous_slice hF
  have hi := inv_integrable hd hd'
  have hj : IntervalIntegrable (fun x => x⁻¹ ^ 3) volume δ 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd']
    exact ((continuousOn_id (s := Icc δ 1)).inv₀ (fun _ ht => (hd.trans_le ht.1).ne')).pow 3
  have h := intervalIntegral.integral_mono_on hd'
    ((hi.const_mul _).sub (hj.const_mul _)) (hc.intervalIntegrable _ _)
    (fun t ht => slice_lower hF hf (hd.trans_le ht.1) ht.2)
  rw [intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv (by simp [uIcc_of_le hd', hd.not_ge]), one_div, Real.log_inv,
    inv_cube_integral hd hd'] at h
  have hm : 0 ≤ ∫ x in unitInterval, x ^ 2 * F x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf x)
  have hn : 0 ≤ ∫ t in (0 : ℝ)..δ, slice F t :=
    intervalIntegral.integral_nonneg hd.le (fun t _ => integral_nonneg fun _ => hf _)
  rw [latent_eq hF, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ 1)]
  simp only [direct, Pi.one_apply, one_mul]
  linarith only [h, hm, hn]

/-- Isolate the contribution from the short interval of amplitudes. -/
theorem evidence_split_upper (hF : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    latent F 1 ≤ -Real.log δ * direct F 1 + (∫ t in (0 : ℝ)..δ, slice F t) / 2 := by
  have hc := continuous_slice hF
  have hi := inv_integrable hd hd'
  have h := intervalIntegral.integral_mono_on hd' (hc.intervalIntegrable _ _) (hi.const_mul _)
    (fun t ht => slice_upper hF hf (hd.trans_le ht.1) ht.2)
  rw [intervalIntegral.integral_const_mul, integral_inv (by simp [uIcc_of_le hd', hd.not_ge]),
    one_div, Real.log_inv] at h
  rw [latent_eq hF, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ 1)]
  simp only [direct, Pi.one_apply, one_mul]
  linarith only [h]

theorem evidence_upper (hF : Continuous F) (hf : ∀ x, 0 ≤ F x)
    (hd : 0 < δ) (hd' : δ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hnear : ∀ t ∈ Icc 0 δ, slice F t ≤ C * slice F δ) :
    latent F 1 ≤ (-Real.log δ + C) * direct F 1 := by
  have hc := continuous_slice hF
  have h := evidence_split_upper hF hf hd hd'
  have hn := intervalIntegral.integral_mono_on (μ := volume) hd.le (hc.intervalIntegrable _ _)
    (intervalIntegrable_const) hnear
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hn
  have hu := slice_upper hF hf hd hd'
  rw [← div_eq_mul_inv, le_div_iff₀ hd] at hu
  simp only [direct, Pi.one_apply, one_mul] at h ⊢
  linarith only [h, hn, mul_le_mul_of_nonneg_left hu hC]

end Rati.SLT.ProductModel
