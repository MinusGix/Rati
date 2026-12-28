/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalSharp
import RatiSLTExamples.SignalPrior

/-!
# Uniform speed and signal priors in the nonzero regime
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open UnknownSpeed MeasureTheory ProbeRates Set Filter
open scoped Topology ENNReal

variable {a b c x t r : ℝ}

theorem uniform_band (hac : a < c) (u v : ℝ) :
    (uniformSpeed hac).real (Icc u v) = (c-a)⁻¹ * max (min v c - max u a) 0 := by
  rw [measureReal_def, uniformSpeed, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply' measurableSet_Icc, Icc_inter_Icc, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hac.le), ENNReal.toReal_ofReal']

theorem speed_envelope_uniform (hac : a < c) (ha : 0 ≤ a) (b : ℝ) :
    SpeedEnvelope (uniformSpeed hac) b 1 id := by
  have hp := sub_pos.mpr hac
  refine ⟨speed_nonneg hac ha, Eventually.of_forall fun _ => by simp,
    ⟨(c-a)⁻¹ * 2,by positivity,?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with r hr s hs
  have hr' : 0 < r := hr
  have hs' := zero_lt_one.trans_le hs
  rw [uniform_band, pow_one, id_eq, mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact max_le (by linarith only [min_le_left (b+s*r) c,le_max_left (b-s*r) a])
    (by positivity)

theorem speed_mass_uniform (hac : a < c) (ha : 0 ≤ a) (hl : a < b) (hu : b ≤ c) :
    SpeedMass (uniformSpeed hac) b 1 id := by
  have hp := sub_pos.mpr hac
  refine ⟨speed_envelope_uniform hac ha b,⟨_,inv_pos.mpr hp,?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hl))] with r hr
  rw [uniform_band, min_eq_left (by linarith [hr.1] : b - r ≤ c),
    max_eq_left (by linarith [hr.2] : a ≤ b - 2 * r)]
  exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring : r = b-r-(b-2*r)))
    (le_max_left _ _)) (by positivity)

theorem faster_mass_uniform (hac : a < c) (ha : 0 ≤ a) (hl : a ≤ b) (hu : b < c) :
    FasterMass (uniformSpeed hac) b 1 id := by
  have hp := sub_pos.mpr hac
  refine ⟨speed_envelope_uniform hac ha b,⟨_,inv_pos.mpr hp,?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hu))] with r hr
  rw [uniform_band, min_eq_left (by linarith [hr.2] : b + 2 * r ≤ c),
    max_eq_left (by linarith [hr.1] : a ≤ b + r)]
  exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring : r = b+2*r-(b+r)))
    (le_max_left _ _)) (by positivity)

abbrev interval := Icc (-1 : ℝ) 1

abbrev flat := (volume : Measure ℝ).restrict interval

theorem flat_mem : ∀ᵐ x ∂flat, |x| ≤ 1 :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ hw => abs_le.mpr hw

theorem flat_Icc (h : Icc a b ⊆ interval) : flat.real (Icc a b) = max (b-a) 0 := by
  rw [measureReal_def,flat,Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr h,
    ← measureReal_def,Real.volume_real_Icc]

theorem flat_ball_lower (ht : |t| ≤ 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    r ≤ flat.real (signalBall id t r) := by
  refine (segment_lower ht (Ioc_subset_Icc_self hr)).trans ?_
  have hh : volume.real (segment t r) = flat.real (segment t r) := by
    rw [measureReal_def,measureReal_def,flat,
      Measure.restrict_apply (show MeasurableSet (segment t r) from measurableSet_Icc),
      inter_eq_left.mpr (segment_sub t r)]
  rw [hh]
  exact measureReal_mono fun _ hw => segment_radius hw

theorem flat_ball_upper (t : ℝ) (hr : 0 < r) : flat.real (signalBall id t r) ≤ 2 * r := by
  have he : signalBall id t r ⊆ Icc (t-r) (t+r) := by
    intro y hy
    obtain ⟨hl,hu⟩ := abs_le.mp (show |y-t| ≤ r from hy)
    exact ⟨by linarith, by linarith⟩
  refine (measureReal_mono he).trans ?_
  rw [measureReal_def, flat, Measure.restrict_apply measurableSet_Icc]
  refine (ENNReal.toReal_mono (by simp [Real.volume_Icc]) (measure_mono inter_subset_left)).trans ?_
  rw [← measureReal_def,Real.volume_real_Icc]
  exact max_le (by linarith) (by positivity)

theorem direct_mass (hx : |x| ≤ 1) : SignalMass flat id x 0 := by
  refine ⟨measurable_id,flat_mem,⟨1,zero_lt_one,fun t ht r hr => ?_⟩,
    ⟨1,zero_lt_one,2,by norm_num,fun t r hr _ => ?_⟩⟩
  · simpa only [pow_zero,mul_one,one_mul] using flat_ball_lower (ht.trans hx) hr
  simpa only [pow_zero,mul_one] using flat_ball_upper t hr

end Rati.SLT.DiscountProbe.Ages.SpeedBand
