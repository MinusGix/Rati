/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedExponents
import RatiSLT.InverseLaplace
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A thin prior reaching the critical speed

Draw U with density exp(1-u) on u > 1 and set α = (1-1/U)/2.
This puts positive probability within every distance of the critical
speed. The corresponding sublevel mass is exponentially small in the
reciprocal distance.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed.Thin

open MeasureTheory Filter Set InverseLaplace
open scoped Topology ENNReal

def base : Measure ℝ := (volume.restrict (Ioi (1 : ℝ))).withDensity
  (fun u => ENNReal.ofReal (Real.exp (1 - u)))

def speed (u : ℝ) := 1 / 2 - 1 / (2 * u)

def prior := base.map speed

theorem measurable_speed : Measurable speed := by unfold speed; fun_prop

private theorem density_integral (v : ℝ) :
    (∫⁻ u in Ioi v, ENNReal.ofReal (Real.exp (1 - u))) = ENNReal.ofReal (Real.exp (1 - v)) := by
  have hi : IntegrableOn (fun u => Real.exp (1 - u)) (Ioi v) := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    exact (integrableOn_exp_neg_Ioi v).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  simp_rw [sub_eq_add_neg, Real.exp_add, integral_const_mul, integral_exp_neg_Ioi]

instance : IsProbabilityMeasure base := by
  constructor
  rw [base, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, density_integral,
    sub_self, Real.exp_zero, ENNReal.ofReal_one]

instance : IsProbabilityMeasure prior :=
  (Measure.isProbabilityMeasure_map_iff measurable_speed.aemeasurable).mpr inferInstance

theorem speed_mem {u : ℝ} (hu : 1 < u) : speed u ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hp := zero_lt_one.trans hu
  unfold speed
  exact ⟨sub_pos.mpr (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith),
    sub_lt_self _ (by positivity)⟩

theorem prior_mem : ∀ᵐ α ∂prior, α ∈ Ioo (0 : ℝ) (1 / 2) := by
  apply (ae_map_iff (μ := base) (p := fun α => α ∈ Ioo (0 : ℝ) (1 / 2))
    measurable_speed.aemeasurable measurableSet_Ioo).mpr
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => speed_mem hu)

theorem prior_nonneg : ∀ᵐ α ∂prior, 0 ≤ α := prior_mem.mono fun _ h => h.1.le

theorem prior_ac : prior ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs' => ?_
  rw [prior, Measure.map_apply measurable_speed hs]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurable_speed hs)]
  let f := fun x : ℝ => 1 / (1 - 2 * x)
  have hd : DifferentiableOn ℝ f (s ∩ Iio (1 / 2)) := by
    intro x hx
    have : x < 1 / 2 := hx.2
    unfold f
    have hd : DifferentiableAt ℝ (fun y : ℝ => 1 - 2 * y) x := by fun_prop
    exact ((differentiableAt_const (1 : ℝ)).div hd
      (show 1 - 2 * x ≠ 0 by linarith)).differentiableWithinAt
  have hz := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (measure_mono_null inter_subset_left hs')
  refine measure_mono_null ?_ hz
  intro u hu
  refine ⟨speed u, ⟨hu.1, (speed_mem hu.2).2⟩, ?_⟩
  have hp := zero_lt_one.trans (show 1 < u from hu.2)
  unfold f speed
  rw [show 1 - 2 * (1 / 2 - 1 / (2 * u)) = u⁻¹ by field_simp; ring]
  simp

theorem prior_tail {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 2) :
    prior (Ioi (1 / 2 - ε)) = ENNReal.ofReal (Real.exp (1 - 1 / (2 * ε))) := by
  have hs : speed ⁻¹' Ioi (1 / 2 - ε) ∩ Ioi 1 = Ioi (1 / (2 * ε)) := by
    ext u
    change 1 / 2 - ε < speed u ∧ 1 < u ↔ 1 / (2 * ε) < u
    have h (hu : 1 < u) : 1 / 2 - ε < speed u ↔ 1 / (2 * ε) < u := by
      have hp := zero_lt_one.trans hu
      rw [speed, sub_lt_sub_iff_left, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      ring_nf
    have hl : 1 ≤ 1 / (2 * ε) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨fun hu => (h hu.2).mp hu.1, fun hu => ⟨(h (hl.trans_lt hu)).mpr hu, hl.trans_lt hu⟩⟩
  rw [prior, Measure.map_apply measurable_speed measurableSet_Ioi, base,
    withDensity_apply _ (measurable_speed measurableSet_Ioi),
    Measure.restrict_restrict (measurable_speed measurableSet_Ioi), hs, density_integral]

def center (k n : ℕ) := Real.sqrt (k * Real.log n / 2)

theorem moment_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    moment prior k n = transform (center k n) := by
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [moment, prior, integral_map (f := fun α => width n α ^ k) measurable_speed.aemeasurable
    ((width_continuous hn).pow k).aestronglyMeasurable, base,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), transform]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hs := speed_mem hu
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, width_strong hs.2.le,
    ← Real.rpow_mul_natCast (by positivity), Real.rpow_def_of_pos (zero_lt_one.trans_le hp),
    ← Real.exp_add, center, Real.sq_sqrt (by have := Real.log_nonneg hp; positivity), speed]
  congr 1
  ring

end Rati.SLT.DiscountProbe.UnknownSpeed.Thin
