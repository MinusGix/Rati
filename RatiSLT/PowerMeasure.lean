/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AbsolutePower

/-! # Real power priors including integrable singularities

The measure is unnormalized and supported on the reward interval.
The inverse moment diverges at the uniform prior and for every
negative exponent in the integrable range.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {a b : ℝ}

def powerMeasure (a : ℝ) : Measure ℝ :=
  weightedPrior (volume.restrict unitInterval) (absPower a)

theorem powerMeasure_restrict (a : ℝ) :
    (powerMeasure a).restrict unitInterval = powerMeasure a := by
  rw [powerMeasure, weightedPrior, restrict_withDensity measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_self]

theorem powerMeasure_null (a : ℝ) : powerMeasure a {0} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton _)

theorem powerMeasure_integral (a : ℝ) (g : ℝ → ℝ) :
    (∫ x in unitInterval, g x ∂powerMeasure a) = ∫ x in unitInterval, absPower a x * g x := by
  rw [powerMeasure_restrict, powerMeasure, weightedPrior,
    integral_withDensity_eq_integral_toReal_smul (absPower_measurable a).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (absPower_nonneg a _), smul_eq_mul]

theorem powerMeasure_integrable (a : ℝ) (g : ℝ → ℝ) :
    IntegrableOn g unitInterval (powerMeasure a) ↔
      IntegrableOn (fun x => absPower a x * g x) unitInterval := by
  rw [IntegrableOn, powerMeasure_restrict, powerMeasure, weightedPrior,
    integrable_withDensity_iff_integrable_smul' (absPower_measurable a).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (absPower_nonneg a _), smul_eq_mul, IntegrableOn]

theorem powerMeasure_finite (ha : -1 < a) : IsFiniteMeasure (powerMeasure a) := by
  apply (integrable_const_iff_isFiniteMeasure one_ne_zero (β := ℝ)).mp
  have he := powerMeasure_integrable a (fun _ => 1)
  simpa only [IntegrableOn, powerMeasure_restrict, mul_one] using he.mpr
    (by simpa only [mul_one] using absPower_integrable.mpr ha)

theorem powerMeasure_support (a : ℝ) : (0 : ℝ) ∈ (powerMeasure a).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp (inter_mem hU
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))
  have hb : Ioo (0 : ℝ) r ⊆ U ∩ unitInterval := by
    intro x hx
    apply he
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1] using hx.2
  refine lt_of_lt_of_le ?_ (measure_mono (μ := powerMeasure a) (hb.trans inter_subset_left))
  rw [powerMeasure, weightedPrior, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left
      (hb.trans inter_subset_right)]
  rw [pos_iff_ne_zero, ne_eq, lintegral_eq_zero_iff (absPower_measurable a).ennreal_ofReal]
  intro hn
  have hp : (volume.restrict (Ioo (0 : ℝ) r)) ≠ 0 := by
    simp [Measure.restrict_eq_zero, hr]
  have := NeZero.mk hp
  obtain ⟨x, hx, he'⟩ := ((ae_restrict_mem measurableSet_Ioo).and hn).exists
  exact (ENNReal.ofReal_pos.mpr (absPower_pos a hx.1.ne')).ne' he'

theorem powerMeasure_mass (a : ℝ) : powerMeasure a unitInterval ≠ 0 :=
  ((Measure.mem_support_iff_forall _).mp (powerMeasure_support a) _
    (Icc_mem_nhds (by norm_num) zero_lt_one)).ne'

theorem powerMeasure_moment (ha : -1 < a + b) :
    (∫ x in unitInterval, absPower b x ∂powerMeasure a) = 2 / (a + b + 1) := by
  rw [powerMeasure_integral, ← absPower_integral ha]
  refine integral_congr_ae ?_
  filter_upwards [ae_reward_ne.mpr (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))]
    with x hx using (absPower_add a b hx).symm

theorem powerMeasure_ae_shift (a : ℝ) :
    (fun x => absPower a x * reciprocalWeight x) =ᵐ[volume.restrict unitInterval]
      absPower (a - 1) := by
  filter_upwards [ae_reward_ne.mpr (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))]
    with x hx
  rw [sub_eq_add_neg, absPower_add _ _ hx, absPower_neg_one]

theorem powerMeasure_criterion :
    inverseMass (powerMeasure a) ≠ ∞ ↔ 0 < a := by
  rw [inverseMass_finite, and_iff_right (powerMeasure_null a), powerMeasure_integrable,
    IntegrableOn, integrable_congr (powerMeasure_ae_shift a), ← IntegrableOn, absPower_integrable]
  constructor <;> intro h <;> linarith only [h]

theorem powerMeasure_inverse (ha : 0 < a) :
    (inverseMass (powerMeasure a)).toReal = 2 / a := by
  rw [inverseMass_real (powerMeasure_criterion.mpr ha)]
  simpa only [absPower_neg_one, neg_add_cancel_right, add_neg_cancel_right] using
    (powerMeasure_moment (a := a) (b := -1) (by linarith))

end Rati.SLT.ProductModel
