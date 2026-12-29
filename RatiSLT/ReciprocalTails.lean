/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MagnitudeLaw

/-! # Recovering a magnitude law from its reciprocal tails

At each strictly positive cutoff the weighted measure is finite.
Its open tails determine the measure. Multiplying by the magnitude
then removes the reciprocal weighting exactly.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

def reciprocalTail (μ : Measure ℝ) (r : ℝ) :=
  (magnitudeTail μ r).withDensity (fun x => ENNReal.ofReal x⁻¹)

theorem reciprocalTail_cancel (μ : Measure ℝ) (hr : 0 ≤ r) :
    (reciprocalTail μ r).withDensity ENNReal.ofReal = magnitudeTail μ r := by
  unfold reciprocalTail
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  have he :
      ((fun x : ℝ => ENNReal.ofReal x⁻¹) * ENNReal.ofReal) =ᵐ[magnitudeTail μ r] 1 := by
    filter_upwards [magnitudeTail_pos μ hr] with x hx
    rw [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le),
      inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]
  rw [withDensity_congr_ae he, withDensity_one]

theorem tail_ext [IsFiniteMeasure μ] (hh : ∀ x : ℝ, μ (Ioi x) = ν (Ioi x)) : μ = ν := by
  refine Measure.ext_of_Ioc μ ν fun a b hab => ?_
  rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi
    (measure_ne_top μ _), measure_sdiff (Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi
    (show ν (Ioi b) ≠ ∞ by rw [← hh]; finiteness), hh, hh]

variable [IsFiniteMeasure μ]

theorem magnitude_inverse (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    Integrable (fun x => x⁻¹) (magnitudeTail μ r) := by
  refine (integrable_const r⁻¹).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := magnitudeLaw μ) (measurableSet_Ioi (a := r))] with x hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hr.trans hx).le)]
  exact inv_anti₀ hr (le_of_lt hx)

theorem reciprocalTail_finite (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    IsFiniteMeasure (reciprocalTail μ r) :=
  isFiniteMeasure_withDensity_ofReal (magnitude_inverse μ hr).2

theorem reciprocalTail_apply (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) (s : ℝ) :
    reciprocalTail μ r (Ioi s) = ENNReal.ofReal (outerMass μ (max s r)) := by
  have hs := hr.trans_le (le_max_right s r)
  rw [reciprocalTail, withDensity_apply _ measurableSet_Ioi, magnitudeTail_restrict,
    outerMass_integral, ofReal_integral_eq_lintegral_ofReal (magnitude_inverse μ hs)]
  filter_upwards [magnitudeTail_pos μ hs.le] with x hx
  exact inv_nonneg.mpr hx.le

variable [IsFiniteMeasure ν] (hk : 0 ≤ k)
  (he : ∀ x > (0 : ℝ), outerMass μ x = k * outerMass ν x)
include hk he

theorem reciprocalTail_scale (hr : 0 < r) :
    reciprocalTail μ r = ENNReal.ofReal k • reciprocalTail ν r := by
  let := reciprocalTail_finite μ hr
  refine tail_ext fun s => ?_
  rw [smul_apply, smul_eq_mul, reciprocalTail_apply μ hr,
    reciprocalTail_apply ν hr, he _ (hr.trans_le (le_max_right _ _)),
    ENNReal.ofReal_mul hk]

theorem magnitude_of_outer :
    magnitudeTail μ 0 = ENNReal.ofReal k • magnitudeTail ν 0 := by
  refine magnitudeTail_zero fun r hr => ?_
  rw [← reciprocalTail_cancel μ hr.le, reciprocalTail_scale hk he hr,
    withDensity_smul_measure, reciprocalTail_cancel ν hr.le]

end Rati.SLT.ProductModel.Edge
