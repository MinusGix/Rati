/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RightReports

/-! # A signed report gives an ordinary tail probability

The reward cancels the reciprocal weight except for its sign.
Thus the numerator is positive-side mass minus negative-side mass.
With the total tail mass known this recovers both sides separately.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c p q ε : ℝ}
variable {g : ℝ → ℝ}

theorem reward_bound (μ : Measure ℝ) : ∀ᵐ x ∂μ.restrict unitInterval, |id x| ≤ 1 :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ hx => abs_le.mpr hx

theorem signed_balance (hr : 0 < r) (x : ℝ) :
    x * outerWeight r x + (outside r).indicator (1 : ℝ → ℝ) x =
      2 * (Ioi r).indicator (1 : ℝ → ℝ) x := by
  by_cases hx : x ∈ outside r
  · have hi : r < |x| := hx
    have hn := abs_pos.mp (hr.trans hi)
    rw [outerWeight, indicator_of_mem hx, indicator_of_mem hx, reciprocalWeight, Pi.one_apply]
    rcases lt_or_gt_of_ne hn with hm | hm
    · rw [abs_of_neg hm, inv_neg, mul_neg, mul_inv_cancel₀ hn, neg_add_cancel,
        indicator_of_notMem (show x ∉ Ioi r from (hm.trans hr).not_gt), mul_zero]
    rw [abs_of_pos hm] at hi
    rw [abs_of_pos hm, mul_inv_cancel₀ hn, indicator_of_mem (show x ∈ Ioi r from hi),
      Pi.one_apply, mul_one, one_add_one_eq_two]
  have hy : x ∉ Ioi r := fun hf => hx (show r < |x| from lt_of_lt_of_le hf (le_abs_self _))
  rw [outerWeight, indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hy,
    mul_zero, mul_zero, zero_add]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem signed_outer (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    outerValue μ r id + (magnitudeTail μ r).real univ =
      2 * (μ.restrict unitInterval).real (Ioi r) := by
  have hi := outer_integrable μ hr
  have hh : ∀ᵐ x ∂μ.restrict unitInterval, ‖id x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using reward_bound μ
  have hj := hi.bdd_mul (by fun_prop) hh
  have he : (∫ x in unitInterval, id x * outerWeight r x +
      (outside r).indicator (1 : ℝ → ℝ) x ∂μ) =
      ∫ x in unitInterval, 2 * (Ioi r).indicator (1 : ℝ → ℝ) x ∂μ :=
    integral_congr_ae (ae_of_all _ (signed_balance hr))
  have hk : Integrable (1 : ℝ → ℝ) (μ.restrict unitInterval) := integrable_const _
  rw [integral_add hj (hk.indicator (outside_measurable r)), integral_indicator
    (outside_measurable r), integral_const_mul, integral_indicator measurableSet_Ioi] at he
  simpa only [outerValue, setIntegral_const, Pi.one_def, smul_eq_mul, mul_one, measureReal_def,
    magnitudeTail_total, Measure.restrict_apply (outside_measurable r)] using he

theorem positive_reward_tail (hr : 0 < r) (ho : 0 < outerMass μ r)
    (hm : magnitudeLaw μ = magnitudeLaw ν) (hs : report μ r id 0 = report ν r id 0) :
    μ.restrict unitInterval (Ioi r) = ν.restrict unitInterval (Ioi r) := by
  have hh : magnitudeTail μ r = magnitudeTail ν r := by rw [magnitudeTail, magnitudeTail, hm]
  have hv : outerMass ν r = outerMass μ r := by
    rw [outerMass_integral, outerMass_integral, hh]
  rw [report_zero, report_zero, hv, div_left_inj₀ ho.ne'] at hs
  have he := signed_outer μ hr
  rw [hs, hh, signed_outer ν hr] at he
  have hc := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hc.symm

end Rati.SLT.ProductModel.Edge
