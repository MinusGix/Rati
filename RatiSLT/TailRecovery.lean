/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExcessRatio
import RatiSLT.ReciprocalTails

/-! # Removing the common scale

The proportionality recovered from the upper cost applies to the
whole law of positive magnitudes. Conversely it preserves both
endpoint costs and every intermediate rank response.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

/-- Agreement of the magnitude measures up to scale away from the origin. -/
def SamePositiveLaw (μ ν : Measure ℝ) : Prop :=
  ∃ k > (0 : ℝ), magnitudeTail μ 0 = ENNReal.ofReal k • magnitudeTail ν 0

theorem magnitudeTail_atom (μ : Measure ℝ) (hr : 0 < r) :
    magnitudeTail μ 0 {r} = μ (unitInterval ∩ edge r) := by
  rw [magnitudeTail, Measure.restrict_apply (measurableSet_singleton r),
    singleton_inter_of_mem (show r ∈ Ioi (0 : ℝ) from hr),
    magnitudeLaw_apply _ (measurableSet_singleton r), inter_comm]
  rfl

theorem magnitudeTail_lt (hm : μ unitInterval ≠ 0) :
    r < priorRadius μ ↔ magnitudeTail μ r univ ≠ 0 := by
  rw [magnitudeTail_total, lt_priorRadius hm]

namespace SamePositiveLaw
variable (h : SamePositiveLaw μ ν)
include h

theorem radius (hm : μ unitInterval ≠ 0) (hn : ν unitInterval ≠ 0) :
    priorRadius μ = priorRadius ν := by
  obtain ⟨k, hk, hh⟩ := h
  have he (r : ℝ) (hr : 0 ≤ r) : r < priorRadius μ ↔ r < priorRadius ν := by
    rw [magnitudeTail_lt hm, magnitudeTail_lt hn, magnitudeTail_scale hr hh, smul_apply,
      smul_eq_mul, ne_eq, mul_eq_zero, or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hk)]
  exact le_antisymm (le_of_not_gt fun ha => ((he _ (priorRadius_mem hn).1).mp ha).false)
    (le_of_not_gt fun ha => ((he _ (priorRadius_mem hm).1).mpr ha).false)

theorem costs (hr : 0 < r) (p : ℝ) : cost μ r p = cost ν r p := by
  obtain ⟨k, hk, hh⟩ := h
  have he : edgeMass μ r = k * edgeMass ν r := by
    rw [edgeMass_eq, edgeMass_eq, measureReal_def, measureReal_def,
      ← magnitudeTail_atom μ hr, ← magnitudeTail_atom ν hr, hh, smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le, mul_div_assoc]
  rw [cost, cost, report, report, edge_square, edge_square, he,
    outerValue_integral, outerValue_integral, outerMass_integral, outerMass_integral,
    magnitudeTail_scale hr.le hh, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hk.le, smul_eq_mul, smul_eq_mul]
  symm
  rw [← mul_div_mul_left _ _ hk.ne']
  congr 1 <;> ring

end SamePositiveLaw

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem sameLaw_of_upper (hm : μ unitInterval ≠ 0) (hn : ν unitInterval ≠ 0)
    (hR : priorRadius μ = priorRadius ν)
    (he : ∀ x ∈ Ioo (0 : ℝ) (priorRadius μ), cost μ x 0 = cost ν x 0) :
    SamePositiveLaw μ ν := by
  obtain ⟨k, hk, hh⟩ := outer_proportional hm hn hR he
  exact ⟨k, hk, magnitude_of_outer hk.le hh⟩

end Rati.SLT.ProductModel.Edge
