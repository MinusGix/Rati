/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExcessDerivative

/-! # A common cost curve fixes all reciprocal tail ratios

Equality of upper costs means equality of right logarithmic
derivatives of the positive excesses. Their ratio is continuous
even across atoms and its right derivative vanishes everywhere.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem excess_ratio_right (hr : 0 < r) (hm : 0 < outerMass μ r) (hn : 0 < outerMass ν r)
    (he : cost μ r 0 = cost ν r 0) :
    HasDerivWithinAt (fun x => excess μ x / excess ν x) 0 (Ici r) r := by
  have hd := (excess_right μ hr).fun_div (excess_right ν hr) (excess_pos hr hn).ne'
  have hz : (-(2 * r) * outerMass μ r) * excess ν r -
      excess μ r * (-(2 * r) * outerMass ν r) = 0 := by
    rw [excess_cost hr hm, excess_cost hr hn, he]
    ring
  rwa [hz, zero_div] at hd

variable (hm : μ unitInterval ≠ 0) (hn : ν unitInterval ≠ 0)
  (hR : priorRadius μ = priorRadius ν)
  (he : ∀ x ∈ Ioo (0 : ℝ) (priorRadius μ), cost μ x 0 = cost ν x 0)
include hm hn hR he

theorem excess_ratio (hr : 0 < r) (hrs : r ≤ s) (hs : s < priorRadius μ) :
    excess μ s / excess ν s = excess μ r / excess ν r := by
  have hl (x) (hx : x ∈ Icc r s) : x ∈ Ioo (0 : ℝ) (priorRadius μ) :=
    ⟨hr.trans_le hx.1, hx.2.trans_lt hs⟩
  have ha (x) (hx : x ∈ Icc r s) : 0 < outerMass ν x :=
    (outer_radius_iff hn (hl x hx).1).mpr ((hl x hx).2.trans_eq hR)
  have hc : ContinuousOn (fun x => excess μ x / excess ν x) (Icc r s) :=
    (excess_continuous μ).continuousOn.div (excess_continuous ν).continuousOn
      fun x hx => (excess_pos (hl x hx).1 (ha x hx)).ne'
  refine constant_of_has_deriv_right_zero hc ?_ s (right_mem_Icc.mpr hrs)
  intro x hx
  have hi := Ico_subset_Icc_self hx
  obtain ⟨hp, hq⟩ := hl x hi
  exact excess_ratio_right hp ((outer_radius_iff hm hp).mpr hq) (ha x hi) (he x ⟨hp, hq⟩)

/-- The same positive scale factor applies at every positive cutoff. -/
theorem outer_proportional :
    ∃ k > (0 : ℝ), ∀ r > (0 : ℝ), outerMass μ r = k * outerMass ν r := by
  have hz (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ρ unitInterval ≠ 0)
      {x : ℝ} (hx : 0 < x) (hl : priorRadius ρ ≤ x) : outerMass ρ x = 0 :=
    le_antisymm (le_of_not_gt fun ho => hl.not_gt ((outer_radius_iff hρ hx).mp ho))
      (outerMass_nonneg _ _)
  by_cases hp : 0 < priorRadius μ
  · obtain ⟨a, ha, hb⟩ := exists_between hp
    have h₁ := (outer_radius_iff hm ha).mpr hb
    have h₂ := (outer_radius_iff hn ha).mpr (hb.trans_eq hR)
    refine ⟨_, div_pos (excess_pos ha h₁) (excess_pos ha h₂), fun r hr => ?_⟩
    by_cases ht : r < priorRadius μ
    · have hc : excess μ r / excess ν r = excess μ a / excess ν a := by
        rcases le_total a r with hh | hh
        · exact excess_ratio hm hn hR he ha hh ht
        exact (excess_ratio hm hn hR he hr hh hb).symm
      have hj := (outer_radius_iff hm hr).mpr ht
      have hi := (outer_radius_iff hn hr).mpr (ht.trans_eq hR)
      rw [← hc, excess_cost hr hj, excess_cost hr hi, he r ⟨hr, ht⟩,
        mul_div_mul_left _ _ (sub_pos.mpr (cost_gt_square hr hi le_rfl)).ne',
        div_mul_cancel₀ _ hi.ne']
    rw [hz μ hm hr (le_of_not_gt ht), hz ν hn hr (hR.ge.trans (le_of_not_gt ht)), mul_zero]
  refine ⟨1, zero_lt_one, fun r hr => ?_⟩
  have ht := (le_of_not_gt hp).trans hr.le
  rw [hz μ hm hr ht, hz ν hn hr (hR.ge.trans ht), mul_zero]

end Rati.SLT.ProductModel.Edge
