/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PositiveLaw
import RatiSLT.CostProfile

/-! # What the upper limiting cost identifies

The function of the positive signal alone recovers the distribution
of the magnitude conditional on being positive. This determines
every rank response. Reward signs and the original mass at zero
remain free.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b ε : ℝ}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval ≠ 0) (hn : ν ProductModel.unitInterval ≠ 0)
include hm hn

omit hn [IsFiniteMeasure μ] in
theorem profile_one (p : ℝ) : costProfile μ 1 p = priorRadius μ ^ 2 := by
  rw [costProfile, ite_eq_right zero_lt_one.not_ge, ite_eq_right (priorRadius_mem hm).2.not_gt]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem profile_of_positive_law (h : SamePositiveLaw μ ν) (hr : 0 < r) (p : ℝ) :
    costProfile μ r p = costProfile ν r p := by
  simp only [costProfile, ite_eq_right hr.not_ge, h.radius hm hn, h.costs hr]

theorem upper_identifies :
    (∀ r ∈ Ioc (0 : ℝ) 1, costProfile μ r 0 = costProfile ν r 0) ↔
      SamePositiveLaw μ ν := by
  refine ⟨fun h => ?_, fun h r hr => profile_of_positive_law hm hn h hr.1 _⟩
  have ht := h 1 (right_mem_Ioc.mpr zero_lt_one)
  rw [profile_one hm, profile_one hn] at ht
  have he : priorRadius μ = priorRadius ν := by
    rw [← Real.sqrt_sq (priorRadius_mem hm).1, ht, Real.sqrt_sq (priorRadius_mem hn).1]
  refine sameLaw_of_upper hm hn he fun r hr => ?_
  have hi := h r ⟨hr.1, hr.2.le.trans (priorRadius_mem hm).2⟩
  rwa [costProfile_middle hr.1 hr.2, costProfile_middle hr.1 (hr.2.trans_eq he)] at hi

theorem upper_iff_conditional :
    (∀ r ∈ Ioc (0 : ℝ) 1, costProfile μ r 0 = costProfile ν r 0) ↔
      positiveLaw μ = positiveLaw ν :=
  (upper_identifies hm hn).trans samePositiveLaw_iff

omit hm hn in
theorem upper_iff_magnitude (hm : μ ProductModel.unitInterval = 1)
    (hn : ν ProductModel.unitInterval = 1) (hz : μ {0} = 0) (hw : ν {0} = 0) :
    (∀ r ∈ Ioc (0 : ℝ) 1, costProfile μ r 0 = costProfile ν r 0) ↔
      magnitudeLaw μ = magnitudeLaw ν :=
  (upper_identifies (hm.trans_ne one_ne_zero) (hn.trans_ne one_ne_zero)).trans
    (samePositiveLaw_unit hm hn hz hw)

theorem positive_limits_iff :
    (∀ u, 0 < |u| → |u| ≤ 1 → limitingCosts μ u = limitingCosts ν u) ↔
      positiveLaw μ = positiveLaw ν := by
  constructor
  · intro hh
    refine (upper_iff_conditional hm hn).mp fun r hr => ?_
    have he := hh r (abs_pos.mpr hr.1.ne') ((abs_of_pos hr.1).trans_le hr.2)
    rw [limitingCosts_eq, limitingCosts_eq, abs_of_pos hr.1] at he
    have hμ := right_mem_Icc.mpr (profile_endpoints hm r)
    have hν := right_mem_Icc.mpr (profile_endpoints hn r)
    rw [he] at hμ
    rw [← he] at hν
    exact le_antisymm hμ.2 hν.2
  intro hh u hu _
  rw [limitingCosts_eq, limitingCosts_eq,
    profile_of_positive_law hm hn (samePositiveLaw_iff.mpr hh) hu,
    profile_of_positive_law hm hn (samePositiveLaw_iff.mpr hh) hu]

end Rati.SLT.DiscountProbe.ProbePlan
