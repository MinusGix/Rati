/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostLimits
import RatiSLT.TailCostOrder

/-! # The interval of limiting costs as the true magnitude varies

The lower and upper endpoints are ordered even across different
signals. We extend the profile constantly beyond both ends to
state the total variation bound on the whole real line.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r s u p q c a b ε : ℝ}

def costProfile (μ : Measure ℝ) (r p : ℝ) :=
  if r ≤ 0 then zeroCost μ
  else if r < priorRadius μ then Edge.cost μ r p
  else priorRadius μ ^ 2

def costWidth (μ : Measure ℝ) (r : ℝ) := costProfile μ r 0 - costProfile μ r 1

theorem limitingCosts_eq (μ : Measure ℝ) (u : ℝ) :
    limitingCosts μ u = Icc (costProfile μ |u| 1) (costProfile μ |u| 0) := by
  by_cases hu : u = 0
  · simp [limitingCosts, costProfile, hu]
  simp only [limitingCosts, costProfile, ite_eq_right hu, ite_eq_right (abs_pos.mpr hu).not_ge]
  split <;> simp

theorem costProfile_middle (hr : 0 < r) (hl : r < priorRadius μ) (p : ℝ) :
    costProfile μ r p = Edge.cost μ r p := by simp [costProfile, hr.not_ge, hl]

theorem zeroCost_nonneg (μ : Measure ℝ) : 0 ≤ zeroCost μ :=
  div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) ENNReal.toReal_nonneg

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
include hμ

omit [IsFiniteMeasure μ] in
theorem zeroCost_le_radius : zeroCost μ ≤ priorRadius μ ^ 2 := by
  by_cases hf : inverseMass μ = ∞
  · simp [zeroCost, hf, sq_nonneg]
  rw [zeroCost, ← priorCost_reciprocal hf]
  exact priorCost_le_radius hμ (inverseMass_finite.mp hf).2 reciprocal_nonneg
    (reciprocal_integral_pos hμ hf)

theorem zeroCost_le_inner (hr : 0 < r) (hl : r < priorRadius μ) :
    zeroCost μ ≤ Edge.cost μ r 1 := by
  have ho := (outer_radius_iff hμ hr).mpr hl
  by_cases hf : inverseMass μ = ∞
  · rw [zeroCost, hf, ENNReal.toReal_top, div_zero]
    exact (sq_nonneg r).trans (cost_gt_square hr ho zero_le_one).le
  rw [zeroCost, ← priorCost_reciprocal hf]
  exact cost_le_inner hr ho (inverseMass_finite.mp hf).2 reciprocal_nonneg
    (reciprocal_integral_pos hμ hf) (fun _ _ => rfl)

theorem zeroCost_le_profile (r : ℝ) : zeroCost μ ≤ costProfile μ r 1 := by
  unfold costProfile
  split
  · exact le_rfl
  next hr =>
    split
    · next hl => exact zeroCost_le_inner hμ (not_le.mp hr) hl
    exact zeroCost_le_radius hμ

theorem profile_le_radius (r : ℝ) : costProfile μ r 0 ≤ priorRadius μ ^ 2 := by
  unfold costProfile
  split
  · exact zeroCost_le_radius hμ
  next hr =>
    split
    · next hl =>
        exact cost_le_radius hμ (not_le.mp hr) ((outer_radius_iff hμ (not_le.mp hr)).mpr hl)
          (left_mem_Icc.mpr zero_le_one)
    exact le_rfl

theorem profile_order (hrs : r < s) : costProfile μ r 0 ≤ costProfile μ s 1 := by
  by_cases hr : r ≤ 0
  · rw [costProfile, ite_eq_left hr]
    exact zeroCost_le_profile hμ s
  have hs := (not_le.mp hr).trans hrs
  by_cases hl : s < priorRadius μ
  · rw [costProfile_middle (not_le.mp hr) (hrs.trans hl), costProfile_middle hs hl]
    exact cost_order (not_le.mp hr) hrs ((outer_radius_iff hμ hs).mpr hl)
      ((outer_radius_iff hμ (not_le.mp hr)).mpr (hrs.trans hl))
  have he : costProfile μ s 1 = priorRadius μ ^ 2 := by simp [costProfile, hs.not_ge, hl]
  rw [he]
  exact profile_le_radius hμ r

theorem profile_endpoints (r : ℝ) : costProfile μ r 1 ≤ costProfile μ r 0 := by
  by_cases hr : r ≤ 0
  · simp [costProfile, hr]
  by_cases hl : r < priorRadius μ
  · have hp := not_le.mp hr
    rw [costProfile_middle hp hl, costProfile_middle hp hl]
    exact ((cost_range hp ((outer_radius_iff hμ hp).mpr hl) _).mp
      ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩).1
  simp [costProfile, hr, hl]

theorem costWidth_nonneg (r : ℝ) : 0 ≤ costWidth μ r :=
  sub_nonneg.mpr (profile_endpoints hμ r)

/-- Every cluster cost at the smaller magnitude lies below or
equals every cluster cost at the larger magnitude. -/
theorem limitingCosts_order (hrs : |r| < |s|)
    (ha : a ∈ limitingCosts μ r) (hb : b ∈ limitingCosts μ s) : a ≤ b := by
  rw [limitingCosts_eq] at ha hb
  exact ha.2.trans ((profile_order hμ hrs).trans hb.1)

end Rati.SLT.DiscountProbe.ProbePlan
