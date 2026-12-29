/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProfileIdentification

/-! # Right continuity of the upper cost at positive signals

Approaching a positive magnitude from above excludes its boundary
atom. Even the lower cost on approach tends to the upper endpoint.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

theorem outerMass_right (μ : Measure ℝ) [IsFiniteMeasure μ] (hr : 0 < r) :
    Tendsto (outerMass μ) (𝓝[>] r) (𝓝 (outerMass μ r)) := by
  unfold outerMass
  refine tendsto_integral_filter_of_dominated_convergence (outerWeight r)
    (Eventually.of_forall fun s => (outer_measurable s).aestronglyMeasurable)
    ?_ (outer_integrable μ hr) (ae_of_all _ fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (outer_nonneg s x)]
    by_cases hx : x ∈ outside s
    · have hx' : x ∈ outside r := (show r < s from hs).trans hx
      rw [outerWeight, outerWeight, indicator_of_mem hx, indicator_of_mem hx']
    rw [outerWeight, indicator_of_notMem hx]
    exact outer_nonneg _ _
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt |x| r with hx | hx
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [outerWeight, outerWeight, indicator_of_notMem (show x ∉ outside r from hx.not_gt),
      indicator_of_notMem (show x ∉ outside s from (hx.trans_lt hs).not_gt)]
  filter_upwards [Ioo_mem_nhdsGT hx] with s hs
  rw [outerWeight, outerWeight, indicator_of_mem (show x ∈ outside r from hx),
    indicator_of_mem (show x ∈ outside s from hs.2)]

theorem cost_of_excess [IsFiniteMeasure μ] (hr : 0 < r) (ho : 0 < outerMass μ r) :
    cost μ r 0 = excess μ r / outerMass μ r + r ^ 2 := by
  rw [excess_cost hr ho, mul_div_cancel_right₀ _ ho.ne', sub_add_cancel]

end Rati.SLT.ProductModel.Edge

namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {r : ℝ}
  (hm : μ ProductModel.unitInterval ≠ 0)
include hm

theorem costProfile_right (hr : 0 < r) :
    Tendsto (fun s => costProfile μ s 0) (𝓝[>] r) (𝓝 (costProfile μ r 0)) := by
  by_cases hl : r < priorRadius μ
  · have ho := (outer_radius_iff hm hr).mpr hl
    have hc := ((excess_continuous μ).tendsto r).mono_left
      (nhdsWithin_le_nhds (s := Ioi r))
    have hs : Tendsto (fun s : ℝ => s) (𝓝[>] r) (𝓝 r) := nhdsWithin_le_nhds
    rw [costProfile_middle hr hl, cost_of_excess hr ho]
    refine ((hc.div (outerMass_right μ hr) ho.ne').add (hs.pow 2)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hl] with s h
    have hp := hr.trans h.1
    rw [costProfile_middle hp h.2, cost_of_excess hp ((outer_radius_iff hm hp).mpr h.2)]
    rfl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : r < s := hs
  simp only [costProfile, ite_eq_right hr.not_ge, ite_eq_right hl,
    ite_eq_right (hr.trans hp).not_ge, ite_eq_right ((le_of_not_gt hl).trans hp.le).not_gt]

theorem cost_selection_right {C : ℝ → ℝ} (hr : 0 < r)
    (he : ∀ᶠ s in 𝓝[>] r, C s ∈ limitingCosts μ s) :
    Tendsto C (𝓝[>] r) (𝓝 (costProfile μ r 0)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (costProfile_right hm hr) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, he] with s hs hc
    rw [limitingCosts_eq, abs_of_pos (lt_trans hr hs)] at hc
    exact (profile_order hm hs).trans hc.1
  filter_upwards [self_mem_nhdsWithin, he] with s hs hc
  rw [limitingCosts_eq, abs_of_pos (lt_trans hr hs)] at hc
  exact hc.2

end Rati.SLT.DiscountProbe.ProbePlan
