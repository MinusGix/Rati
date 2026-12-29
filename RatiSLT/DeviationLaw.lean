/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MeanDeviation

/-!
# A scalar dispersion target distinguishes all laws in backgrounds

The right derivative of the expected distance from z is twice the
mass at or to the left of z minus one. This includes any atom at z.
The full curve is observable via changes to the background.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open TwoReports BinaryLink

variable {μ ν : Population} {z w : ℝ}

private theorem distance_right (z x : Signal) :
    Tendsto (fun t : ℝ => (distanceScore (z.val+t) x - distanceScore z.val x) / t)
      (𝓝[>] 0) (𝓝 (2 * (Iic z).indicator (fun _ => (1 : ℝ)) x - 1)) := by
  by_cases h : x ≤ z
  · rw [indicator_of_mem h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    have he : x.val ≤ z.val := h
    rw [distanceScore, distanceScore, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith), eq_comm, div_eq_iff hp.ne']
    ring
  rw [indicator_of_notMem h]
  have he : z.val < x.val := lt_of_not_ge h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr he)] with t ht
  rw [distanceScore, distanceScore, abs_of_nonpos (by linarith [ht.2]),
    abs_of_nonpos (by linarith), eq_comm, div_eq_iff ht.1.ne']
  ring

theorem deviationAt_right (z : Signal) (μ : Population) :
    Tendsto (fun t : ℝ => (deviationAt (z.val+t) μ - deviationAt z.val μ) / t)
      (𝓝[>] 0) (𝓝 (2 * (μ : Measure Signal).real (Iic z) - 1)) := by
  let f (x : Signal) := (Iic z).indicator (fun _ => (1 : ℝ)) x
  have hi : Integrable f (μ : Measure Signal) := (integrable_const _).indicator measurableSet_Iic
  have he : (∫ x, 2 * f x - 1 ∂(μ : Measure Signal)) =
      2 * (μ : Measure Signal).real (Iic z) - 1 := by
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul]
    simp [f, integral_indicator_const _ measurableSet_Iic]
  have e (t : ℝ) : (deviationAt (z.val+t) μ - deviationAt z.val μ) / t =
      ∫ x, (distanceScore (z.val+t) x - distanceScore z.val x) / t ∂(μ : Measure Signal) := by
    rw [integral_div, integral_sub (distanceScore_integrable _ _) (distanceScore_integrable _ _)]
    rfl
  rw [funext e, ← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun t => ?_) ?_ (integrable_const _) (.of_forall (distance_right z))
  · exact (((continuous_distanceScore _).sub
      (continuous_distanceScore _)).div_const t).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  refine .of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr hp.ne')]
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_cancel_right, add_sub_cancel_left]

theorem deviation_law (h : (mixtures Signal).Same meanDeviation μ ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_Iic
  intro z
  rcases z.property.2.eq_or_lt with hz | hz
  · have hu : Iic z = univ := eq_univ_of_forall fun x => show x.val ≤ z.val from
      x.property.2.trans_eq hz.symm
    rw [hu, measure_univ, measure_univ]
  have he := tendsto_nhds_unique_of_eventuallyEq (deviationAt_right z μ)
    (deviationAt_right z ν) (by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz)] with t ht
      let w : Signal := ⟨z.val+t, by constructor <;> linarith [z.property.1, ht.1, ht.2]⟩
      rw [deviation_same h z, show deviationAt (z.val+t) μ = deviationAt (z.val+t) ν from
        deviation_same h w])
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ : Measure Signal).real (Iic z) = (ν : Measure Signal).real (Iic z)
  linarith

theorem deviation_same_iff : (mixtures Signal).Same meanDeviation μ ν ↔ μ = ν :=
  ⟨deviation_law, fun h _ _ _ => by rw [h]⟩

end Rati.SLT.DiscountProbe.FreshPanel
