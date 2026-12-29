/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DeviationBounds
import RatiSLT.PanelMinimax

/-!
# Sharp minimax costs for mean absolute deviation with short histories

Two symmetric laws have the same first three moments but attain
opposite ends of the widest deviation interval. One more action
after the second can therefore have exactly zero minimax value.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open TwoReports

variable {S : Schedule} {k : ℕ}

theorem deviation_radius_short (hk : k ≤ 2) : decisionRadius k meanDeviation = 1/2 := by
  apply le_antisymm
  · rw [decisionRadius_le_iff continuous_meanDeviation]
    intro μ ν _
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(deviation_mem μ).1, (deviation_mem μ).2,
      (deviation_mem ν).1, (deviation_mem ν).2]
  have e : MatchBelow k (point zeroSignal) extremes := by
    intro j hj
    have h := hj.trans_le hk
    interval_cases j
    · rw [moment_zero, moment_zero]
    simp [point_moment, extremes_mean, zeroSignal]
  simpa only [extremes_deviation, point_deviation, sub_zero] using
    e.le_radius continuous_meanDeviation

namespace DeviationPair

def inner : Population := populationMix
  (point ⟨-1/2, by constructor <;> norm_num⟩) (point ⟨1/2, by constructor <;> norm_num⟩)
  (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

def outer : Population := populationMix (point zeroSignal) extremes
  (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)

theorem agree : MatchBelow 4 outer inner := by
  intro j hj
  rw [moment, outer, inner, populationMean_mix _ _ _ _ _ (power_integrable _ _)
    (power_integrable _ _), populationMean_mix _ _ _ _ _ (power_integrable _ _)
    (power_integrable _ _), extremes, populationMean_mix _ _ _ _ _ (power_integrable _ _)
    (power_integrable _ _)]
  interval_cases j <;> norm_num [populationMean, point, power, high, low, zeroSignal]

theorem outer_value : meanDeviation outer = 1/4 := by
  have e : moment 1 outer = 0 := by
    rw [moment, outer, populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
    change _ * moment 1 (point zeroSignal) + _ * moment 1 extremes = _
    norm_num [point_moment, zeroSignal, extremes_mean]
  rw [meanDeviation, e, deviationAt, outer, populationMean_mix _ _ _ _ _
    (distanceScore_integrable _ _) (distanceScore_integrable _ _)]
  have h := extremes_deviation
  rw [meanDeviation, extremes_mean, deviationAt] at h
  rw [h]
  norm_num [populationMean, point, distanceScore, zeroSignal]

theorem inner_value : meanDeviation inner = 1/2 := by
  have e : moment 1 inner = 0 := by
    rw [moment, inner, populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
    norm_num [populationMean, point, power]
  rw [meanDeviation, e, deviationAt, inner, populationMean_mix _ _ _ _ _
    (distanceScore_integrable _ _) (distanceScore_integrable _ _)]
  norm_num [populationMean, point, distanceScore]

end DeviationPair

theorem deviation_radius (h₁ : 3 ≤ k) (h₂ : k ≤ 4) :
    decisionRadius k meanDeviation = 1/8 := by
  apply le_antisymm
  · rw [decisionRadius_le_iff continuous_meanDeviation]
    intro μ ν he
    have hv : dispersion μ = dispersion ν := by
      rw [dispersion, dispersion, he 1 (by omega), he 2 (by omega)]
    exact (deviation_width hv).trans (by norm_num)
  have h : MatchBelow k DeviationPair.outer DeviationPair.inner :=
    fun j hj => DeviationPair.agree j (hj.trans_le h₂)
  have e := h.le_radius continuous_meanDeviation
  rw [DeviationPair.outer_value, DeviationPair.inner_value] at e
  linarith

/-- This includes schedules that alternate between two and three actions. -/
theorem deviation_minimax (hs : Vanishing S) (ha : Available S 2)
    (hm : ∀ᶠ i in atTop, S.m i < 4) :
    Tendsto (S.minimax meanDeviation) atTop (𝓝 (1/64 : ℝ)) := by
  have h := minimax_between hs continuous_meanDeviation (by decide : 0 < 4)
    (j := 3) (fun l _ hl => ha.lower (by omega)) hm
    ((deviation_radius le_rfl (by decide)).trans (deviation_radius (by decide) le_rfl).symm)
  norm_num [deviation_radius (by decide : 3 ≤ 4) le_rfl] at h
  exact h

/-- The same error with at most one action, regardless of the
number of people and the accuracy with which the mean is known. -/
theorem deviation_minimax_one (hs : Vanishing S) (hm : ∀ᶠ i in atTop, S.m i < 2) :
    Tendsto (S.minimax meanDeviation) atTop (𝓝 (1/4 : ℝ)) := by
  have h := minimax_between hs continuous_meanDeviation (by decide : 0 < 2)
    (j := 1) (fun l hl hu => by omega) hm
    ((deviation_radius_short (by decide : 1 ≤ 2)).trans (deviation_radius_short le_rfl).symm)
  norm_num [deviation_radius_short (by decide : 2 ≤ 2)] at h
  exact h

end Rati.SLT.DiscountProbe.FreshPanel
