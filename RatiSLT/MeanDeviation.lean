/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MomentRadius
import RatiSLT.TwoReportGates
import RatiSLT.BatchCommon

/-!
# Mean absolute deviation and changes of background

After adding a small part of a population to a point mass at z,
the new deviation per part approaches the average distance to z
plus the distance from the mean to z. At the left endpoint this
identifies the mean. All other points then identify the whole
curve of expected distances.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open TwoReports BinaryLink

variable {μ ν : Population} {z w : ℝ}

def distanceScore (z : ℝ) (x : Signal) := |z - x.val|

def deviationAt (z : ℝ) := populationMean (distanceScore z)

/-- Population mean absolute deviation about the population's own mean. -/
def meanDeviation (μ : Population) := deviationAt (moment 1 μ) μ

theorem continuous_distanceScore (z : ℝ) : Continuous (distanceScore z) :=
  (continuous_const.sub continuous_subtype_val).abs

theorem distanceScore_integrable (z : ℝ) (μ : Population) :
    Integrable (distanceScore z) (μ : Measure Signal) :=
  (continuous_distanceScore z).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem deviationAt_lipschitz (μ : Population) (z w : ℝ) :
    dist (deviationAt z μ) (deviationAt w μ) ≤ dist z w := by
  rw [Real.dist_eq]
  apply mean_approximation (continuous_distanceScore z) (continuous_distanceScore w) _ μ
  intro x
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_right, Real.dist_eq])

theorem continuous_center (μ : Population) : Continuous fun z => deviationAt z μ :=
  LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => by
    simpa only [NNReal.coe_one, one_mul] using deviationAt_lipschitz μ z w)

theorem continuous_meanDeviation : Continuous meanDeviation := by
  refine continuous_iff_continuousAt.mpr fun μ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := (continuous_populationMean (continuous_distanceScore (moment 1 μ))).tendsto μ
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos hε),
    Metric.tendsto_nhds.mp ((continuous_moment 1).tendsto μ) _ (half_pos hε)] with ν h₁ h₂
  exact (dist_triangle _ (deviationAt (moment 1 μ) ν) _).trans_lt
    ((add_lt_add ((deviationAt_lipschitz ν _ _).trans_lt h₂) h₁).trans_eq (add_halves ε))

theorem mean_lower (μ : Population) : -1 ≤ moment 1 μ := by
  have he := integral_mono (μ := (μ : Measure Signal)) (integrable_const (-1 : ℝ))
    (power_integrable 1 μ) (fun x => by simpa [power] using x.property.1)
  simpa [moment, populationMean] using he

theorem deviationAt_left (μ : Population) : deviationAt (-1) μ = moment 1 μ + 1 := by
  have e : distanceScore (-1) = fun x => power 1 x + 1 := by
    funext x
    have := x.property.1
    rw [distanceScore, abs_of_nonpos (sub_nonpos.mpr this), power, pow_one]
    ring
  rw [deviationAt, e, populationMean, integral_add (power_integrable 1 μ) (integrable_const _)]
  simp [moment, populationMean]

theorem deviation_dilution (z : Signal) (μ : Population) :
    Tendsto (fun t => meanDeviation ((mixtures Signal).mix (point z) μ t) / t) (𝓝[>] 0)
      (𝓝 (|moment 1 μ - z.val| + deviationAt z.val μ)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let a (t : ℝ) := (1 - t) * z.val + t * moment 1 μ
  have ha : Tendsto a (𝓝[>] 0) (𝓝 z.val) := by
    simpa [a] using ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht).mul_const z.val).add
      (ht.mul_const (moment 1 μ))
  have hl : Tendsto (fun t => (1-t) * |moment 1 μ - z.val|) (𝓝[>] 0)
      (𝓝 |moment 1 μ - z.val|) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const |moment 1 μ - z.val|
  refine (hl.add (((continuous_center μ).tendsto _).comp ha)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hm := Ioo_subset_Icc_self ht
  have ha' : moment 1 ((mixtures Signal).mix (point z) μ t) = a t := by
    rw [affine_moment 1 _ _ _ hm, point_moment, pow_one]
  have he : populationMean (distanceScore (a t)) (point z) = |a t - z.val| := integral_dirac _ _
  rw [meanDeviation, ha', deviationAt, affine_mean (distanceScore_integrable (a t)) _ _ _ hm, he,
    show a t - z.val = t * (moment 1 μ - z.val) by unfold a; ring, abs_mul, abs_of_pos ht.1]
  change (1 - t) * |moment 1 μ - z.val| + deviationAt (a t) μ =
    ((1-t) * (t * |moment 1 μ - z.val|) + t * deviationAt (a t) μ) / t
  rw [eq_div_iff ht.1.ne']
  ring

theorem deviation_same (h : (mixtures Signal).Same meanDeviation μ ν) (z : Signal) :
    deviationAt z.val μ = deviationAt z.val ν := by
  have e (x : Signal) := tendsto_nhds_unique_of_eventuallyEq (deviation_dilution x μ)
    (deviation_dilution x ν) (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [h _ t (Ioo_subset_Icc_self ht)])
  have hm : moment 1 μ = moment 1 ν := by
    have he := e low
    change |moment 1 μ - -1| + deviationAt (-1) μ = |moment 1 ν - -1| + deviationAt (-1) ν at he
    rw [deviationAt_left, deviationAt_left, abs_of_nonneg (sub_nonneg.mpr (mean_lower μ)),
      abs_of_nonneg (sub_nonneg.mpr (mean_lower ν))] at he
    linarith
  have he := e z
  rw [hm] at he
  exact add_left_cancel he

end Rati.SLT.DiscountProbe.FreshPanel
