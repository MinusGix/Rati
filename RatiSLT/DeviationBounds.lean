/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MeanDeviation
import RatiSLT.BatchVariance

/-!
# Deviation and variance on [-1,1]

With support in [-1,1], variance is sandwiched between the
square of the mean absolute deviation and the deviation itself.
The interval of possible deviations at fixed variance has width
at most one quarter.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open TwoReports BinaryLink

variable {μ ν : Population} {z w : ℝ}

theorem point_deviation (x : Signal) : meanDeviation (point x) = 0 := by
  rw [meanDeviation, point_moment]
  simp [deviationAt, distanceScore, populationMean, point]

theorem extremes_deviation : meanDeviation extremes = 1 := by
  rw [meanDeviation, extremes_mean, deviationAt, extremes,
    populationMean_mix _ _ _ _ _ (distanceScore_integrable _ _) (distanceScore_integrable _ _)]
  norm_num [populationMean, point, distanceScore, high, low]

theorem variance_le_deviation (μ : Population) : dispersion μ ≤ meanDeviation μ := by
  let m := moment 1 μ
  have hb (x : Signal) : power 2 x - m * power 1 x ≤ distanceScore m x := by
    rw [power, power, pow_one, distanceScore, sq, mul_comm m, ← mul_sub, abs_sub_comm]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (signal_bound x))
  have he := integral_mono ((power_integrable 2 μ).sub ((power_integrable 1 μ).const_mul m))
    (distanceScore_integrable m μ) hb
  simp only [Pi.sub_apply] at he
  rw [integral_sub (power_integrable _ _) ((power_integrable _ _).const_mul _),
    integral_const_mul] at he
  simpa only [dispersion, meanDeviation, deviationAt, m, moment, populationMean, sq] using he

theorem deviation_sq_le_variance (μ : Population) : meanDeviation μ ^ 2 ≤ dispersion μ := by
  let m := moment 1 μ
  let a := meanDeviation μ
  have hb (x : Signal) :
      2*a * distanceScore m x + (2*m * power 1 x) ≤ power 2 x + (m^2 + a^2) := by
    simp only [power, distanceScore, pow_one]
    nlinarith [sq_nonneg (|m - x.val| - a), sq_abs (m-x.val)]
  have he := integral_mono
    (((distanceScore_integrable m μ).const_mul (2*a)).add
      ((power_integrable 1 μ).const_mul (2*m)))
    ((power_integrable 2 μ).add (integrable_const _)) hb
  simp only [Pi.add_apply] at he
  rw [integral_add ((distanceScore_integrable _ _).const_mul _)
      ((power_integrable _ _).const_mul _),
    integral_add (power_integrable _ _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at he
  change 2*a * a + 2*m * m ≤ moment 2 μ + (m^2 + a^2) at he
  change a^2 ≤ moment 2 μ - m^2
  linarith

theorem variance_mem (μ : Population) : dispersion μ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(sq_nonneg _).trans (deviation_sq_le_variance μ), ?_⟩
  have e := integral_mono (power_integrable 2 μ) (integrable_const (1 : ℝ))
    (fun x => show power 2 x ≤ 1 by
      rw [power, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (signal_bound x))
  exact (sub_le_self _ (sq_nonneg _)).trans (by simpa [moment, populationMean] using e)

theorem deviation_mem (μ : Population) : meanDeviation μ ∈ Icc (0 : ℝ) 1 :=
  ⟨(variance_mem μ).1.trans (variance_le_deviation μ),
    by nlinarith [(deviation_sq_le_variance μ).trans (variance_mem μ).2]⟩

theorem deviation_gap (μ : Population) :
    meanDeviation μ ≤ dispersion μ + 1/4 := by
  nlinarith [deviation_sq_le_variance μ, sq_nonneg (meanDeviation μ - 1/2)]

theorem deviation_width (he : dispersion μ = dispersion ν) :
    dist (meanDeviation μ) (meanDeviation ν) ≤ 1/4 := by
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [deviation_gap μ, deviation_gap ν,
    variance_le_deviation μ, variance_le_deviation ν]

end Rati.SLT.DiscountProbe.FreshPanel
