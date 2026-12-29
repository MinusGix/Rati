/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointPrecision
import RatiSLT.RareVariation

/-! # Displacement from a pure endpoint

A single mean controls every positive order of the centered
response, uniformly over all populations on the interval.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {L s₀ : ℝ}

/-- Distance in the first moment to the pure upper endpoint. -/
def meanGap (μ : Population) := 1 - moment 1 μ

theorem meanGap_nonneg (μ : Population) : 0 ≤ meanGap μ :=
  sub_nonneg.mpr (abs_le.mp (abs_moment_le_one 1 μ)).2

theorem continuous_meanGap : Continuous meanGap := continuous_const.sub (continuous_moment 1)

theorem meanGap_integral (μ : Population) :
    meanGap μ = ∫ x : Signal, (1 - x.val) ∂(μ : Measure Signal) := by
  have hi : Integrable (fun x : Signal => x.val) (μ : Measure Signal) := by
    exact continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub (integrable_const _) hi]
  simp [meanGap, moment, populationMean, power]

private theorem endpoint_link (d : ℝ) (x : Signal) :
    |centerLink d (d * x.val)| ≤ |d| * cosh d * (1 - x.val) := by
  rw [centerLink, abs_mul, abs_of_pos (cosh_pos _)]
  refine (mul_le_mul_of_nonneg_right (tanh_lipschitz d _) (cosh_pos d).le).trans_eq ?_
  rw [abs_sub_comm, show d - d * x.val = d * (1 - x.val) by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr x.property.2)]
  ring

theorem endpoint_link_power (d : ℝ) (x : Signal) (j : ℕ) :
    |centerLink d (d * x.val) ^ (j+1)| ≤
      (2 * |d| * cosh d) ^ (j+1) * (1 - x.val) := by
  have hp := cosh_pos d
  have hh := endpoint_link d x
  have hs : 1 - x.val ≤ 2 := by linarith only [x.property.1]
  have hn := sub_nonneg.mpr x.property.2
  have hu : |centerLink d (d * x.val)| ≤ 2 * |d| * cosh d :=
    hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
  rw [abs_pow, pow_succ, pow_succ, mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu j)
    (hh.trans (mul_le_mul_of_nonneg_right ?_ hn)) (abs_nonneg _) (by positivity)
  exact le_trans (le_mul_of_one_le_left (by positivity) one_le_two) (le_of_eq (by ring))

theorem centered_endpoint (d : ℝ) (j : ℕ) (μ : Population) :
    |centeredMoment d d (j+1) (point high) - centeredMoment d d (j+1) μ| ≤
      (2 * |d| * cosh d) ^ (j+1) * meanGap μ := by
  have he : centeredMoment d d (j+1) (point high) = 0 := by
    simp [centeredMoment, point, high, centerLink]
  have hi : Integrable (fun x : Signal => x.val) (μ : Measure Signal) := by
    exact continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [he, zero_sub, abs_neg, meanGap_integral, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (centered_integrable d d (j+1) μ).norm (((integrable_const _).sub hi).const_mul _) ?_)
  intro x
  simpa only [Real.norm_eq_abs] using endpoint_link_power d x j

end Rati.SLT.DiscountProbe.FreshPanel
