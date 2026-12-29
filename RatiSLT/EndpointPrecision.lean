/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointResponse

/-! # The first moment near a pure population

Close histories force a small mean displacement from the endpoint.
The estimate is local to that population and needs no interpolation
in the mismatch.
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
variable {L : ℝ}

theorem endpoint_contrast (hL : 0 ≤ L) (h : ∀ i, info (S.m i) (S.d i) ≤ L ^ 2)
    (n : ℕ) (μ : Population) :
    ((cosh L ^ 2)⁻¹ * (1 - moment 1 μ)) ^ 2 * S.orderBudget 1 n ≤
      12 * S.contrast n (point high) μ := by
  rw [Schedule.contrast_range, Schedule.orderBudget, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold pooledWeight
  split
  · rw [effective, pow_one, mul_left_comm _ (S.N i : ℝ), mul_left_comm (12 : ℝ)]
    exact mul_le_mul_of_nonneg_left (endpoint_record hL (h i) μ) (Nat.cast_nonneg _)
  rw [mul_zero]
  exact mul_nonneg (by norm_num)
    (mul_nonneg (Nat.cast_nonneg _) (recordContrast_nonneg _ _ _ _))

theorem BoundedInfo.endpoint_precision (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n μ, S.contrast n (point high) μ ≤ 1 →
      1 - moment 1 μ ≤ A * S.orderScale 1 n := by
  obtain ⟨K, hK⟩ := hi
  let L := √K
  have hp : 0 ≤ L := sqrt_nonneg _
  have hK' : 0 ≤ K := (by unfold info; positivity : 0 ≤ info (S.m 0) (S.d 0)).trans (hK 0)
  have hh (i) : info (S.m i) (S.d i) ≤ L ^ 2 := (hK i).trans_eq (sq_sqrt hK').symm
  have hz := pow_pos (cosh_pos L) 2
  refine ⟨cosh L ^ 2 * 4, by positivity, fun n μ he => ?_⟩
  have hb := endpoint_contrast hp hh n μ
  let r := (cosh L ^ 2)⁻¹ * (1 - moment 1 μ)
  have hm := abs_le.mp (abs_moment_le_one 1 μ)
  have ht : (cosh L ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_cosh L))
  have hr : 0 ≤ r := mul_nonneg (by positivity) (sub_nonneg.mpr hm.2)
  have hu : r ≤ 2 := (mul_le_of_le_one_left (sub_nonneg.mpr hm.2) ht).trans
    (by linarith only [hm.1])
  rw [mul_assoc, ← inv_mul_le_iff₀ hz]
  change r ≤ 4 * S.orderScale 1 n
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (S.orderScale_pos _ _).le)
  have hB := S.orderBudget_nonneg 1 n
  rw [mul_pow (4 : ℝ), Schedule.orderScale, noiseScale_sq hB, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  change r ^ 2 * _ ≤ _ at hb
  linarith only [hb, he, pow_le_pow_left₀ hr hu 2]

end Rati.SLT.DiscountProbe.FreshPanel
