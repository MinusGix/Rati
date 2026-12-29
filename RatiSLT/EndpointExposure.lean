/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointDistance

/-! # Total squared mismatch and the endpoint resolution

Use the sum over all signs, retaining the within-person
dependence. A bound on information per person makes this
sum equivalent to the first-order budget.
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

/-- Total squared mismatch, counting every sign in the retained panels. -/
def Schedule.exposure (S : Schedule) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (S.N i : ℝ) * info (S.m i) (S.d i)

theorem Schedule.exposure_nonneg (S : Schedule) (n : ℕ) : 0 ≤ S.exposure n :=
  Finset.sum_nonneg fun i _ => by unfold info; positivity

theorem Schedule.first_le_exposure (S : Schedule) (n : ℕ) :
    S.orderBudget 1 n ≤ S.exposure n := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold pooledWeight
  split
  · rw [effective, pow_one]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
  unfold info
  positivity

theorem Pooled.exposure (h : Pooled S 1) : Tendsto S.exposure atTop atTop :=
  tendsto_atTop_mono S.first_le_exposure ((S.orderBudget_diverges 1).mpr h)

theorem BoundedInfo.per_record (hi : BoundedInfo S) :
    ∃ L ≥ (1 : ℝ), ∀ i, info (S.m i) (S.d i) ≤ L ^ 2 := by
  obtain ⟨a, ha⟩ := hi
  exact ⟨max a 1, le_max_right _ _, fun i => (ha i).trans
    ((le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (by decide)))⟩

theorem BoundedInfo.exposure_le (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n, S.exposure n ≤ A * S.orderBudget 1 n := by
  obtain ⟨L, hL, hu⟩ := hi.per_record
  have ht := one_le_pow₀ hL (n := 2)
  refine ⟨L ^ 2, zero_lt_one.trans_le ht, fun n => ?_⟩
  rw [Schedule.exposure, Schedule.orderBudget, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pooledWeight, width_odd (by decide : Odd 1)]
  split
  · rw [effective, pow_one, mul_left_comm, mul_min_of_nonneg _ _ (sq_nonneg L)]
    exact mul_le_mul_of_nonneg_left (le_min ((hu i).trans_eq (mul_one _).symm)
      (le_mul_of_one_le_left (by unfold info; positivity) ht)) (Nat.cast_nonneg _)
  rename_i hm
  simp [info, show S.m i = 0 by omega]

theorem BoundedInfo.endpoint_tv (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n μ,
      tvDist (S.pooled n (point high)) (S.pooled n μ) ≤
        A * √(S.exposure n) * meanGap μ := by
  obtain ⟨L, hL, hu⟩ := hi.per_record
  let B := 4 * cosh L ^ 2 * exp (4 * cosh L ^ 2 * L ^ 2)
  have hB : 0 < B := by have := cosh_pos L; unfold B; positivity
  refine ⟨√B, by positivity, fun n μ => ?_⟩
  have hh := meanGap_nonneg μ
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt hB.le, sq_sqrt (S.exposure_nonneg n)]
  refine ((le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans
    (S.tv_contrast n (point high) μ)).trans ?_
  rw [Schedule.contrast_range, Schedule.exposure, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (endpoint_distance (zero_le_one.trans hL) (hu i) μ) (Nat.cast_nonneg (S.N i))).trans_eq ?_
  unfold B
  ring

end Rati.SLT.DiscountProbe.FreshPanel
