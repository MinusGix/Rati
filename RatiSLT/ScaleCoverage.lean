/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OrderFloor
import RatiSLT.ScaleSample

/-! # When the order budget gives the rate

A well-spaced subcollection of measurements can eliminate lower
moments at a bounded cost. The upper bound only requires this
subcollection to account for a fixed fraction of the budget.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {v : Fin q → ℝ}

theorem sample_interpolation (hk : 0 < k) (hq : k < q)
    (hv : ∀ i, v i ∈ Ioc 0 1) (hi : Function.Injective v) :
    ∃ C > (0 : ℝ), ∀ {S : Schedule} {n : ℕ} (A : ScaleSample S k n v) (μ ν : Population),
      (moment k μ - moment k ν) ^ 2 * A.energy k ≤
        C * (A.energy q + q * (2 * S.contrast n μ ν)) := by
  obtain ⟨C, hC, he⟩ := interpolated_moment hk hq hv hi
  refine ⟨C, hC, fun {S n} A μ ν => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add_right (A.response_bound μ ν) (A.energy q)) hC.le)
  rw [ScaleSample.energy, ScaleSample.energy, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, mul_left_comm C, mul_left_comm (_ ^ 2)]
  exact mul_le_mul_of_nonneg_left (he _ (A.positive i) μ ν) (Nat.cast_nonneg _)

/-- A sufficient condition for attaining the order budget.
The nodes are fixed across horizons. At each horizon a sample
retains a constant fraction of the budget (up to an additive
constant) with uniformly bounded Taylor remainder energy. -/
def ScaleCoverage (S : Schedule) (k : ℕ) : Prop :=
  ∃ q > k, ∃ v : Fin q → ℝ, (∀ i, v i ∈ Ioc 0 1) ∧ Function.Injective v ∧
    ∃ K > (0 : ℝ), ∀ n, ∃ A : ScaleSample S k n v,
      1 + S.orderBudget k n ≤ K * (1 + A.energy k) ∧ A.energy q ≤ K

theorem ScaleCoverage.upper (h : ScaleCoverage S k) (hk : 0 < k) :
    ∃ C > (0 : ℝ), ∀ n, S.modulus n (moment k) ≤ C * S.orderScale k n := by
  obtain ⟨q, hq, v, hv, hi, K, hK, ha⟩ := h
  obtain ⟨C, hC, he⟩ := sample_interpolation hk hq hv hi
  let B := K * (4 + C * (K + q * 2))
  have hb : 0 < B := by unfold B; positivity
  refine ⟨√B, by positivity, fun n => ?_⟩
  obtain ⟨μ, ν, hd, hm⟩ := S.modulus_attained n (continuous_moment k)
  obtain ⟨A, hl, hu⟩ := ha n
  have hh := (he A μ ν).trans (mul_le_mul_of_nonneg_left
    (add_le_add hu (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) hd) (Nat.cast_nonneg q))) hC.le)
  have ht : (moment k μ - moment k ν) ^ 2 ≤ 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (moment_gap_le k μ ν) 2).trans_eq (by norm_num)
  rw [hm]
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (S.orderScale_pos _ _).le)
  have hp := S.orderBudget_nonneg k n
  rw [mul_pow, sq_sqrt hb.le, Schedule.orderScale, noiseScale_sq hp, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans
  rw [mul_left_comm, mul_add, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add ht hh) hK.le

end Rati.SLT.DiscountProbe.FreshPanel
