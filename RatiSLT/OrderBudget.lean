/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MatchedContrast
import RatiSLT.IsolatedMoment
import RatiSLT.ParityContrast

/-! # Cumulative information and pairs that isolate one moment

First isolate the chosen order up to the desired degree. For
even orders, symmetrize to hide every odd moment as well. One
pair and one constant then work across arbitrary schedules.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}

/-- The cumulative version of the information in the qualitative
criterion for recoverability of the kth moment. -/
def Schedule.orderBudget (S : Schedule) (k n : ℕ) :=
  ∑ i ∈ Finset.range n, pooledWeight k (S.m i) (S.N i) (S.d i)

theorem Schedule.orderBudget_nonneg (S : Schedule) (k n : ℕ) : 0 ≤ S.orderBudget k n :=
  Finset.sum_nonneg fun _ _ => pooledWeight_nonneg _ _ _ _

theorem Schedule.orderBudget_diverges (S : Schedule) (k : ℕ) :
    Tendsto (S.orderBudget k) atTop atTop ↔ Pooled S k :=
  (pooled_iff_sum S k).symm

/-- A positive gap at order k with other moments fixed through
degree q-1. All odd moments coincide if k is even, so that any
one-action panel then gives exactly zero discrimination. -/
structure OrderWitness (k q : ℕ) (μ ν : Population) : Prop where
  gap : moment k ν < moment k μ
  apart : ∀ j < q, j ≠ k → moment j μ = moment j ν
  masked : Even k → ∀ j, Odd j → moment j μ = moment j ν

theorem order_witness (hk : 0 < k) (hq : k < q) :
    ∃ μ ν : Population, OrderWitness k q μ ν := by
  obtain ⟨μ, ν, hn, he⟩ := isolated_moment hk hq
  by_cases h : Even k
  · refine ⟨oddMix μ μ, oddMix ν ν, ?_, ?_, ?_⟩
    · rwa [symmetric_even_moment h, symmetric_even_moment h]
    · intro j hj ht
      rcases Nat.even_or_odd j with hj' | hj'
      · rw [symmetric_even_moment hj', symmetric_even_moment hj', he _ hj ht]
      rw [symmetric_odd_moment hj', symmetric_odd_moment hj']
    intro _ j hj
    rw [symmetric_odd_moment hj, symmetric_odd_moment hj]
  exact ⟨μ, ν, hn, he, fun h' => (h h').elim⟩

theorem OrderWitness.hidden (h : OrderWitness k q μ ν) (hm : m < width k) (d : ℝ) :
    recordContrast m d μ ν = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · exact recordContrast_empty _ _ _
  have he : Even k := by
    by_contra hn
    rw [width_odd (Nat.not_even_iff_odd.mp hn)] at hm
    omega
  rw [width_even he] at hm
  rw [show m = 1 by omega]
  rcases eq_or_ne d 0 with rfl | hd
  · exact recordContrast_zero _ _ _
  exact recordContrast_eq_zero (one_action_eq (h.masked he) hd)

theorem OrderWitness.contrast (h : OrderWitness k q μ ν) (hk : 0 < k) (hq : k < q) :
    ∃ C > (0 : ℝ), ∀ (S : Schedule) n, S.contrast n μ ν ≤ C * S.orderBudget k n := by
  have hb : MatchBelow k μ ν := fun j hj => h.apart j (hj.trans hq) hj.ne
  obtain ⟨C, hC, hu⟩ := hb.record_bound hk
  refine ⟨C, hC, fun S n => ?_⟩
  rw [Schedule.contrast_range, Schedule.orderBudget, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold pooledWeight
  split
  · rw [effective, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hu _ _) (Nat.cast_nonneg _)
  rename_i ht
  rw [h.hidden (lt_of_not_ge ht), mul_zero, mul_zero]

end Rati.SLT.DiscountProbe.FreshPanel
