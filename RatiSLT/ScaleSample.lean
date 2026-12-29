/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordContrast
import RatiSLT.InterpolatedMoment

/-! # Measurements at repeated ratios of mismatch

Each multiplier selects a subcollection of periods in the history.
The selected contrasts are bounded by the full discrimination,
with no independence assumption between the subcollections.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {v : Fin q → ℝ}

/-- A collection of base mismatches with measurements at all the
specified multiples. The same period can serve several different
multipliers, but at most once per multiplier. -/
structure ScaleSample (S : Schedule) (k n : ℕ) {q : ℕ} (v : Fin q → ℝ) where
  size : ℕ
  base : Fin size → ℝ
  count : Fin size → ℕ
  index : Fin q → Fin size → Fin n
  positive : ∀ i, base i ∈ Ioc 0 1
  distinct : ∀ j, Function.Injective (index j)
  scale : ∀ j i, |S.d (index j i)| = v j * base i
  length : ∀ j i, width k ≤ S.m (index j i)
  people : ∀ j i, count i ≤ S.N (index j i)

variable (A : ScaleSample S k n v)

def ScaleSample.energy (l : ℕ) := ∑ i, (A.count i : ℝ) * (A.base i ^ l) ^ 2

theorem ScaleSample.energy_nonneg (l : ℕ) : 0 ≤ A.energy l :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem ScaleSample.one_node (j : Fin q) (μ ν : Population) :
    (∑ i, A.count i *
      (linkedMoment (v j * A.base i) (width k) μ - linkedMoment (v j * A.base i) (width k) ν) ^ 2)
      ≤ 2 * S.contrast n μ ν := by
  let f (a : Fin n) := (S.N a : ℝ) * recordContrast (S.m a) (S.d a) μ ν
  have hh : (∑ i, f (A.index j i)) ≤ S.contrast n μ ν := by
    rw [← Finset.sum_image (A.distinct j).injOn, Schedule.contrast_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (recordContrast_nonneg _ _ _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold f
  rw [← A.scale, mul_left_comm 2]
  have h := linked_discrimination (A.length j i) |S.d (A.index j i)| μ ν
  rw [recordContrast_abs] at h
  exact mul_le_mul (by exact_mod_cast A.people j i) h (sq_nonneg _) (Nat.cast_nonneg _)

theorem ScaleSample.response_bound (μ ν : Population) :
    ∑ i, A.count i * responseEnergy v (width k) (A.base i) μ ν ≤
      q * (2 * S.contrast n μ ν) := by
  simp only [responseEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _ => A.one_node j μ ν).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

end Rati.SLT.DiscountProbe.FreshPanel
