/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularAffinity
import Rati.Learning.TriangularScore
import RatiSLT.ReflectedModulus
import RatiSLT.RetainedVotes

/-! # Triangular discrimination of a retained record

A change in the sign of the mismatch only relabels records. Any
short parity measurement gives a lower bound on discrimination.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}

/-- Discrimination of two possible laws of one person's record. -/
def recordContrast (m : ℕ) (d : ℝ) (μ ν : Population) :=
  ((records m d).population μ).triangular ((records m d).population ν)

theorem recordContrast_nonneg (m : ℕ) (d : ℝ) (μ ν : Population) :
    0 ≤ recordContrast m d μ ν := ProbDist.triangular_nonneg _ _

theorem recordContrast_eq_zero
    (h : (records m d).population μ = (records m d).population ν) :
    recordContrast m d μ ν = 0 := by
  simp [recordContrast, h, ProbDist.triangular, Rati.Math.Triangular.term_self]

theorem recordContrast_zero (m : ℕ) (μ ν : Population) : recordContrast m 0 μ ν = 0 := by
  apply recordContrast_eq_zero
  ext w
  change (∫ x, (choice (0 * x.val)).iid m w ∂(μ : Measure Signal)) =
    ∫ x, (choice (0 * x.val)).iid m w ∂(ν : Measure Signal)
  simp

theorem recordContrast_empty (d : ℝ) (μ ν : Population) : recordContrast 0 d μ ν = 0 := by
  apply recordContrast_eq_zero
  ext w
  change (∫ x, (choice (d * x.val)).iid 0 w ∂(μ : Measure Signal)) =
    ∫ x, (choice (d * x.val)).iid 0 w ∂(ν : Measure Signal)
  simp [ProbDist.iid_apply]

theorem recordContrast_neg (m : ℕ) (d : ℝ) (μ ν : Population) :
    recordContrast m (-d) μ ν = recordContrast m d μ ν := by
  have he (ρ : Population) (w : Row m) :
      (records m (-d)).population ρ (flipRow m w) = (records m d).population ρ w := by
    apply integral_congr_ae
    filter_upwards with x
    change (choice (-d * x.val)).iid m (flipRow m w) = (choice (d * x.val)).iid m w
    rw [neg_mul, ProbDist.iid_apply, ProbDist.iid_apply]
    exact Finset.prod_congr rfl fun i _ => flip_choice _ (w i)
  exact ProbDist.triangular_reindex _ _ _ _ (flipRow m) (he μ) (he ν)

theorem recordContrast_abs (m : ℕ) (d : ℝ) (μ ν : Population) :
    recordContrast m |d| μ ν = recordContrast m d μ ν := by
  rcases abs_choice d with hd | hd
  · rw [hd]
  rw [hd, recordContrast_neg]

theorem linked_discrimination (hj : j ≤ m) (d : ℝ) (μ ν : Population) :
    (linkedMoment d j μ - linkedMoment d j ν) ^ 2 ≤ 2 * recordContrast m d μ ν := by
  obtain ⟨b, hb⟩ := linked_table hj
  rw [← hb _ μ, ← hb _ ν, voteMean_sign, voteMean_sign]
  apply ProbDist.triangular_bounded
  intro w
  cases b w <;> norm_num [DiscountProbe.sign]

theorem Schedule.contrast_range (S : Schedule) (n : ℕ) (μ ν : Population) :
    S.contrast n μ ν = ∑ i ∈ Finset.range n,
      S.N i * recordContrast (S.m i) (S.d i) μ ν := by
  rw [contrast_eq, ← Fin.sum_univ_eq_sum_range]
  rfl

end Rati.SLT.DiscountProbe.FreshPanel
