/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SingleCollision
import Rati.Learning.PanelScaling

/-! # A finite lower bound independent of the last panel size

The last panel might contain arbitrarily many people. If two
populations agree on its law then only previous observations
can separate them. Mixing those populations symmetrically gives
a mean discrepancy a specified fraction of the original one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}

def census (N : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, N i

theorem census_succ (N : ℕ → ℕ) (n : ℕ) :
    census N (n+1) = census N n + N n := Finset.sum_range_succ _ _

theorem contrast_ceiling (S : Schedule) (n : ℕ) (μ ν : Population) :
    S.contrast n μ ν ≤ 2 * (census S.N n : ℝ) := by
  rw [Schedule.contrast_eq, census, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (ProbDist.triangular_le_two _ _) (Nat.cast_nonneg _)

theorem contrast_preserved
    (h : (records (S.m n) (S.d n)).population μ = (records (S.m n) (S.d n)).population ν) :
    S.contrast (n+1) μ ν = S.contrast n μ ν := by
  rw [Schedule.contrast_eq, Schedule.contrast_eq, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, h]
  simp [ProbDist.triangular, Rati.Math.Triangular.term_self]

theorem collision_lower (N : ℕ → ℕ) (hd : 0 < D n) :
    noiseScale (2 * census N n) * responseGap (D n) ≤
      (oneSign N D).modulus (n+1) (moment 1) := by
  obtain ⟨μ, ν, he, hh⟩ := response_collision hd
  let S := oneSign N D
  have h₀ : 0 ≤ 2 * (census N n : ℝ) := by positivity
  have h : S.contrast (n+1) μ ν ≤ 2 * census N n :=
    (contrast_preserved (S := S) (n := n) (μ := μ) (ν := ν) he).trans_le
      (contrast_ceiling S n μ ν)
  have ht : noiseScale (2 * census N n) ^ 2 * S.contrast (n+1) μ ν ≤ 1 := by
    rw [noiseScale_sq h₀, inv_mul_le_iff₀ (by positivity : 0 < 1+2 * (census N n : ℝ))]
    linarith only [h]
  rw [← hh]
  let _ : Nonempty Population := ⟨neutral⟩
  exact modulus_scaled (x := μ) (y := ν) (S.person_continuous _) (S.person_affine _)
    (continuous_moment _) (affine_mean (power_integrable _))
    ⟨(noiseScale_pos h₀).le, noiseScale_le h₀⟩ ht

end Rati.SLT.DiscountProbe.FreshPanel
