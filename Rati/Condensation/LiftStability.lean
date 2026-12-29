/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.SignedLift
import Rati.Condensation.ChargeRemainder

/-!
# Quadratic control of a signed lift

A signed lift is a genuine law sufficiently near the reference
distribution. A single constant controls both its discrepancy
and the cost of falling outside the positive region.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

open Relative TwoReader.Histogram ProbDist

variable {E F : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F} {p : F → E}
    {K : E → F → ℝ}

theorem shift_square (μ : Law E) (q : ProbDist E ℝ) (f : E → ℝ) :
    (q.expect f - μ.p.expect f)^2 ≤ chi q.prob μ.p.prob * μ.p.expect (fun a => f a ^ 2) := by
  simp only [ProbDist.expect,← Finset.sum_sub_distrib,chi]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun a _ => div_nonneg (sq_nonneg _) (μ.p.nonneg _))
    (fun a _ => mul_nonneg (μ.p.nonneg _) (sq_nonneg _)) ?_
  intro a _
  have h := μ.pos a
  exact le_of_eq (by field_simp)

namespace SignedLift

def normBound (μ : Law E) (ν : Law F) (K : E → F → ℝ) :=
  ∑ b, μ.p.expect (fun a => K a b ^ 2) / (ν.p b)^2

theorem normBound_nonneg (μ : Law E) (ν : Law F) (K : E → F → ℝ) :
    0 ≤ normBound μ ν K :=
  Finset.sum_nonneg fun _ _ => div_nonneg
    (Finset.sum_nonneg fun _ _ => mul_nonneg (μ.p.nonneg _) (sq_nonneg _)) (sq_nonneg _)

def lift (K : E → F → ℝ) (q : ProbDist E ℝ) (b : F) := q.expect (fun a => K a b)

theorem eval (K : E → F → ℝ) (q : ProbDist E ℝ) (f : F → ℝ) :
    ∑ b, lift K q b * f b = q.expect (fun a => ∑ b, K a b * f b) := by
  rw [expect_sum _ (fun b a => K a b * f b)]
  simp only [expect_mul_const,lift]

theorem project (k : SignedLift μ ν p K) (q : ProbDist E ℝ) (g : E → ℝ) :
    ∑ b, lift K q b * g (p b) = q.expect g := by
  simpa only [comp_apply,k.projects] using eval K q (g ∘ p)

theorem valid (k : SignedLift μ ν p K) {q : ProbDist E ℝ} (j : ∀ b, 0 < lift K q b) :
    ∃ (ρ : Law E) (ξ : Law F), ρ.p = q ∧ ξ.p.prob = lift K q ∧ ξ.Push ρ p := by
  classical
  have tot : ∑ b, lift K q b = 1 := by simpa using k.project q (fun _ => 1)
  let ξ : Law F := ⟨⟨_,fun b => (j b).le,tot⟩,j⟩
  have eq (a : E) : ξ.mass p a = q a := by
    simpa [Law.mass,ξ,ProbDist.expect,mul_ite] using k.project q (fun x => if x = a then 1 else 0)
  have pos (a : E) : 0 < q a := by
    obtain ⟨b,rfl⟩ := (show Surjective p from by
      intro a
      by_contra miss
      have s := k.projects a (fun x => if x = a then 1 else 0)
      simp [not_exists.mp miss] at s) a
    exact (ξ.mass_pos p b).trans_eq (eq _)
  exact ⟨⟨q,pos⟩,ξ,rfl,rfl,eq⟩

theorem stable (k : SignedLift μ ν p K) (q : ProbDist E ℝ) :
    let B := normBound μ ν K * chi q.prob μ.p.prob
    (∃ (ρ : Law E) (ξ : Law F), ρ.p = q ∧ ξ.p.prob = lift K q ∧ ξ.Push ρ p ∧
      chi ξ.p.prob ν.p.prob ≤ B) ∨ 1 ≤ B := by
  let t (b : F) := (lift K q b - ν.p b)^2 / (ν.p b)^2
  have a : ∑ b, t b ≤ normBound μ ν K * chi q.prob μ.p.prob := by
    rw [normBound,Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have m := shift_square μ q (fun a => K a b)
    rw [k.center,mul_comm] at m
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right m (sq_nonneg _)
  by_cases pos : ∀ b, 0 < lift K q b
  · obtain ⟨ρ,ξ,j,u,v⟩ := k.valid pos
    left
    refine ⟨ρ,ξ,j,u,v,?_⟩
    rw [u]
    exact (Finset.sum_le_sum fun b _ => div_le_div_of_nonneg_left (sq_nonneg _)
      (pow_pos (ν.pos b) 2) (sq_le (ν.p.nonneg _) (ν.p.le_one _))).trans a
  push Not at pos
  obtain ⟨b,g⟩ := pos
  right
  refine le_trans ?_ ((Finset.single_le_sum (f:=t)
    (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ b)).trans a)
  unfold t
  rw [le_div_iff₀ (pow_pos (ν.pos b) 2),one_mul,sub_sq_comm]
  exact pow_le_pow_left₀ (ν.p.nonneg _) (by linarith only [g]) 2

end SignedLift
end Rati.Condensation.Law
