/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Simulation
import Rati.Math.FiniteSeparation

/-!
# A single simulator for a convex family of decision tests
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math Set

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (K : Channel X Y ℝ) (L : Channel X Z ℝ)

section
variable [DecidableEq Y] [DecidableEq Z] (p : ProbDist (Y → Z) ℝ)

/-- Draw a decision rule once, then apply it to the observation. -/
def lottery : Channel Y Z ℝ := ⟨fun y => p.map fun d => d y⟩

theorem lottery_score (u : X → Z → ℝ) :
    ((lottery p).comp K).score u = p.expect (K.payoff u) := by
  change (∑ x, ((K x).bind fun y => p.map fun d => d y).expect (u x)) = _
  simp only [ProbDist.expect_bind,ProbDist.expect_map]
  simp only [payoff,score,ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Y → Z))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm (p _)]

end

/-- Score is affine in the payoff table. -/
theorem score_mix (u v : X → Y → ℝ) (a b : ℝ) :
    K.score (a • u + b • v) = a * K.score u + b * K.score v := by
  simp only [score,ProbDist.expect,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

/-- Allow a different rule for every test. If the family is convex,
a single stochastic conversion matches the target on the entire
family up to the same additive tolerance. -/
theorem convex_tests [Nonempty Z] {U : Set (X → Z → ℝ)} (h : Convex ℝ U) (ε : ℝ) :
    (∀ u ∈ U, ∃ d, L.score u ≤ K.payoff u d + ε) ↔
      ∃ G : Channel Y Z ℝ, ∀ u ∈ U, L.score u ≤ (G.comp K).score u + ε := by
  classical
  refine ⟨fun t => ?_,?_⟩
  · let f (u : X → Z → ℝ) (d : Y → Z) := K.payoff u d + ε - L.score u
    have c : Convex ℝ (f '' U) := by
      rintro _ ⟨u,g,rfl⟩ _ ⟨v,r,rfl⟩ a b x y e
      refine ⟨_,h g r x y e,?_⟩
      funext d
      have k : K.payoff (a • u + b • v) d = a * K.payoff u d + b * K.payoff v d :=
        score_mix K (fun i z => u i (d z)) (fun i z => v i (d z)) a b
      simp only [f,k,score_mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination -ε * e
    have g : ∀ v ∈ f '' U, ∃ d, 0 ≤ v d := by
      rintro _ ⟨u,r,rfl⟩
      obtain ⟨d,k⟩ := t u r
      exact ⟨d,sub_nonneg.mpr k⟩
    obtain ⟨w,p,r,b⟩ := mixture_of_nonneg c g
    let l : ProbDist (Y → Z) ℝ := ⟨w,p,r⟩
    refine ⟨lottery l,fun u k => ?_⟩
    have a : 0 ≤ l.expect (f u) := b _ (mem_image_of_mem f k)
    simp only [f,ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const,sub_nonneg] at a
    rwa [lottery_score]
  rintro ⟨G,c⟩ u a
  obtain ⟨d,b⟩ := deterministic G K u
  exact ⟨d,(c u a).trans (add_le_add_left b _)⟩

end Rati.Learning.Channel
