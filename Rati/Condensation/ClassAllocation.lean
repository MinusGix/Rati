/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MassClasses

/-!
# Allocating integer counts within each probability class

Classes combine atoms of equal mass, independently of which word
histograms produced them.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {X D : Type} [Fintype X] [Fintype D]

/-- Realize any nonnegative integer allocation with the right row sums. -/
theorem allocate (μ : Law X) (c : ℝ → D → ℤ) (h : ∀ z d, 0 ≤ c z d)
    (s : ∀ z, ∑ d, c z d = (cell μ z).card) :
    ∃ f : X → D, ∀ d, μ.mass f d = ∑ z ∈ univ.image μ.p, z * (c z d : ℝ) := by
  classical
  let T := Set.range μ.p.prob
  let u := Set.rangeFactorization μ.p.prob
  let A (z : T) := Σ d, Fin (c z.val d).toNat
  let B (z : T) := {w // u w = z}
  have size (z : T) : Fintype.card (A z) = Fintype.card (B z) := by
    have e : univ.filter (fun w => u w = z) = cell μ z.val := by
      ext w
      simp only [mem_filter,mem_univ,true_and,mem_cell,Subtype.ext_iff]
      rfl
    dsimp [A,B]
    rw [Fintype.card_sigma,Fintype.card_subtype,e]
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_sum,Fintype.card_fin,Int.toNat_of_nonneg (h _ _),s]
  let e (z : T) : A z ≃ B z := Fintype.equivOfCardEq (size z)
  let g := (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u)
  let f := fun w => (g.symm w).2.1
  refine ⟨f,fun d => ?_⟩
  rw [mass,← Equiv.sum_comp g,Fintype.sum_sigma,sum_subtype _
    (fun a => (show a ∈ univ.image μ.p ↔ a ∈ T by simp [T,Set.mem_range]))]
  refine sum_congr rfl fun z _ => ?_
  have q (x : A z) : μ.p (g ⟨z,x⟩) = z.val := congrArg Subtype.val (e z x).property
  have t (x : A z) : f (g ⟨z,x⟩) = x.1 := by
    unfold f
    rw [g.symm_apply_apply]
  simp only [q,t,A]
  rw [Fintype.sum_sigma,sum_eq_single d]
  · simp only [ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (h _ _),mul_comm]
  · intro i _ v
    simp [v]
  simp

theorem total_counts (μ : Law X) :
    ∑ z ∈ univ.image μ.p, z * ((cell μ z).card:ℝ) = 1 := by
  simpa only [count_one,Int.cast_natCast,Int.cast_one,ProbDist.expect_const] using
    weighted_counts μ (fun _ => 1)

theorem class_pos (μ : Law X) (z : ℝ) (h : z ∈ univ.image μ.p) : 0 < z := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact μ.pos _

end Rati.Condensation.Law.Marginal.Arithmetic
