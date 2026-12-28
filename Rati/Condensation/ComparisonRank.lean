/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.JointComparison

/-!
# Integral comparisons have finite rank

Only finitely many tag vectors can occur under field automorphisms,
even when the source weights have infinitely many images.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E D : Type} [Fintype E] {σ : Law E} {q : D → ℝ}

def expansion (σ : Law E) (f : Aut × Aut → ℂ) :=
  ∃ (J : Type) (_ : Fintype J) (a b : J → sourceRing σ),
    ∀ i j, f (i,j) = ∑ k, act i (a k).val * act j (b k).val

theorem expansion.pure (a b : sourceRing σ) :
    expansion σ (fun z => act z.1 a.val * act z.2 b.val) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => b,by simp⟩

theorem expand_joint (w : joint σ) : expansion σ w.val := by
  obtain ⟨w,u⟩ := w
  change expansion σ w
  unfold joint at u
  induction u using Subring.closure_induction with
  | mem f h =>
    rcases h with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa only [Subring.coe_one,map_one,mul_one] using! expansion.pure (weight σ i) 1
    simpa only [Subring.coe_one,map_one,one_mul] using! expansion.pure 1 (weight σ i)
  | zero => exact ⟨Empty,inferInstance,isEmptyElim,isEmptyElim,by simp⟩
  | one => exact ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp⟩
  | neg f _ a =>
    obtain ⟨J,_,x,y,a⟩ := a
    refine ⟨J,inferInstance,-x,y,fun i j => ?_⟩
    simp only [Pi.neg_apply,a,← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by
      change _ = act i (-(x k).val) * _
      rw [map_neg,neg_mul]
  | add f g _ _ a b =>
    obtain ⟨J,_,x,y,a⟩ := a
    obtain ⟨K,_,v,u,b⟩ := b
    exact ⟨J ⊕ K,inferInstance,Sum.elim x v,Sum.elim y u,fun i j =>
      by simp [Fintype.sum_sum_type,a,b]⟩
  | mul f g _ _ a b =>
    obtain ⟨J,_,x,y,a⟩ := a
    obtain ⟨K,_,v,u,b⟩ := b
    refine ⟨J × K,inferInstance,fun z => x z.1 * v z.2,
      fun z => y z.1 * u z.2,fun i j => ?_⟩
    rw [Pi.mul_apply,a,b,sum_mul,Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by
      change _ = act i ((x k).val * (v l).val) * act j ((y k).val * (u l).val)
      rw [map_mul,map_mul,mul_mul_mul_comm]

def profile (q : D → ℝ) (i : Aut) (d : D) := act i (q d)

theorem Compares.finite (h : Compares σ q) : (Set.range (profile q)).Finite := by
  obtain ⟨W,w,p⟩ := h
  obtain ⟨J,_,a,b,v⟩ := expand_joint W
  let T := Set.range (profile q)
  choose g e using (fun y : T => y.property)
  let x : T → J → ℂ := fun i k => act (g i) (a k).val
  let f : T → (J → ℂ) →ₗ[ℂ] ℂ := fun i =>
    ∑ k, act (g i) (b k).val • LinearMap.proj k
  have l (i j : T) : f i (x j) = W.val (g j,g i) := by
    rw [v]
    simp [f,x,LinearMap.sum_apply,mul_comm]
  have r : LinearIndependent ℂ x := by
    refine LinearIndependent.of_pairwise_dual_eq_zero_one x f ?_ (fun i => (l i i).trans (w _))
    intro i j u
    rw [l]
    by_contra a
    exact u (Subtype.ext ((e i).symm.trans ((funext (p _ _ a)).symm.trans (e j))))
  exact r.finite

end Rati.Condensation.Law.Marginal.Arithmetic
