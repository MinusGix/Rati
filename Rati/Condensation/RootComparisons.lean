/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ConsensusPolynomial
public import Rati.Condensation.BitConjugates

/-!
# Transport the diagonal multiplier to all pairs of conjugates

A multiplier over ℤ[p] gives a single polynomial comparison that
works at every two roots of the same irreducible polynomial.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial BitPoly

variable {Q H : ℤ[X]} {p : ℝ} {I D : Type} {z : I → ℂ}

theorem root_map (i : Irreducible Q) (u : aeval p Q = 0)
    {a : ℂ} (h : aeval a Q = 0) :
    ∃ f : biasRing p →+* ℂ, ∀ P, f (atBias p P) = aeval a P := by
  let g := (aeval a : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
  have e : RingHom.ker (atBias p) ≤ RingHom.ker g := by
    intro P k
    obtain ⟨V,rfl⟩ := int_dvd i u (H := P) (congrArg Subtype.val (RingHom.mem_ker.mp k))
    exact RingHom.mem_ker.mpr (show aeval a (Q * V) = 0 by rw [map_mul,h,zero_mul])
  let v := (atBias p).liftOfSurjective (atBias_surjective p) (C := ℂ) ⟨g,e⟩
  have r : v.comp (atBias p) = g := RingHom.liftOfSurjective_comp _ _ _
  exact ⟨v,fun P => DFunLike.congr_fun r P⟩

theorem compare_root (i : Irreducible Q) (u : aeval p Q = 0)
    (a : ∀ j, aeval (z j) Q = 0) (b : Diagonal Q p H) :
    ∃ W : I → I → ℂ, PairForm z W ∧ (∀ j, W j j = 1) ∧
      ∀ j k, W j k ≠ 0 → aeval (z j) H = aeval (z k) H := by
  choose f e using fun j => root_map i u (a j)
  have l (j k) (P : ℤ[X]) : eval (z k) ((over p P).map (f j)) = aeval (z k) P := by
    rw [over,Polynomial.map_map,RingHom.ext_int ((f j).comp (algebraMap ℤ (biasRing p)))
      (algebraMap ℤ ℂ),eval_map,aeval_def]
  have t (A : (biasRing p)[X]) : PairForm z (fun j k => eval (z k) (A.map (f j))) := by
    induction A using Polynomial.induction_on' with
    | add P R v w => simp only [Polynomial.map_add,eval_add]; exact v.add w
    | monomial n c =>
      obtain ⟨P,rfl⟩ := atBias_surjective p c
      simp only [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_C,
        map_X,eval_mul,eval_pow,eval_X,eval_C,e]
      exact ((PairForm.left z).poly P).mul ((PairForm.right z).pow n)
  obtain ⟨A,d,B,r⟩ := b
  refine ⟨_,t A,fun j => ?_,fun j k w => ?_⟩
  · have x : f j (atBias p X) = z j := (e j X).trans (aeval_X _)
    exact (congrArg (fun y => eval y (A.map (f j))) x.symm).trans
      ((eval_map_apply _ _).trans (by rw [d,map_one]))
  have h := congrArg (fun P : (biasRing p)[X] => eval (z k) (P.map (f j))) r
  simp only [Polynomial.map_mul,Polynomial.map_sub,map_C,eval_mul,eval_sub,eval_C,l,e,
    a k,zero_mul] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left w)).symm

theorem comparable_of_diagonal [Finite D] (i : Irreducible Q) (u : aeval p Q = 0)
    (a : ∀ j, aeval (z j) Q = 0) {P : D → ℤ[X]} (b : ∀ d, Diagonal Q p (P d)) :
    Comparable z (fun j d => aeval (z j) (P d)) := by
  let := Fintype.ofFinite D
  choose W c v l using fun d => compare_root i u a (b d)
  refine ⟨fun d => (PairForm.left z).poly _,_,PairForm.prod (F := W) (s := univ)
    (fun d _ => c d),fun j => prod_eq_one fun d _ => v d j,fun j k g => ?_⟩
  exact funext fun d => l d j k (prod_ne_zero_iff.mp g d (mem_univ _))

end Rati.Condensation.Law.Marginal.Consensus
