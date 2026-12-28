/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedRing
import Rati.Condensation.RecoverField

/-!
# Permanent signed scores and the source field

The integral comparison argument uses only the conditional
mean equations. In the other direction, one repeatable bit
supplies a generating set for the whole intersection.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {σ : Law E} {τ : Law F} {x : ℝ}

theorem field_of_signed (a : ∀ r, Signed σ r x) : x ∈ sourceField σ := by
  let q : sourceRing σ := ⟨x,(a 0).mem⟩
  have t (i) : second σ (weight σ i) - first σ (weight σ i) ∈ RingHom.ker (diagonal σ) := by
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    rfl
  have h (k : ℕ) : second σ q - first σ q ∈ RingHom.ker (diagonal σ) ^ k :=
    Ideal.pow_le_pow_right (Nat.le_succ k)
      ((a k).contact (q := q) (first σ) (second σ) t)
  obtain ⟨W,l,b⟩ := annihilator h
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at l
  apply Subfield.subset_closure
  refine ⟨q.property,W,fun i => congrFun l.symm i,fun i j u _ => ?_⟩
  have e : W.val (i,j) * (act j x - act i x) = 0 :=
    congrFun (congrArg Subtype.val b) (i,j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left u)).symm

theorem signed_of_split (a : (splitValues σ).Nonempty) (m : x ∈ sourceRing σ)
    (f : x ∈ sourceField σ) (r : ℕ) : Signed σ r x := by
  have h : Subring.closure (splitValues σ) ≤ signedRing σ r := by
    apply Subring.closure_le.mpr
    intro y t
    exact signed_of_event (t.2 r).choose_spec
  rw [split_ring a] at h
  exact h ⟨m,f⟩

theorem ring_of_push {z : F → E} (a : τ.Push σ z) : sourceRing σ ≤ sourceRing τ := by
  apply Subring.closure_le.mpr
  rintro _ ⟨i,rfl⟩
  change σ.p i ∈ sourceRing τ
  rw [← a i]
  classical
  exact sum_mem fun j _ => by
    split
    · exact (weight τ j).property
    exact zero_mem _

theorem field_mono (a : sourceRing σ ≤ sourceRing τ) : sourceField σ ≤ sourceField τ := by
  have t : joint σ ≤ joint τ := by
    apply Subring.closure_le.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (first τ ⟨σ.p i,a (weight σ i).property⟩).property
    exact (second τ ⟨σ.p i,a (weight σ i).property⟩).property
  apply Subfield.closure_le.mpr
  rintro x ⟨m,W,b,v⟩
  exact Subfield.subset_closure ⟨a m,⟨W.val,t W.property⟩,b,v⟩

end Rati.Condensation.Law.Marginal.Arithmetic
