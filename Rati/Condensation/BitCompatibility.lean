/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitFamily

/-!
# Pairwise compatibility suffices for a finite family of biases
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly
variable {S : Set (Law Bool)}

private theorem bit_inj : Function.Injective (fun σ : Law Bool => σ.p true) := by
  intro σ τ e
  change σ.p true = τ.p true at e
  have a : σ.p = τ.p := by
    apply ProbDist.ext
    funext i
    rw [← weight_prob σ, ← weight_prob τ,e]
  cases σ
  cases τ
  congr

/-- A common copying rule can work at only finitely many biases. -/
theorem CommonPair.finite (a : CommonPair S) : S.Finite := by
  obtain ⟨Q,t,h⟩ := (common_bit_iff S).mp a
  have y : Q ≠ 0 := fun u => t.left.ne_zero (by rw [u,eval_zero])
  have w := (Polynomial.map_ne_zero_iff
    (show Function.Injective (algebraMap ℤ ℝ) by
      intro x y e
      simpa using e)).mpr y
  apply Set.Finite.of_finite_image _ bit_inj.injOn
  refine (finite_setOfPred_isRoot w).subset ?_
  rintro _ ⟨σ,c,rfl⟩
  have v := h σ c
  rwa [aeval_def,eval₂_eq_eval_map] at v

private theorem combine (u : S.Finite)
    (h : ∀ σ ∈ S, ∀ τ ∈ S, CommonPair {σ, τ}) :
    ∃ Q : ℤ[X], Passes Q ∧ (∀ μ ∈ S, aeval (μ.p true) Q = 0) ∧
      ∀ R : ℤ[X], (∀ μ ∈ S, ∃ A : ℤ[X], aeval (μ.p true) A = 0 ∧ IsCoprime R A) →
        IsCoprime R Q := by
  induction S, u using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,⟨by simp,by simp,isCoprime_one_left⟩,by simp,fun _ _ => isCoprime_one_right⟩
  | @insert σ S _ _ ih =>
    obtain ⟨Q,t,b,v⟩ := ih fun x i y j =>
      h x (Set.mem_insert_of_mem _ i) y (Set.mem_insert_of_mem _ j)
    have a : σ ∈ insert σ S := Set.mem_insert _ _
    have y (R : ℤ[X]) (w : ∀ μ ∈ insert σ S,
        ∃ A : ℤ[X], aeval (μ.p true) A = 0 ∧ IsCoprime R A) :
        IsCoprime R Q := v R fun μ l => w μ (Set.mem_insert_of_mem _ l)
    by_cases e : aeval (σ.p true) Q = 0
    · exact ⟨Q,t,Set.forall_mem_insert.mpr ⟨e,b⟩,y⟩
    obtain ⟨n,l,q⟩ := h σ a σ a
    obtain ⟨A,i,z,w⟩ := (bit_pair_iff σ).mp ⟨n,l,q.supply (by simp)⟩
    have c : IsCoprime A Q := by
      apply v
      intro τ j
      have d : aeval (τ.p true) A ≠ 0 := by
        intro r
        obtain ⟨R,u⟩ := int_dvd i r (b τ j)
        exact e (by rw [u,map_mul,z,zero_mul])
      obtain ⟨H,k,o⟩ := (common_bit_iff _).mp (h σ a τ (Set.mem_insert_of_mem _ j))
      obtain ⟨R,rfl⟩ := int_dvd i z (o σ (by simp))
      exact ⟨R,(mul_eq_zero.mp ((map_mul _ _ _).symm.trans (o τ (by simp)))).resolve_left d,
        k.factor.2⟩
    refine ⟨A * Q,passes_mul_iff.mpr ⟨w,t,c⟩,?_,fun R f => ?_⟩
    · refine Set.forall_mem_insert.mpr ⟨by rw [map_mul,z,zero_mul],fun μ j => ?_⟩
      rw [map_mul,b μ j,mul_zero]
    obtain ⟨H,r,k⟩ := f σ a
    exact (k.of_isCoprime_of_dvd_right (int_dvd i z r)).mul_right (y R f)

/-- For a finite list of possible laws it is enough that every
two can share some rule, allowing a different rule for each pair.
Repeated entries include the individual tests. -/
theorem common_iff_pairwise :
    CommonPair S ↔ S.Finite ∧ ∀ σ ∈ S, ∀ τ ∈ S, CommonPair {σ, τ} := by
  constructor
  · intro a
    obtain ⟨Q,t,h⟩ := (common_bit_iff S).mp a
    refine ⟨a.finite,fun σ s τ b => (common_bit_iff _).mpr ⟨Q,t,?_⟩⟩
    exact Set.forall_mem_insert.mpr ⟨h σ s,Set.forall_mem_singleton.mpr (h τ b)⟩
  rintro ⟨l,k⟩
  obtain ⟨Q,t,h,_⟩ := combine l k
  exact (common_bit_iff S).mpr ⟨Q,t,h⟩

end Rati.Condensation.TwoReader.Experiment
