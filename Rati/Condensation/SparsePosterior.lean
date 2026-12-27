/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalSlice

/-!
# A small set of signals preserves many posterior tests

Thin a mixture of conditional laws. Keep the marginal of each
test exactly while retaining any pointwise cap common to the
conditional laws.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {A U Q I X : Type} [Fintype A] [Fintype I] [Fintype X]
    (μ : Law A) (z : A → U) (q : A → Q) (x : I → U → X) {R : U → ℝ}

theorem sparse_posterior
    (b : ∀ u i, μ.mass (fun w => (z w, q w)) (u, q i) ≤ R u * μ.mass q (q i)) :
    ∃ (F J : Type) (_ : Fintype F) (_ : Fintype J) (ν : Law F) (e : F → A) (j : F → J),
      Fintype.card J ≤ Fintype.card I * Fintype.card X + 1 ∧
      Function.FactorsThrough (q ∘ e) j ∧
      (∀ i, ν.SameLaw (x i ∘ z ∘ e) μ (x i ∘ z)) ∧ ∀ u, ν.mass (z ∘ e) u ≤ R u := by
  classical
  obtain ⟨K,ik,w,B,ib,σ,p,h,d,_⟩ := μ.decompose q
  let g := fun k a => p ⟨k,a⟩
  let tests := fun k (a : Option (I × X)) =>
    match a with
    | none => (1:ℝ)
    | some (i,t) => (σ k).mass (x i ∘ z ∘ g k) t
  obtain ⟨J,ij,s,v,size,pos,mom,_⟩ := sparsify tests (fun _ => 0) none (fun _ => rfl)
    w.p w.pos
  let τ : Law J := ⟨⟨v,fun a => (pos a).le,by simpa [tests,w.p.sum_eq_one] using mom none⟩,pos⟩
  let ν := τ.compound (fun j => σ (s j))
  let e := fun a : (Σ j, B (s j)) => g (s a.1) a.2
  refine ⟨_,J,inferInstance,ij,ν,e,Sigma.fst,by simpa using size,?_,?_,?_⟩
  · intro a b u
    exact (d _ _).mpr (congrArg s u)
  · intro i t
    rw [← h.mass,compound_mass,compound_mass]
    exact mom (some (i,t))
  intro u
  have low (k) : (σ k).mass (z ∘ g k) u ≤ R u := by
    obtain ⟨a⟩ := (σ k).nonempty
    have c := (compound_slice h d k).pair z a u
    exact le_of_mul_le_mul_left
      (c.symm.trans_le ((b _ _).trans_eq (mul_comm _ _))) (μ.mass_pos q (g k a))
  rw [compound_mass]
  exact (τ.p.expect_mono (g := fun _ => R u) (fun i => low (s i))).trans_eq (τ.p.expect_const _)

/-- First fix a coarser output with at least average uncertainty.
Within this output at most one more private label than the number
of tested masses suffices. -/
theorem coarse_posterior {D : Type} (t : A → D) (l : Function.FactorsThrough t q)
    (b : ∀ u i, μ.mass (fun w => (z w, q w)) (u, q i) ≤ R u * μ.mass q (q i)) :
    ∃ (F J : Type) (_ : Fintype F) (_ : Fintype J) (ν : Law F) (e : F → A) (j : F → J),
      Fintype.card J ≤ Fintype.card I * Fintype.card X + 1 ∧
      Function.FactorsThrough (q ∘ e) j ∧ (∀ a c, t (e a) = t (e c)) ∧
      (∑ i, μ.given (x i ∘ z) t) ≤ ∑ i, ν.H (x i ∘ z ∘ e) ∧
      ∀ u, ν.mass (z ∘ e) u ≤ R u := by
  obtain ⟨K,ik,w,B,ib,σ,p,h,d,u⟩ := μ.decompose t
  let g := fun k a => p ⟨k,a⟩
  let score := fun k => ∑ i, (σ k).H (x i ∘ z ∘ g k)
  have : Nonempty K := w.nonempty
  obtain ⟨k,_,a⟩ := Finset.exists_max_image _ score Finset.univ_nonempty
  have m : (∑ i, μ.given (x i ∘ z) t) ≤ score k := by
    have b' : w.p.expect score ≤ score k :=
      (w.p.expect_mono (g := fun _ => score k) (fun j => a j (Finset.mem_univ j))).trans_eq
        (w.p.expect_const _)
    refine le_trans ?_ b'
    simp_rw [u (x _ ∘ z),ProbDist.expect,score,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact le_rfl
  have c := compound_slice h d k
  obtain ⟨F,J,i,j,ν,e,v,s,r,mom,f⟩ :=
    (σ k).sparse_posterior (z ∘ g k) (q ∘ g k) x (c.cap z l b)
  refine ⟨F,J,i,j,ν,g k ∘ e,v,s,r,fun a b => c.same _ _,m.trans_eq ?_,f⟩
  exact Finset.sum_congr rfl fun i _ => (mom i).entropy.symm

end Rati.Condensation.Law
