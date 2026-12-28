/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EmbeddingWeights

/-!
# A separate budget of source factors at each slot

A form is an integer combination of pure products. The finite
list of allowed factors is the same at every slot. Only the
number of factors meeting one slot affects its moment list.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open scoped Pointwise
open Consensus
variable {I V J : Type} [Fintype V] {A : Set ℝ} {i : I → Aut} {b c : V → ℕ}
    {f g : (V → I) → ℂ}

def products (A : Set ℝ) (n : ℕ) := (insert (1 : ℝ) A) ^ n

theorem products_finite (s : A.Finite) (n : ℕ) : (products A n).Finite := by
  unfold products
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n h => rw [pow_succ]; exact h.mul (s.insert _)

theorem products_ring {R : Subring ℝ} (s : A ⊆ R) (n : ℕ) : products A n ⊆ R := by
  unfold products
  induction n with
  | zero => rw [pow_zero]; exact Set.singleton_subset_iff.mpr R.one_mem
  | succ n h =>
    rw [pow_succ]
    rintro _ ⟨x,u,y,t,rfl⟩
    exact R.mul_mem (h u) (Set.insert_subset R.one_mem s t)

def pureTerm (i : I → Aut) (a : V → ℝ) (x : V → I) := ∏ v, act (i (x v)) (a v)

def forms (A : Set ℝ) (i : I → Aut) (b : V → ℕ) : Submodule ℤ ((V → I) → ℂ) :=
  Submodule.span ℤ {f | ∃ a : V → ℝ, (∀ v, a v ∈ products A (b v)) ∧ pureTerm i a = f}

namespace forms

theorem term {a : V → ℝ} (l : ∀ v, a v ∈ products A (b v)) :
    pureTerm i a ∈ forms A i b := Submodule.subset_span ⟨_,l,rfl⟩

theorem mono (l : b ≤ c) : forms A i b ≤ forms A i c := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,u,rfl⟩
  exact term fun v => Set.pow_subset_pow_right (Set.mem_insert _ _) (l v) (u v)

theorem one : (fun _ => 1) ∈ forms A i b := by
  have w : pureTerm i (fun _ : V => 1) = fun _ => 1 := by funext x; simp [pureTerm]
  rw [← w]
  exact term fun v => Set.one_mem_pow (Set.mem_insert _ _)

theorem mul (h : f ∈ forms A i b) (k : g ∈ forms A i c) :
    (fun x => f x * g x) ∈ forms A i (fun v => b v + c v) := by
  unfold forms at h k
  induction h using Submodule.span_induction with
  | zero => simp only [Pi.zero_apply,zero_mul]; exact (forms ..).zero_mem
  | add f y _ _ a d =>
    simp only [Pi.add_apply,add_mul]
    exact (forms ..).add_mem a d
  | smul n y _ a =>
    simp only [Pi.smul_apply,smul_mul_assoc]
    exact (forms ..).smul_mem n a
  | mem f h =>
    obtain ⟨a,w,rfl⟩ := h
    induction k using Submodule.span_induction with
    | zero => simp only [Pi.zero_apply,mul_zero]; exact (forms ..).zero_mem
    | add g y _ _ a d =>
      simp only [Pi.add_apply,mul_add]
      exact (forms ..).add_mem a d
    | smul n y _ r =>
      simp only [Pi.smul_apply,mul_smul_comm]
      exact (forms ..).smul_mem n r
    | mem g h =>
      obtain ⟨d,u,rfl⟩ := h
      have e : (fun x => pureTerm i a x * pureTerm i d x) =
          pureTerm i (fun v => a v * d v) := by
        funext x
        simp only [pureTerm,map_mul,prod_mul_distrib]
      rw [e]
      exact term fun v => by rw [products,pow_add]; exact Set.mul_mem_mul (w v) (u v)

theorem sum {s : Finset J} {F : J → (V → I) → ℂ}
    (h : ∀ j ∈ s, F j ∈ forms A i b) :
    (fun x => ∑ j ∈ s, F j x) ∈ forms A i b := by
  rw [show (fun x => ∑ j ∈ s, F j x) = ∑ j ∈ s, F j by funext x; rw [Finset.sum_apply]]
  exact (forms ..).sum_mem h

theorem prod {s : Finset J} {F : J → (V → I) → ℂ} {B : J → V → ℕ}
    (h : ∀ j ∈ s, F j ∈ forms A i (B j)) :
    (fun x => ∏ j ∈ s, F j x) ∈ forms A i (fun v => ∑ j ∈ s, B j v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact one
  | @insert j s l ih =>
    simp only [prod_insert l,sum_insert l]
    exact mul (h j (mem_insert_self _ _)) (ih fun g u => h g (mem_insert_of_mem u))

theorem slot [DecidableEq V] (v : V) {a : ℝ} (h : a ∈ A) :
    (fun x => act (i (x v)) a) ∈ forms A i (fun j => if v = j then 1 else 0) := by
  let z (w : V) := if v = w then a else 1
  have e : (fun x => act (i (x v)) a) = pureTerm i z := by
    funext x
    rw [pureTerm,prod_eq_single v]
    · simp [z]
    · exact fun w _ m => by simp [z,m.symm]
    simp
  rw [e]
  exact term fun w => by by_cases u : v = w <;> simp [z,u,products,h]

end forms

end Rati.Condensation.Law.Marginal.Arithmetic
