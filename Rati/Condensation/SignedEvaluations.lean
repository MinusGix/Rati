/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BinaryGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Two polynomial evaluations with bounded coefficients

Keep a list of dyadic monomials together with a degree bound and a
bound on their total absolute weight. Adding the two evaluations
eliminates the odd powers, leaving a polynomial in the square.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal
open Finset

/-- Evaluations at p and -p. Repeated degrees are permitted. -/
def SignedEvaluations (p : ℝ) (d b : ℕ) (M x y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℝ) (j : I → ℕ),
    (∀ i, OnGrid b (a i)) ∧ (∀ i, j i ≤ d) ∧ ∑ i, |a i| ≤ M ∧
    x = ∑ i, a i * p ^ j i ∧ y = ∑ i, a i * (-p) ^ j i

namespace SignedEvaluations

variable {p M N x y v w : ℝ} {d k b c n : ℕ}

theorem term {a : ℝ} (h : OnGrid b a) (s : k ≤ d) (l : |a| ≤ M) :
    SignedEvaluations p d b M (a * p ^ k) (a * (-p) ^ k) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => k, fun _ => h, fun _ => s,
    by simpa using l, by simp, by simp⟩

theorem const (h : OnGrid b x) (l : |x| ≤ M) : SignedEvaluations p d b M x x := by
  simpa using term (p := p) h (Nat.zero_le d) l

theorem add (a : SignedEvaluations p d b M x y) (h : SignedEvaluations p d b N v w) :
    SignedEvaluations p d b (M + N) (x + v) (y + w) := by
  obtain ⟨I,_,f,j,u,t,l,rfl,rfl⟩ := a
  obtain ⟨J,_,g,k,q,s,m,rfl,rfl⟩ := h
  refine ⟨I ⊕ J,inferInstance,Sum.elim f g,Sum.elim j k,
    fun i => Sum.rec u q i, fun i => Sum.rec t s i,?_,?_,?_⟩
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using! add_le_add l m
  · simp [Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type]

theorem mul (a : SignedEvaluations p d b M x y) (h : SignedEvaluations p k c N v w) :
    SignedEvaluations p (d+k) (b+c) (M*N) (x*v) (y*w) := by
  obtain ⟨I,_,f,j,u,t,l,rfl,rfl⟩ := a
  obtain ⟨J,_,g,k,q,s,m,rfl,rfl⟩ := h
  have fact (z : ℝ) :
      (∑ i, f i * z ^ j i) * ∑ i, g i * z ^ k i =
        ∑ a : I × J, f a.1 * g a.2 * z ^ (j a.1 + k a.2) := by
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by rw [pow_add,mul_mul_mul_comm]
  refine ⟨I × J,inferInstance,fun a => f a.1 * g a.2,fun a => j a.1 + k a.2,
    fun i => (u _).mul (q _), fun i => Nat.add_le_add (t _) (s _),?_,fact _,fact _⟩
  rw [Fintype.sum_prod_type]
  simp only [abs_mul,← mul_sum,← sum_mul]
  exact mul_le_mul l m (sum_nonneg fun _ _ => abs_nonneg _)
    ((sum_nonneg fun _ _ => abs_nonneg _).trans l)

theorem mono (a : SignedEvaluations p d b M x y) (s : d ≤ k) (e : b ≤ c) (l : M ≤ N) :
    SignedEvaluations p k c N x y := by
  obtain ⟨I,f,g,j,u,v,w,z⟩ := a
  exact ⟨I,f,g,j, fun i => (u i).mono e,fun i => (v i).trans s,w.trans l,z⟩

theorem sum {I : Type} {s : Finset I} {f g : I → ℝ}
    (h : ∀ i ∈ s, SignedEvaluations p d b M (f i) (g i)) :
    SignedEvaluations p d b (s.card * M) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]; exact const .zero (by simp)
  | insert i s e ih =>
    rw [sum_insert e, sum_insert e,card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * M)]
    exact (h i (mem_insert_self _ _)).add (ih fun j m => h j (mem_insert_of_mem m))

theorem prod {I : Type} {s : Finset I} {f g : I → ℝ}
    (h : ∀ i ∈ s, SignedEvaluations p d b M (f i) (g i)) :
    SignedEvaluations p (s.card*d) (s.card*b) (M^s.card)
      (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,pow_zero]; exact const .one (by simp)
  | insert i s e ih =>
    rw [prod_insert e, prod_insert e,card_insert_of_notMem e,Nat.succ_mul,Nat.succ_mul,
      add_comm _ d,add_comm _ b,pow_succ']
    exact (h i (mem_insert_self _ _)).mul (ih fun j m => h j (mem_insert_of_mem m))

end SignedEvaluations

end Rati.Condensation.Law.Marginal
