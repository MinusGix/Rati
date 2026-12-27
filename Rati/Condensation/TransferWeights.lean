/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.LocalInterpolation

/-!
# Finite transfers with complex weights

Pointwise tests are pulled back through an independent channel in
each slot. Summing first over input or output assignments gives the
same expectation.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open scoped ComplexOrder

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]

def push (u : I → ℂ) (K : I → J → ℂ) (j : J) := ∑ i, u i * K i j

def tensor (u : V → I → ℂ) (x : V → I) := ∏ v, u v (x v)

def response (u : V → I → ℂ) (F : (V → I) → ℂ) := ∑ x, tensor u x * F x

theorem push_total {u : I → ℂ} {K : I → J → ℂ} (a : ∑ i, u i = 1)
    (b : ∀ i, ∑ j, K i j = 1) : ∑ j, push u K j = 1 := by
  unfold push
  rw [sum_comm]
  simp only [← mul_sum,b,mul_one,a]

theorem tensor_total {u : V → I → ℂ} (a : ∀ v, ∑ i, u v i = 1) : ∑ x, tensor u x = 1 := by
  unfold tensor
  rw [← Fintype.prod_sum u]
  simp only [a,prod_const_one]

theorem response_const {u : V → I → ℂ} (a : ∀ v, ∑ i, u v i = 1) (c : ℂ) :
    response u (fun _ => c) = c := by rw [response,← sum_mul,tensor_total a,one_mul]

theorem response_add (u : V → I → ℂ) (F G : (V → I) → ℂ) :
    response u (fun x => F x + G x) = response u F + response u G := by
  simp only [response,mul_add,sum_add_distrib]

theorem response_sub (u : V → I → ℂ) (F G : (V → I) → ℂ) :
    response u (fun x => F x - G x) = response u F - response u G := by
  simp only [response,mul_sub,sum_sub_distrib]

theorem response_mul (u : V → I → ℂ) (c : ℂ) (F : (V → I) → ℂ) :
    response u (fun x => c * F x) = c * response u F := by
  simp only [response,mul_sum,mul_left_comm c]

theorem response_sum (u : V → I → ℂ) {A : Type} (s : Finset A) (F : A → (V → I) → ℂ) :
    response u (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, response u (F a) := by
  simp only [response,mul_sum]
  rw [sum_comm]

theorem response_prod (u f : V → I → ℂ) :
    response u (fun x => ∏ v, f v (x v)) = ∏ v, ∑ i, u v i * f v i := by
  unfold response tensor
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun v i => u v i * f v i)).symm

theorem transfer (u : V → I → ℂ) (K : I → J → ℂ) (F : (V → J) → ℂ) :
    response u (fun x => response (K ∘ x) F) = response (fun v => push (u v) K) F := by
  simp only [response,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  exact congrArg (· * F y) (response_prod u fun v i => K i (y v))

structure Simplex (u : I → ℂ) : Prop where
  total : ∑ i, u i = 1
  nonneg : ∀ i, 0 ≤ u i

namespace Simplex

theorem row [DecidableEq I] (i : I) : Simplex (hit i) :=
  ⟨hit_total i, fun j => by unfold hit; split <;> simp⟩

theorem re {u : I → ℂ} (a : Simplex u) (i : I) : 0 ≤ (u i).re :=
  (Complex.nonneg_iff.mp (a.nonneg i)).1

theorem re_total {u : I → ℂ} (a : Simplex u) : ∑ i, (u i).re = 1 := by
  rw [← Complex.re_sum,a.total,Complex.one_re]

theorem bound {u : I → ℂ} (a : Simplex u) (i : I) : ‖u i‖ ≤ 1 := by
  rw [← Complex.re_eq_norm.mpr (a.nonneg _)]
  exact (single_le_sum (fun i _ => a.re i) (mem_univ _)).trans_eq a.re_total

theorem product {u : V → I → ℂ} (a : ∀ v, Simplex (u v)) : Simplex (tensor u) :=
  ⟨tensor_total fun v => (a v).total,fun _ => prod_nonneg fun v _ => (a v).nonneg _⟩

theorem apply {u : I → ℂ} {K : I → J → ℂ} (a : Simplex u) (b : ∀ i, Simplex (K i)) :
    Simplex (push u K) :=
  ⟨push_total a.total (fun i => (b i).total),
    fun j => sum_nonneg fun i _ => mul_nonneg (a.nonneg i) ((b i).nonneg j)⟩

end Simplex

end Rati.Condensation.Law.Marginal.Consensus
