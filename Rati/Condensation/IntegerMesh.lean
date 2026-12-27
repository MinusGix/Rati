/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer multiples of a common mesh inside the complex numbers

The denominator can use an arbitrary base. Real parts return
ordinary grid values at the end of the interpolation.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {N M : ℕ} {x y : ℂ}

def Mesh (N : ℕ) (x : ℂ) := ∃ a : ℤ, (N : ℂ) * x = a

namespace Mesh

theorem int (a : ℤ) : Mesh N (a:ℂ) :=
  ⟨(N:ℤ)*a,by simp⟩

theorem zero : Mesh N 0 := ⟨0,by simp⟩
theorem one : Mesh N 1 := ⟨N,by simp⟩

theorem scale (h : Mesh N x) (l : N ∣ M) : Mesh M x := by
  obtain ⟨a,b⟩ := h
  obtain ⟨u,rfl⟩ := l
  exact ⟨a*u,by rw [Nat.cast_mul,mul_right_comm,b,Int.cast_mul,Int.cast_natCast]⟩

theorem add (h : Mesh N x) (g : Mesh N y) : Mesh N (x+y) := by
  obtain ⟨a,r⟩ := h
  obtain ⟨b,s⟩ := g
  exact ⟨a+b,by rw [Int.cast_add,mul_add,r,s]⟩

theorem sub (h : Mesh N x) (g : Mesh N y) : Mesh N (x-y) := by
  obtain ⟨a,r⟩ := h
  obtain ⟨b,s⟩ := g
  exact ⟨a-b,by rw [Int.cast_sub,mul_sub,r,s]⟩

theorem mul (h : Mesh N x) (g : Mesh M y) : Mesh (N*M) (x*y) := by
  obtain ⟨a,r⟩ := h
  obtain ⟨b,s⟩ := g
  exact ⟨a*b,by rw [Int.cast_mul,Nat.cast_mul,mul_mul_mul_comm,r,s]⟩

theorem times (a : ℤ) (h : Mesh N x) : Mesh N ((a:ℂ)*x) := by
  simpa only [one_mul] using (int (N := 1) a).mul h

theorem sum {A : Type} {s : Finset A} {f : A → ℂ} (h : ∀ i ∈ s, Mesh N (f i)) :
    Mesh N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s a ih =>
    rw [sum_insert a]
    exact (h _ (mem_insert_self _ _)).add (ih fun j w => h _ (mem_insert_of_mem w))

theorem prod {A : Type} {s : Finset A} {f : A → ℂ} (h : ∀ i ∈ s, Mesh N (f i)) :
    Mesh (N^s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert i s a ih =>
    rw [prod_insert a,card_insert_of_notMem a,pow_succ']
    exact (h _ (mem_insert_self _ _)).mul (ih fun j w => h _ (mem_insert_of_mem w))

theorem real (h : Mesh N x) (l : 0 < N) : (x.re : ℂ) = x := by
  obtain ⟨a,r⟩ := h
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr l.ne')
  rw [r,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_intCast]
  exact congrArg Complex.ofReal (by simpa using congrArg Complex.re r)

theorem re (h : Mesh N x) : ∃ a : ℤ, (N : ℝ) * x.re = a := by
  obtain ⟨a,r⟩ := h
  exact ⟨a,by simpa using congrArg Complex.re r⟩

end Mesh

end Rati.Condensation.Law.Marginal.Consensus
