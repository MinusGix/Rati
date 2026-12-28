/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-!
# Contact with a constant at a finite vector of weights

The ideal is taken in the full polynomial ring. The coefficients
of the representative itself must be integers.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset

open MvPolynomial
variable {E R : Type} [CommRing R]

def atPoint (s : E → R) := Ideal.span (Set.range fun i => X i - C (s i))

theorem shift_mem (s : E → R) (i : E) : X i - C (s i) ∈ atPoint s :=
  Ideal.subset_span (Set.mem_range_self i)

theorem residual_mem (s : E → R) (P : MvPolynomial E R) :
    P - C (eval s P) ∈ atPoint s := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b =>
    rw [map_add,map_add,add_sub_add_comm]
    exact add_mem a b
  | mul_X P i h =>
    rw [map_mul,map_mul,eval_X]
    convert add_mem (Ideal.mul_mem_left (atPoint s) P (shift_mem s i))
      (Ideal.mul_mem_right (C (s i)) _ h) using 1
    ring

theorem atPoint_ker (s : E → R) : atPoint s = RingHom.ker (eval s) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (fun x a => ?_)
  · rintro _ ⟨i,rfl⟩
    change eval s (X i - C (s i)) = 0
    rw [map_sub,eval_X,eval_C,sub_self]
  rw [RingHom.mem_ker] at a
  simpa only [a,map_zero,sub_zero] using residual_mem s x

/-- The integer polynomial represents x and has no other Taylor
terms of total degree below k at s. -/
def Contact (s : E → R) (k : ℕ) (x : R) (P : MvPolynomial E ℤ) :=
  MvPolynomial.map (Int.castRingHom R) P - C x ∈ atPoint s ^ k

theorem Contact.value {s : E → R} {k : ℕ} {x : R} {P : MvPolynomial E ℤ}
    (h : Contact s (k + 1) x P) :
    eval s (MvPolynomial.map (Int.castRingHom R) P) = x := by
  have a := Ideal.pow_le_pow_right (I := atPoint s) (Nat.le_add_left 1 k) h
  rwa [pow_one,atPoint_ker,RingHom.mem_ker,map_sub,eval_C,sub_eq_zero] at a

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
