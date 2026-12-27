/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitHigher
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Integer multiples of arbitrary order-flat values
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {Q : ℤ[X]} {p : ℝ}

/-- Inverting the derivative up to a nonzero integer is always possible,
even when it does not have an integral inverse at the bias. -/
theorem slope_multiple (i : Irreducible Q) (z : aeval p Q = 0) :
    ∃ D : ℤ, 0 < D ∧ ∃ A B : ℤ[X], Q * A + derivative Q * B = C D := by
  have v : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    ((primitive i z).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp i
  have u : Function.Injective (algebraMap ℤ ℚ) := by intro a b h; simpa using h
  have l := v.natDegree_pos
  rw [natDegree_map_eq_of_injective u] at l
  let D := resultant Q (derivative Q)
  have h : D ≠ 0 := by
    intro e
    have b := congrArg (algebraMap ℤ ℚ) e
    unfold D at b
    rw [← resultant_map_map,map_zero,← natDegree_map_eq_of_injective u Q,
      ← natDegree_map_eq_of_injective u (derivative Q),resultant_eq_zero_iff] at b
    apply b.2
    rw [← derivative_map]
    exact v.separable
  obtain ⟨A,B,_,_,a⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q)
    le_rfl le_rfl (.inl l.ne')
  refine ⟨D^2, sq_pos_of_ne_zero h,A * C D,B * C D,?_⟩
  rw [← mul_assoc, ← mul_assoc, ← add_mul, a, map_pow,pow_two]

/-- One common integer scales *every* value into a polynomial with the
first r derivatives zero at all roots. It is independent of the input
polynomial and of its degree. -/
theorem scale_flat (i : Irreducible Q) (z : aeval p Q = 0) (r : ℕ) :
    ∃ M : ℤ, 0 < M ∧ ∀ P : ℤ[X], ∃ F : ℤ[X],
      (∀ x : ℝ, aeval x Q = 0 → aeval x F = M * aeval x P) ∧ Q ^ r ∣ derivative F := by
  induction r with
  | zero => exact ⟨1,by decide,fun P => ⟨P,by simp,by simp⟩⟩
  | succ r ih =>
    obtain ⟨D,l,A,B,h⟩ := slope_multiple i z
    obtain ⟨M,y,c⟩ := ih
    refine ⟨(r+1 : ℤ) * D * M,by positivity,fun P => ?_⟩
    obtain ⟨F,t,G,b⟩ := c P
    refine ⟨C (r+1 : ℤ) * C D * F - Q ^ (r+1) * (B * G),fun x g => ?_,?_⟩
    · rw [map_sub,map_mul,map_mul,map_mul,map_pow,g,zero_pow (Nat.succ_ne_zero r),zero_mul,
        sub_zero,t x g,aeval_C,aeval_C]
      simp
      ring
    refine ⟨C (r+1 : ℤ) * A * G - derivative (B * G),?_⟩
    rw [map_sub,derivative_mul,derivative_mul,derivative_C,derivative_C,zero_mul,
      mul_zero,add_zero,zero_mul,zero_add,b,derivative_mul,derivative_pow_succ,← h,pow_succ]
    ring

end Rati.Condensation.Law.BitPoly
