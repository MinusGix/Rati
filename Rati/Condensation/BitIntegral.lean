/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitTest
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Rational polynomial values at algebraic integers
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

/-- A rational value of an integer polynomial at an algebraic integer
is already an integer. In particular no event can have a nontrivial
rational probability. -/
theorem integral_value {p : ℝ} {q : ℚ} {P : ℤ[X]}
    (h : IsIntegral ℤ p) (e : aeval p P = q) : ∃ y : ℤ, (y : ℚ) = q := by
  have z (A : ℤ[X]) : IsIntegral ℤ (aeval p A) := by
    induction A using Polynomial.induction_on' with
    | add A B a b => rw [map_add]; exact a.add b
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
      exact (isIntegral_algebraMap).mul (h.pow n)
  have w := z P
  rw [e] at w
  exact IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp w)

end Rati.Condensation.Law.BitPoly
