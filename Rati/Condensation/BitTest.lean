/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# The integer polynomial test for an independent copy
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

/-- An integer polynomial that can support a copy.
The last condition asks for a Bézout identity over the integers. -/
structure Passes (Q : ℤ[X]) : Prop where
  left : IsUnit (eval 0 Q)
  right : IsUnit (eval 1 Q)
  slope : IsCoprime Q (derivative Q)

variable {p : ℝ} {Q H : ℤ[X]}

theorem primitive (i : Irreducible Q) (z : aeval p Q = 0) : Q.IsPrimitive := by
  apply i.isPrimitive
  intro d
  have c := eq_C_of_natDegree_eq_zero d
  rw [c, aeval_C] at z
  have y : Q.coeff 0 = 0 := by simpa using z
  exact i.ne_zero (by rw [c, y, C_0])

theorem int_dvd (i : Irreducible Q) (z : aeval p Q = 0) (a : aeval p H = 0) : Q ∣ H := by
  have v := primitive i z
  apply (v.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr
  have b : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    (v.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp i
  exact (b.dvd_iff_aeval_eq_zero ((aeval_map_algebraMap ℚ p Q).trans z)).mp
    ((aeval_map_algebraMap ℚ p H).trans a)

theorem irreducible_root (h : IsAlgebraic ℤ p) :
    ∃ Q : ℤ[X], Irreducible Q ∧ aeval p Q = 0 := by
  obtain ⟨Q, a, b⟩ := h
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (a rfl).elim
  | unit u l => exact ((l.map (aeval p)).ne_zero b).elim
  | mul f g e i ih =>
    rw [map_mul, mul_eq_zero] at b
    exact b.elim (fun z => ⟨g,i,z⟩) (ih e)

end Rati.Condensation.Law.BitPoly
