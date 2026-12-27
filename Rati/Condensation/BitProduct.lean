/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitNecessary
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Combining two integer tests for copying
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {A B Q : ℤ[X]}

theorem Passes.factor (h : Passes (A * B)) : Passes A ∧ IsCoprime A B := by
  have l := h.left
  have r := h.right
  have v := h.slope.of_mul_left_left
  rw [eval_mul] at l r
  rw [derivative_mul] at v
  have u := v.of_add_mul_left_right
  exact ⟨⟨isUnit_of_mul_isUnit_left l,isUnit_of_mul_isUnit_left r,
    u.of_mul_right_left⟩,u.of_mul_right_right⟩

theorem Passes.of_dvd (h : Passes Q) (a : A ∣ Q) : Passes A := by
  obtain ⟨B,rfl⟩ := a
  exact h.factor.1

theorem passes_mul_iff :
    Passes (A * B) ↔ Passes A ∧ Passes B ∧ IsCoprime A B := by
  constructor
  · intro h
    exact ⟨h.factor.1,h.of_dvd (dvd_mul_left _ _),h.factor.2⟩
  rintro ⟨a,b,c⟩
  refine ⟨by rw [eval_mul]; exact a.left.mul b.left,
    by rw [eval_mul]; exact a.right.mul b.right,?_⟩
  rw [derivative_mul]
  apply IsCoprime.mul_left
  · exact (a.slope.mul_right c).add_mul_left_right _
  rw [add_comm, mul_comm (derivative A)]
  exact (c.symm.mul_right b.slope).add_mul_left_right _

/-- A passing polynomial that vanishes on both biases has
coprime irreducible factors when those factors are different. -/
theorem factors_coprime (h : Passes Q) (i : Irreducible A)
    (u : A ∣ Q) (v : B ∣ Q) (d : ¬ A ∣ B) : IsCoprime A B := by
  obtain ⟨R,rfl⟩ := v
  have a := (i.prime.dvd_or_dvd u).resolve_left d
  exact h.factor.2.symm.of_isCoprime_of_dvd_left a

end Rati.Condensation.Law.BitPoly
