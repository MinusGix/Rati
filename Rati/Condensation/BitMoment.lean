/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitContact
import Mathlib.Tactic.Ring

/-!
# Shifted differential moments of a flat probability polynomial
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p q : ℝ} {F : ℤ[X]} {k d : ℕ}

/-- X d/dX shifted so the rth monomial has eigenvalue zero. -/
def shift (r : ℕ) (P : ℤ[X]) := X * derivative P - C (r : ℤ) * P

theorem Contact.shifted (h : Contact p q (k + 1) F) (r : ℕ) :
    Contact p (-(r : ℝ) * q) k (shift r F) := by
  unfold Contact at *
  have a := pow_sub_one_dvd_derivative_of_pow_dvd h
  rw [Nat.add_sub_cancel,map_sub,derivative_C,sub_zero,derivative_map] at a
  have b := (pow_dvd_pow (X - C p) (Nat.le_succ k)).trans h
  unfold shift
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_X,
    map_C,map_natCast,map_mul,map_neg]
  convert dvd_sub (dvd_mul_of_dvd_right a X) (dvd_mul_of_dvd_right b (C (r : ℝ))) using 1
  ring

theorem Contact.moment (h : Contact p q (k + 1) F) (r : ℕ) :
    aeval p ((shift r)^[k] F) = (-(r : ℝ)) ^ k * q := by
  induction k generalizing q F with
  | zero => simpa using h.value zero_lt_one
  | succ k ih =>
    rw [Function.iterate_succ_apply,ih (h.shifted r),pow_succ,mul_assoc]

theorem shift_add (r k : ℕ) (A B : ℤ[X]) :
    (shift r)^[k] (A + B) = (shift r)^[k] A + (shift r)^[k] B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply',ih,shift,map_add]
    ring

theorem shift_monomial (r k n : ℕ) (a : ℤ) :
    (shift r)^[k] (monomial n a) = monomial n (a * ((n : ℤ) - r) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,shift,derivative_monomial,
      X_mul_monomial,C_mul_monomial]
    cases n with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,map_zero,zero_sub,← map_neg]
      congr 1
      ring
    | succ n =>
      rw [Nat.add_sub_cancel,← map_sub]
      congr 1
      ring

end Rati.Condensation.Law.BitPoly
