/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitScale
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Cancelling denominators in polynomial division
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Finset
variable {A : Type} [CommRing A] {Q F G P : A[X]} {a : A}

/-- A unit constant term allows exact division starting at degree zero.
If a scalar divides a product it already divides the other factor. -/
theorem constant_dvd (u : IsUnit (Q.coeff 0)) (v : C a ∣ Q * P) : C a ∣ P := by
  rw [C_dvd_iff_dvd_coeff] at v ⊢
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have t := v n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Q.coeff i * P.coeff j), sum_range_succ', Nat.sub_zero] at t
    apply u.dvd_mul_left.mp
    refine (dvd_add_right ?_).mp t
    exact Finset.dvd_sum fun j b => dvd_mul_of_dvd_right (ih _ (by rw [mem_range] at b; omega)) _

variable [IsDomain A]

theorem cancel_constant (u : IsUnit (Q.coeff 0)) (h : a ≠ 0)
    (v : Q ∣ C a * P) : Q ∣ P := by
  obtain ⟨G,e⟩ := v
  obtain ⟨B,g⟩ := constant_dvd u (show C a ∣ Q * G by rw [← e]; exact dvd_mul_right _ _)
  refine ⟨B,mul_left_cancel₀ (C_ne_zero.mpr h) ?_⟩
  rw [e,g,mul_left_comm]

/-- Q' can also be cancelled modulo Q, even when its inverse would
require denominators. A nonzero scalar in the Bézout identity suffices. -/
theorem cancel_slope (u : IsUnit (Q.coeff 0)) (h : a ≠ 0)
    (e : Q * F + derivative Q * G = C a) (v : Q ∣ derivative Q * P) : Q ∣ P := by
  apply cancel_constant u h
  rw [← e,add_mul,mul_assoc,mul_right_comm (derivative Q)]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left v _)

end Rati.Condensation.Law.BitPoly
