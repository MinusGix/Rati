/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitSections
public import Rati.Condensation.BitMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite-order divisibility at the residues of a half radical
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {d r k m b : ℕ} {p q : ℝ} {F P : ℤ[X]} {a : ℤ}

/-- Every retained monomial acquires a multiple of d^k. -/
theorem section_shift_dvd (d r k : ℕ) (F : ℤ[X]) :
    C (d : ℤ) ^ k ∣ sectionPoly d r ((shift r)^[k] F) := by
  induction F using Polynomial.induction_on' with
  | add A B u v => rw [shift_add,map_add]; exact dvd_add u v
  | monomial n a =>
    rw [shift_monomial,section_monomial]
    split
    next h =>
      have g : (n : ℤ) - r = (d : ℤ) * (n / d : ℕ) := by
        rw [sub_eq_iff_eq_add,← h]
        exact_mod_cast (Nat.div_add_mod n d).symm
      refine ⟨monomial (n / d) (a * ((n / d : ℕ) : ℤ) ^ k),?_⟩
      rw [← map_pow,C_mul_monomial,g,mul_pow]
      congr 1
      ring
    exact dvd_zero _

theorem half_scale (P : ℤ[X]) :
    ∃ (m : ℕ) (a : ℤ), (2 : ℝ)^m * aeval (1 / 2 : ℝ) P = a := by
  induction P using Polynomial.induction_on' with
  | add A B u v =>
    obtain ⟨m,a,h⟩ := u
    obtain ⟨n,b,t⟩ := v
    refine ⟨m+n,2^n * a + 2^m * b,?_⟩
    rw [map_add,pow_add]
    push_cast
    rw [← h,← t]
    ring
  | monomial n a =>
    refine ⟨n,a,?_⟩
    rw [aeval_monomial,mul_left_comm,← mul_pow]
    norm_num

/-- A finite-order constraint on each dyadic coefficient of q.
The numerator at residue r contains the kth power of the part of
the odd divisor b missing from r. -/
theorem Contact.residue (l : 0 < d) (e : p ^ d = 1 / 2)
    (g : b ∣ d) (o : b.Coprime 2) (v : aeval p P = q)
    (c : (2 : ℝ) ^ m * aeval (1 / 2 : ℝ) (sectionPoly d r P) = a)
    (h : Contact p q (k + 1) F) :
    b ^ k ∣ r ^ k * a.natAbs := by
  obtain ⟨G,y⟩ := section_shift_dvd d r k F
  obtain ⟨n,z,t⟩ := half_scale G
  have x : aeval p ((shift r)^[k] F) = aeval p (C ((-(r : ℤ)) ^ k) * P) := by
    rw [h.moment,map_mul,aeval_C,map_pow,map_neg,map_natCast,v]
  have u := section_eq l e x r
  rw [y,← map_pow,section_C_mul,map_mul,aeval_C,map_pow,map_natCast,
    map_mul,aeval_C,map_pow,map_neg,map_natCast] at u
  have w : (2 : ℤ)^n * ((-(r : ℤ)) ^ k * a) = (d : ℤ) ^ k * (2 ^ m * z) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← c,← t]
    linear_combination -(2 : ℝ)^n * 2^m * u
  have j := congrArg Int.natAbs w
  simp only [Int.natAbs_mul, Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,
    show Int.natAbs 2 = 2 from rfl] at j
  exact ((o.pow_left k).pow_right n).dvd_of_dvd_mul_left
    (by rw [j]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd g k) _)

theorem cancel_gcd_power (l : 0 < b) (h : b ^ k ∣ r ^ k * m) :
    (b / b.gcd r)^k ∣ m := by
  have a := Nat.gcd_pos_of_pos_left r l
  have o := Nat.coprime_div_gcd_div_gcd a
  apply ((o.pow_left k).pow_right k).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos a k)
  rw [← mul_assoc,← mul_pow,← mul_pow, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

/-- An arbitrarily high order forces the forbidden coefficients
to vanish exactly, regardless of the lengths used. -/
theorem residue_zero (l : 0 < d) (e : p ^ d = 1 / 2)
    (g : b ∣ d) (o : b.Coprime 2) (v : aeval p P = q)
    (h : ∀ k : ℕ, ∃ F : ℤ[X], Contact p q (k + 1) F) (j : ¬ b ∣ r) :
    aeval (1/2 : ℝ) (sectionPoly d r P) = 0 := by
  obtain ⟨m,a,c⟩ := half_scale (sectionPoly d r P)
  obtain ⟨F,u⟩ := h a.natAbs
  have w := u.residue l e g o v c
  have y := Nat.pos_of_dvd_of_pos g l
  have f := cancel_gcd_power y w
  have s : 2 ≤ b / b.gcd r := by
    have t := Nat.mul_div_cancel' (Nat.gcd_dvd_left b r)
    by_contra! i
    generalize b / b.gcd r = x at t i
    rcases (show x = 0 ∨ x = 1 by omega) with w | w
    · rw [w,mul_zero] at t
      omega
    rw [w,mul_one] at t
    exact j (t ▸ Nat.gcd_dvd_right b r)
  have a0 : a = 0 := by
    by_contra x
    exact Nat.lt_two_pow_self.not_ge ((Nat.pow_le_pow_left s a.natAbs).trans
      (Nat.le_of_dvd (Int.natAbs_pos.mpr x) f))
  rw [a0,Int.cast_zero] at c
  exact (mul_eq_zero.mp c).resolve_left (by positivity)

end Rati.Condensation.Law.BitPoly
