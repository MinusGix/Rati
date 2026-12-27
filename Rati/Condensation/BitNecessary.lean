/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitTest
import Mathlib.Tactic.Ring

/-!
# Flatness forces the integer polynomial test
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p : ℝ} {Q F G : ℤ[X]}

theorem eval_ne_zero (i : Irreducible Q) (z : aeval p Q = 0)
    {e : ℤ} (l : p ≠ e) : eval e Q ≠ 0 := by
  intro h
  obtain ⟨f,a⟩ := dvd_iff_isRoot.mpr (show IsRoot Q e from h)
  have u := ((i.isUnit_or_isUnit a).resolve_left (not_isUnit_X_sub_C e)).map (aeval p)
  rw [a, map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero] at z
  apply l
  simpa using sub_eq_zero.mp (z.resolve_right u.ne_zero)

private theorem endpoint {A : ℤ[X]}
    (v : X - F = Q * G) (a : A * Q + G * derivative Q = 1)
    {e : ℤ} (l : eval e Q ≠ 0) (d : e = 0 ∨ e = 1) (b : eval e F = 0 ∨ eval e F = 1) :
    IsUnit (eval e Q) := by
  have m := congrArg (eval e) v
  rw [eval_sub, eval_X, eval_mul] at m
  by_cases h : e = eval e F
  · have y := (mul_eq_zero.mp (m.symm.trans (sub_eq_zero.mpr h))).resolve_left l
    have w := congrArg (eval e) a
    rw [eval_add, eval_mul, eval_mul, eval_one, y, zero_mul, add_zero] at w
    exact isUnit_iff_dvd_one.mpr ⟨_, by rw [mul_comm]; exact w.symm⟩
  apply isUnit_of_mul_isUnit_left (y := eval e G)
  rw [← m]
  rcases d with rfl | rfl <;> rcases b with b | b <;> simp [b] at h ⊢

/-- A shared divisor picks out roots at which a probability polynomial
fixes its input and has zero derivative. -/
theorem passes_of_dvd (l : eval 0 Q ≠ 0) (u : eval 1 Q ≠ 0)
    (d : Q ∣ X - F) (e : Q ∣ derivative F)
    (x : eval 0 F = 0 ∨ eval 0 F = 1) (y : eval 1 F = 0 ∨ eval 1 F = 1) :
    Passes Q := by
  obtain ⟨G,v⟩ := d
  obtain ⟨H,w⟩ := e
  have s : (H + derivative G) * Q + G * derivative Q = 1 := by
    have k := congrArg derivative v
    rw [map_sub, derivative_X, w, derivative_mul] at k
    rw [sub_eq_iff_eq_add.mp k]
    ring
  exact ⟨endpoint v s l (.inl rfl) x,endpoint v s u (.inr rfl) y,⟨_,_,s⟩⟩

/-- A probability polynomial fixing the bias with zero derivative
forces the integer Bézout identity and both endpoint conditions. -/
theorem passes_of_flat (i : Irreducible Q) (z : aeval p Q = 0) (l : 0 < p) (u : p < 1)
    (a : aeval p F = p) (b : aeval p (derivative F) = 0)
    (x : eval 0 F = 0 ∨ eval 0 F = 1) (y : eval 1 F = 0 ∨ eval 1 F = 1) :
    Passes Q := by
  exact passes_of_dvd (eval_ne_zero i z (by simpa using l.ne'))
    (eval_ne_zero i z (by simpa using u.ne))
    (int_dvd i z (H := X - F) (by rw [map_sub, aeval_X, a, sub_self])) (int_dvd i z b) x y

end Rati.Condensation.Law.BitPoly
