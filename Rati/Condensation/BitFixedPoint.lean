/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructing a Boolean probability polynomial with zero derivative
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set
variable {Q H : ℤ[X]}

theorem corrected (b : ∀ x ∈ Icc (0 : ℝ) 1, |aeval x H| < 1) :
    Admissible (X - cross * H) ∧ Admissible (1 - (X - cross * H)) := by
  constructor
  · rw [show X - cross * H = X * (1 - (1 - X) * H) by unfold cross; ring]
    apply Admissible.left
    apply of_positive
    intro x l
    rw [map_sub, map_one, map_mul, map_sub, map_one, aeval_X, sub_pos]
    exact lt_of_le_of_lt (le_abs_self _) (by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr l.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ l.1)).trans_lt (b x l))
  rw [show 1 - (X - cross * H) = (1 - X) * (1 + X * H) by unfold cross; ring]
  apply Admissible.right
  apply of_positive
  intro x l
  rw [map_add, map_one, map_mul, aeval_X]
  have s : |x * aeval x H| < 1 := by
    rw [abs_mul, abs_of_nonneg l.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) l.2).trans_lt (b x l)
  linarith only [(abs_lt.mp s).1]

/-- A single integer probability polynomial fixes every root of Q
and has derivative zero at each of them. -/
theorem Passes.flat (t : Passes Q) :
    ∃ F : ℤ[X], Admissible F ∧ Admissible (1 - F) ∧
      ∀ p : ℝ, aeval p Q = 0 → aeval p F = p ∧ aeval p (derivative F) = 0 := by
  obtain ⟨V,_,v⟩ := cross_inverse t.left t.right
  obtain ⟨W,B,w⟩ := t.slope
  let T := cross * V ^ 2 * B
  let A := T * Q
  have e (x : ℝ) (l : x ∈ Icc (0 : ℝ) 1) (u : aeval x A ≠ 0) :
      0 < aeval x cross := by
    refine (cross_le l).1.lt_of_ne (fun z => u ?_)
    simp [A,T,← z]
  obtain ⟨R,b,r⟩ := bounded_factor e
  refine ⟨X - cross * (A * R), (corrected b).1, (corrected b).2, fun p h => ?_⟩
  have a : aeval p A = 0 := by simp [A,h]
  have d : aeval p (derivative A) = aeval p T * aeval p (derivative Q) := by
    simp [A, derivative_mul, h]
  have k := congrArg (aeval p) w
  simp only [map_add, map_mul, h, mul_zero, zero_add, map_one] at k
  constructor
  · simp [a]
  simp only [map_sub, derivative_X, derivative_mul, map_one, map_add, map_mul,
    d, r _ a, a, mul_zero, zero_mul, zero_add, add_zero, mul_one, sub_eq_zero]
  unfold T
  rw [map_mul (aeval p) _ B, map_mul (aeval p) cross, map_pow]
  calc
    1 = (aeval p cross * aeval p V)^2 * (aeval p B * aeval p (derivative Q)) := by
      rw [v _ h,k,one_pow,one_mul]
    _ = _ := by ring

end Rati.Condensation.Law.BitPoly
