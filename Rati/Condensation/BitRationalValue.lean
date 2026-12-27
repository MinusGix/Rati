/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitBase
public import Rati.Condensation.BitLift
import Mathlib.Tactic.Ring

/-!
# Rational values of a bit bias and uniform label denominators
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p : ℝ} {Q : ℤ[X]} {N : ℕ} {q : ℚ}

/-- A rational polynomial value makes its entire reduced denominator
invertible, via the integer Bézout relation for its numerator. -/
theorem Value.den (h : Value p q) (i : Irreducible Q) (z : aeval p Q = 0) :
    IsCoprime Q (C (q.den : ℤ)) := by
  obtain ⟨P,v⟩ := h
  have g : aeval p (C (q.den : ℤ) * P - C q.num) = 0 := by
    rw [map_sub,map_mul,aeval_C,map_natCast,v,aeval_C,Rat.cast_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
    simp
  obtain ⟨G,e⟩ := int_dvd i z g
  obtain ⟨a,b,t⟩ := q.isCoprime_num_den.map C
  refine ⟨-a * G,a * P + b,?_⟩
  calc
    _ = a * (C (q.den : ℤ) * P - Q * G) + b * C (q.den : ℤ) := by ring
    _ = 1 := by rw [← e,sub_sub_cancel,t]

theorem inverse_positive (v : IsCoprime Q (C (N : ℤ))) (n : 0 < N)
    (z : aeval p Q = 0) : PositiveValue Q p (N : ℝ)⁻¹ := by
  obtain ⟨A,B,h⟩ := v
  have g (x : ℝ) (e : aeval x Q = 0) : aeval x B = (N : ℝ)⁻¹ := by
    have t := congrArg (aeval x) h
    rw [map_add,map_mul,e,mul_zero,zero_add,map_mul,aeval_C,map_natCast,map_one] at t
    exact eq_inv_of_mul_eq_one_left t
  exact ⟨B,g p z,fun _ x _ y => (g x y).symm ▸ inv_pos.mpr (Nat.cast_pos.mpr n)⟩

theorem value_rat_iff (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (q : ℚ) :
    Value p q ↔ ∃ m : ℕ, q.den ∣ base Q ^ m := by
  rw [← base_power_iff l (base_pos i z) q.den_pos]
  refine ⟨fun a => a.den i z,fun a => ?_⟩
  obtain ⟨F,h⟩ := (inverse_positive a q.den_pos z).value
  exact ⟨C q.num * F,by rw [map_mul,aeval_C,h,Rat.cast_def,div_eq_mul_inv]; simp⟩

end Rati.Condensation.Law.BitPoly
