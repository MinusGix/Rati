/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitRaise
public import Rati.Condensation.BitRadicalTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Successive obstructions for a root of one half
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p : ℝ} {d r : ℕ}

/-- The numerator that exhibits the rth step of the hierarchy. -/
def stepSize (d r : ℕ) := d ^ r * r.factorial

theorem stepSize_succ (d r : ℕ) :
    stepSize d (r+1) = d * (r+1) * stepSize d r := by
  unfold stepSize
  rw [pow_succ, Nat.factorial_succ]
  ring

private theorem radial_derivative (l : 0 < d) :
    X * derivative (radical 2 d) = C (d : ℤ) * (radical 2 d - 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [radical,map_sub,derivative_one,derivative_C_mul,derivative_X_pow,
    Nat.succ_sub_one,pow_succ]
  ring

/-- A recurrence for an integral antiderivative of a multiple of Q^r.
Its remaining multiplier is congruent to 1 modulo d. -/
theorem step_polynomial (l : 0 < d) (z : aeval p (radical 2 d) = 0) (r : ℕ) :
    ∃ (P : ℤ[X]) (b : ℤ), aeval p P = stepSize d r * p ∧
      derivative P = radical 2 d ^ r * C (1 + d * b) := by
  induction r with
  | zero => exact ⟨X,0,by simp [stepSize],by simp⟩
  | succ r ih =>
    obtain ⟨P,b,v,t⟩ := ih
    let a : ℤ := 1 + d * b
    let s : ℤ := d * (r + 1 : ℤ)
    let Q := radical 2 d
    refine ⟨C s * P + C a * (X * Q ^ (r+1)),b + (r+1 : ℤ) * a,?_,?_⟩
    · unfold Q s
      simp only [map_add,map_mul,map_pow,z,zero_pow (Nat.succ_ne_zero _),
        mul_zero,mul_zero,add_zero,v,stepSize_succ]
      simp
      ring
    have u : X * derivative Q = C (d : ℤ) * (Q - 1) := radial_derivative l
    rw [map_add,derivative_C_mul,t,derivative_C_mul,derivative_mul,derivative_X,
      derivative_pow_succ,pow_succ]
    change C s * (Q ^ r * C a) + _ = _
    rw [show 1 + (d : ℤ) * (b + (r+1 : ℤ) * a) = a + s * a by unfold a s; ring]
    simp only [s,map_add,map_mul,map_one]
    linear_combination C a * (C (r : ℤ) + 1) * Q ^ r * u

/-- A further correction would invert d at the radical. This happens
exactly when d is a power of two. -/
theorem step_obstruction (l : 0 < d) (b : ℤ)
    (a : CanRaise (radical 2 d) r (C (1 + d * b))) : ∃ k, d = 2 ^ k := by
  obtain ⟨T,F,h⟩ := a
  apply (constant_coprime Nat.prime_two l l).mp
  refine ⟨F, -(C b + C ((r:ℤ)+1) * C (2 : ℤ) * X ^ (d-1) * T), ?_⟩
  rw [mul_comm F,← h]
  simp only [radical,map_sub,derivative_one,derivative_C_mul,derivative_X_pow,
    zero_sub,map_add,map_mul,map_one]
  simp only [Nat.cast_ofNat]
  ring

end Rati.Condensation.Law.BitPoly
