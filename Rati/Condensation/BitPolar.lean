/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitContact
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Division-free polarization on disjoint blocks of bits
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Finset
variable {R S : Type} [CommRing R] [CommRing S] {n m : ℕ}

/-- One fresh block for each degree. -/
def width : ℕ → ℕ
  | 0 => 0
  | m + 1 => width m + (m + 1)

def firstBlock (m n : ℕ) (i : Fin m) : Fin (m + n) :=
  finSumFinEquiv (Sum.inl i)

def lastBlock (m n : ℕ) (i : Fin n) : Fin (m + n) :=
  finSumFinEquiv (Sum.inr i)

def rootsAt (R : Type) [CommRing R] (w : Fin n → Bool) : R[X] :=
  ∏ i, (X - C (if w i then 1 else 0 : R))

/-- Cancel the highest coefficient using a monic polynomial with roots
given by the new block. Unlike symmetric polarization, this uses no
division, even when the coefficient ring is the integers. -/
def polar : (m : ℕ) → R[X] → (Fin (width m) → Bool) → R
  | 0, F, _ => F.coeff 0
  | m + 1, F, w =>
      polar m (F - C (F.coeff (m+1)) * rootsAt R (w ∘ lastBlock (width m) (m+1)))
        (w ∘ firstBlock (width m) (m+1))

theorem polar_sub (m : ℕ) (F G : R[X]) (w : Fin (width m) → Bool) :
    polar m (F - G) w = polar m F w - polar m G w := by
  induction m generalizing F G with
  | zero => simp [polar]
  | succ m ih =>
    simp only [polar, coeff_sub, map_sub, sub_mul, sub_sub_sub_comm F G, ih]

@[simp] theorem polar_C (m : ℕ) (a : R) (w : Fin (width m) → Bool) :
    polar m (C a) w = a := by
  induction m with
  | zero => simp [polar]
  | succ m ih => simp [polar, ih]

theorem polar_C_mul (m : ℕ) (a : R) (F : R[X]) (w : Fin (width m) → Bool) :
    polar m (C a * F) w = a * polar m F w := by
  induction m generalizing F with
  | zero => simp [polar]
  | succ m ih =>
    simp only [polar, coeff_C_mul, map_mul, mul_assoc, ← mul_sub, ih]

theorem polar_sum {ι : Type} (s : Finset ι) (m : ℕ) (F : ι → R[X])
    (w : Fin (width m) → Bool) :
    polar m (∑ i ∈ s, F i) w = ∑ i ∈ s, polar m (F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polar_C m (0 : R) w
  | @insert i s a ih =>
    rw [sum_insert a, sum_insert a, ← ih, ← sub_eq_iff_eq_add, ← polar_sub]
    simp

theorem polar_map (φ : R →+* S) (m : ℕ) (F : R[X]) (w : Fin (width m) → Bool) :
    polar m (F.map φ) w = φ (polar m F w) := by
  induction m generalizing F with
  | zero => simp [polar, coeff_map]
  | succ m ih =>
    rw [polar, polar, ← ih]
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, coeff_map, rootsAt,
      Polynomial.map_prod, Polynomial.map_X, apply_ite φ, map_zero, map_one]

theorem width_ge (m : ℕ) : m ≤ width m := by
  cases m with
  | zero => exact le_rfl
  | succ m => rw [width]; omega

end Rati.Condensation.Law.BitPoly
