/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitNecessary
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Integer divisibility from an insensitive event
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p q : ℝ} {Q R F : ℤ[X]} {k : ℕ}

/-- A probability polynomial equals q with contact of order k at p. -/
def Contact (p q : ℝ) (k : ℕ) (F : ℤ[X]) : Prop :=
  (X - C p) ^ k ∣ F.map (algebraMap ℤ ℝ) - C q

theorem Contact.value (a : Contact p q k F) (l : 0 < k) : aeval p F = q := by
  have h := dvd_iff_isRoot.mp ((dvd_pow_self _ l.ne').trans a)
  rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at h
  rwa [aeval_def,eval₂_eq_eval_map]

theorem Contact.alg (a : Contact p q k F) (l : 0 < k) (b : IsAlgebraic ℤ p) :
    IsAlgebraic ℤ q := by
  rw [← a.value l]
  clear a
  induction F using Polynomial.induction_on' with
  | add A B v w => rw [map_add]; exact v.add w
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    exact (isAlgebraic_algebraMap x).mul (b.pow n)

/-- Transfer root multiplicity back to the integer polynomial ring,
even for a nonmonic irreducible polynomial. -/
theorem int_power (i : Irreducible Q) (z : aeval p Q = 0)
    (a : (X - C p) ^ k ∣ F.map (algebraMap ℤ ℝ)) : Q ^ k ∣ F := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    by_cases h : F = 0
    · simp [h]
    have b : aeval p F = 0 := by
      rw [aeval_def,eval₂_eq_eval_map]
      exact dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.succ_pos _).ne').trans a)
    obtain ⟨G,rfl⟩ := int_dvd i z b
    have y := (Polynomial.map_ne_zero_iff
      (show Function.Injective (algebraMap ℤ ℝ) by intro x y e; simpa using e)).mpr h
    rw [Polynomial.map_mul] at a y
    have t := (le_rootMultiplicity_iff y).mpr a
    rw [rootMultiplicity_mul y] at t
    have v : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
      ((primitive i z).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp i
    have u := rootMultiplicity_le_one_of_separable
      (v.separable.map (f := algebraMap ℚ ℝ)) p
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at u
    rw [pow_succ']
    exact mul_dvd_mul dvd_rfl (ih ((le_rootMultiplicity_iff
      (right_ne_zero_of_mul y)).mp (by omega)))

/-- Composing with an integer relation of q preserves all k zeros. -/
theorem Contact.comp_dvd (a : Contact p q k F) (i : Irreducible Q) (z : aeval p Q = 0)
    (b : aeval q R = 0) : Q ^ k ∣ R.comp F := by
  apply int_power i z
  rw [Polynomial.map_comp]
  rw [aeval_def,eval₂_eq_eval_map] at b
  obtain ⟨G,e⟩ := dvd_iff_isRoot.mpr (show IsRoot _ q from b)
  rw [e,mul_comp,sub_comp,X_comp,C_comp]
  exact dvd_mul_of_dvd_left a _

/-- The largest absolute endpoint value of an integer polynomial. -/
def ends (R : ℤ[X]) := max (eval 0 R).natAbs (eval 1 R).natAbs

theorem Contact.at_end {e : ℤ} (a : Contact p q k F)
    (i : Irreducible Q) (z : aeval p Q = 0) (b : aeval q R = 0) :
    eval e Q ^ k ∣ eval (eval e F) R := by
  obtain ⟨G,h⟩ := a.comp_dvd i z b
  exact ⟨eval e G,by rw [← eval_comp,h,eval_mul,eval_pow]⟩

/-- An endpoint obstruction for an arbitrary output probability.
The input endpoint grows exponentially in the inspection order. -/
theorem Contact.bound {e : ℤ} (a : Contact p q k F)
    (i : Irreducible Q) (z : aeval p Q = 0) (b : aeval q R = 0)
    (l : eval 0 R ≠ 0) (r : eval 1 R ≠ 0) (t : eval e F = 0 ∨ eval e F = 1) :
    (eval e Q).natAbs ^ k ≤ ends R := by
  have u := Int.natAbs_dvd_natAbs.mpr (a.at_end (e := e) i z b)
  rw [Int.natAbs_pow] at u
  rcases t with t | t <;> rw [t] at u
  · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr l) u).trans (le_max_left _ _)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr r) u).trans (le_max_right _ _)

theorem Contact.ends_bound (a : Contact p q k F)
    (i : Irreducible Q) (z : aeval p Q = 0) (j : Irreducible R) (b : aeval q R = 0)
    (v : q ∈ Set.Ioo (0 : ℝ) 1) (s : eval 0 F = 0 ∨ eval 0 F = 1)
    (t : eval 1 F = 0 ∨ eval 1 F = 1) : ends Q ^ k ≤ ends R := by
  have l := eval_ne_zero j b (e := 0) (by simpa using v.1.ne')
  have r := eval_ne_zero j b (e := 1) (by simpa using v.2.ne)
  unfold ends
  rcases max_choice (eval 0 Q).natAbs (eval 1 Q).natAbs with h|h <;> rw [h]
  · exact a.bound i z b l r s
  exact a.bound i z b l r t

theorem units_of_bounds (i : Irreducible Q) (z : aeval p Q = 0) (v : p ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (a : ends Q ^ N ≤ N) : IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) := by
  have t : ends Q < 2 := lt_of_not_ge fun c =>
    (Nat.lt_two_pow_self (n := N)).not_ge ((Nat.pow_le_pow_left c N).trans a)
  have l := Int.natAbs_pos.mpr (eval_ne_zero i z (e := 0) (by simpa using v.1.ne'))
  have r := Int.natAbs_pos.mpr (eval_ne_zero i z (e := 1) (by simpa using v.2.ne))
  simp only [Int.isUnit_iff_natAbs_eq]
  unfold ends at t
  omega

end Rati.Condensation.Law.BitPoly
