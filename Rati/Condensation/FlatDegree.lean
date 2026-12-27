/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Separable

/-!
# Repeated roots over an extension give degree bounds over the base field
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Flat
open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]
    {t : L} {p : K[X]} {r : ℕ}

omit [CharZero K] in
private theorem root {r : ℕ} (h : 0 < r)
    (z : (X - C t) ^ r ∣ p.map (algebraMap K L)) : aeval t p = 0 := by
  rw [aeval_def,eval₂_eq_eval_map]
  exact dvd_iff_isRoot.mp ((dvd_pow_self _ h.ne').trans z)

theorem minpoly_power (e : p ≠ 0)
    (z : (X - C t) ^ r ∣ p.map (algebraMap K L)) : minpoly K t ^ r ∣ p := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    have b := root (Nat.succ_pos r) z
    have a : IsAlgebraic K t := ⟨p,e,b⟩
    obtain ⟨q,rfl⟩ := minpoly.dvd K t b
    have y := (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr e
    rw [Polynomial.map_mul] at z y
    have h := (le_rootMultiplicity_iff y).mpr z
    rw [rootMultiplicity_mul y] at h
    have u := rootMultiplicity_le_one_of_separable
      ((minpoly.irreducible a.isIntegral).separable.map (f := algebraMap K L)) t
    have l := ih (right_ne_zero_of_mul e) ((le_rootMultiplicity_iff
      (right_ne_zero_of_mul y)).mp (by omega))
    rw [pow_succ']
    exact mul_dvd_mul dvd_rfl l

theorem degree_bound (e : p ≠ 0) (h : 0 < r)
    (z : (X - C t) ^ r ∣ p.map (algebraMap K L)) :
    IsAlgebraic K t ∧ r * (minpoly K t).natDegree ≤ p.natDegree := by
  refine ⟨⟨p,e,root h z⟩,?_⟩
  rw [← natDegree_pow]
  exact natDegree_le_of_dvd (minpoly_power e z) e

/-- Flatness to order r forces the derivative to contain
r copies of the minimal polynomial of the parameter. -/
theorem flat_bound {q : L} (e : p.natDegree ≠ 0) (h : 0 < r)
    (z : (X - C t) ^ (r + 1) ∣ p.map (algebraMap K L) - C q) :
    IsAlgebraic K t ∧ r * (minpoly K t).natDegree < p.natDegree := by
  have a := pow_sub_one_dvd_derivative_of_pow_dvd z
  rw [Nat.add_sub_cancel,map_sub,derivative_C,sub_zero,derivative_map] at a
  have b := degree_bound (mt derivative_eq_zero.mp e) h a
  exact ⟨b.1,b.2.trans_lt (natDegree_derivative_lt e)⟩

end Rati.Condensation.Law.Flat
