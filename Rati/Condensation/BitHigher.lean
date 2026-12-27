/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitContact
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# An integral first-derivative test for arbitrary order
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p q : ℝ} {P F Q : ℤ[X]} {r : ℕ}

theorem pow_dvd_map (z : aeval p Q = 0) (h : Q ^ r ∣ P) :
    (X - C p)^r ∣ P.map (algebraMap ℤ ℝ) := by
  rw [aeval_def,eval₂_eq_eval_map] at z
  obtain ⟨A,rfl⟩ := h
  rw [Polynomial.map_mul,Polynomial.map_pow]
  exact dvd_mul_of_dvd_left
    (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (show IsRoot _ p from z)) _) _

theorem pow_dvd_of_slope {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    {x : A} {G : A[X]} (v : G.IsRoot x) (h : (X - C x) ^ r ∣ derivative G) :
    (X - C x) ^ (r+1) ∣ G := by
  by_cases b : G = 0
  · rw [b]; exact dvd_zero _
  apply (le_rootMultiplicity_iff b).mp
  apply lt_rootMultiplicity_of_isRoot_iterate_derivative b
  intro m e
  cases m with
  | zero => exact v
  | succ m =>
    rw [Function.iterate_succ_apply]
    exact dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega : r-m ≠ 0)).trans
      (pow_sub_dvd_iterate_derivative_of_pow_dvd m h))

theorem contact_of_slope (z : aeval p Q = 0) (v : aeval p P = q)
    (h : Q ^ r ∣ derivative P) : Contact p q (r+1) P := by
  apply pow_dvd_of_slope
  · rw [IsRoot.def,eval_sub,eval_C,← eval₂_eq_eval_map,← aeval_def,v,sub_self]
  rw [map_sub,derivative_C,sub_zero,derivative_map]
  exact pow_dvd_map z h

/-- With the minimal relation in hand, all higher derivative conditions
reduce to one divisibility in the integer polynomial ring. -/
theorem contact_iff (i : Irreducible Q) (z : aeval p Q = 0) :
    Contact p q (r+1) P ↔ aeval p P = q ∧ Q ^ r ∣ derivative P := by
  refine ⟨fun a => ⟨a.value (Nat.succ_pos _),int_power i z ?_⟩,
    fun ⟨v,h⟩ => contact_of_slope z v h⟩
  have h := pow_sub_one_dvd_derivative_of_pow_dvd a
  rwa [Nat.add_sub_cancel,map_sub,derivative_C,sub_zero,derivative_map] at h

theorem Contact.replace (h : Contact p q r P) (z : aeval p Q = 0)
    (v : Q ^ r ∣ F - P) : Contact p q r F := by
  have c := pow_dvd_map z v
  rw [Polynomial.map_sub] at c
  unfold Contact
  rw [← sub_add_sub_cancel (F.map _) (P.map _) _]
  exact dvd_add c h

theorem Contact.sub {y : ℝ} (a : Contact p q r P) (b : Contact p y r F) :
    Contact p (q-y) r (P-F) := by
  unfold Contact
  rw [Polynomial.map_sub,map_sub,sub_sub_sub_comm]
  exact dvd_sub a b

theorem Contact.add {y : ℝ} (a : Contact p q r P) (b : Contact p y r F) :
    Contact p (q+y) r (P+F) := by
  unfold Contact
  rw [Polynomial.map_add,map_add,add_sub_add_comm]
  exact dvd_add a b

theorem Contact.sum {D : Type} [Fintype D] {y : D → ℝ} {H : D → ℤ[X]}
    (h : ∀ d, Contact p (y d) r (H d)) :
    Contact p (∑ d, y d) r (∑ d, H d) := by
  unfold Contact
  rw [Polynomial.map_sum,map_sum,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun d _ => h d

theorem contact_C (p : ℝ) (r : ℕ) (a : ℤ) : Contact p a r (C a) := by
  simp [Contact]

end Rati.Condensation.Law.BitPoly
