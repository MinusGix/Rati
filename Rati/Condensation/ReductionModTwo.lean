/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitBase
import Mathlib.Algebra.Field.ZMod

/-!
# Testing irreducibility modulo two with constant coefficient one
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

theorem irreducible_of_mod_two {q : ℤ[X]} (u : eval 0 q = 1)
    (h : Irreducible (q.map (Int.castRingHom (ZMod 2))))
    (d : q.natDegree ≤ (q.map (Int.castRingHom (ZMod 2))).natDegree) :
    Irreducible q := by
  let φ := Int.castRingHom (ZMod 2)
  refine ⟨fun w => h.not_isUnit (w.map (mapRingHom φ)),fun a b w => ?_⟩
  rw [w,eval_mul] at u
  rw [w,Polynomial.map_mul] at h d
  have t := mul_ne_zero_iff.mp h.ne_zero
  have x : a ≠ 0 := fun e => t.1 (by rw [e,Polynomial.map_zero])
  have y : b ≠ 0 := fun e => t.2 (by rw [e,Polynomial.map_zero])
  rw [natDegree_mul x y,natDegree_mul t.1 t.2] at d
  have l : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
  have r : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
  change a.natDegree + b.natDegree ≤ (a.map φ).natDegree + (b.map φ).natDegree at d
  rcases h.isUnit_or_isUnit rfl with p | p
  · have z : (a.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit p
    left
    rw [eq_C_of_natDegree_eq_zero (show a.natDegree = 0 by omega),coeff_zero_eq_eval_zero]
    exact (IsUnit.of_mul_eq_one _ u).map C
  · have z : (b.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit p
    right
    rw [eq_C_of_natDegree_eq_zero (show b.natDegree = 0 by omega),coeff_zero_eq_eval_zero]
    exact (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans u)).map C

end Rati.Condensation.Law.BitPoly
