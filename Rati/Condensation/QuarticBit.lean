/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ReductionModTwo
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A copyable quartic with no uniform denominator

The two unit endpoints and the integral Bézout identity permit
copying. Reduction modulo two proves irreducibility and the two
coefficients 13 and −90 already force the denominator base to be one.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

def quartic : ℤ[X] := 1 + C 13 * X - C 90 * X ^ 2 + C 150 * X ^ 3 - C 75 * X ^ 4

private theorem mod_two : Irreducible ((X : (ZMod 2)[X]) ^ 4 + X + 1) := by
  let f := (X : (ZMod 2)[X]) ^ 4 + X + 1
  have d : f.natDegree = 4 := by unfold f; compute_degree!
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (show 0 < f.natDegree by omega), Nat.card_zmod,d]
  constructor
  · refine ⟨f ^ 3 - 1,?_⟩
    calc
      _ = f ^ (2 ^ 2) - f := by
        unfold f
        rw [add_pow_char_pow,add_pow_char_pow]
        ring
      _ = _ := by ring
  intro m h e
  have v : m ∣ 2 := by
    have l := Nat.le_of_dvd (by decide) h
    interval_cases m <;> first | decide | contradiction
  apply IsCoprime.of_isCoprime_of_dvd_right _ (dvd_pow_pow_sub_self_of_dvd v)
  refine ⟨1,-1,?_⟩
  rw [CharTwo.sub_eq_add]
  ring

theorem quartic_irreducible : Irreducible quartic := by
  have e : quartic.map (Int.castRingHom (ZMod 2)) = X ^ 4 + X + 1 := by
    simp only [quartic,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_one,
      Polynomial.map_mul,map_C,map_X,Polynomial.map_pow,Int.coe_castRingHom]
    rw [show ((13 : ℤ) : ZMod 2) = 1 by decide,show ((90 : ℤ) : ZMod 2) = 0 by decide,
      show ((150 : ℤ) : ZMod 2) = 0 by decide,show ((75 : ℤ) : ZMod 2) = 1 by decide,
      C_0,C_1,CharTwo.sub_eq_add,CharTwo.sub_eq_add]
    ring
  apply irreducible_of_mod_two (by simp [quartic]) (by rw [e]; exact mod_two)
  rw [e]
  exact le_trans (show quartic.natDegree ≤ 4 by unfold quartic; compute_degree!)
    (ge_of_eq (by compute_degree!))

theorem quartic_passes : Passes quartic := by
  refine ⟨by norm_num [quartic],by norm_num [quartic],
    -220 + 2800 * X - 4400 * X ^ 2,
    17 + 240 * X - 1250 * X ^ 2 + 1100 * X ^ 3,?_⟩
  norm_num [quartic,derivative_mul,derivative_pow]
  ring

theorem quartic_base : base quartic = 1 := by
  have t := base_dvd_iff.mp (dvd_refl (base quartic))
  have a := t 1 (by decide)
  have b := t 2 (by decide)
  simp only [quartic,coeff_add,coeff_sub,coeff_one,coeff_C_mul,coeff_X] at a b
  norm_num at a b
  have d : (base quartic : ℤ) ∣ 1 := by
    rw [show (1 : ℤ) = 7 * 13 + (-90) by norm_num]
    exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_neg.mpr b)
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast d)

end Rati.Condensation.Law.BitPoly
