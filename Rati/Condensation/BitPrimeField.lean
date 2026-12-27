/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitFieldTest

/-!
# A dichotomy in prime degree
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open IntermediateField Module
variable {p y : ℝ} {Q : ℤ[X]}

theorem bias_degree (i : Irreducible Q) (z : aeval p Q = 0) :
    finrank ℚ ℚ⟮p⟯ = Q.natDegree := by
  have v : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    ((primitive i z).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp i
  have h := rational_integral i z
  have b := (aeval_map_algebraMap ℚ p Q).trans z
  rw [adjoin.finrank h,← natDegree_map_eq_of_injective (by intro x y e; simpa using e :
    Function.Injective (algebraMap ℤ ℚ)) Q]
  exact le_antisymm (natDegree_le_of_dvd (minpoly.dvd ℚ p b) v.ne_zero)
    (natDegree_le_of_dvd ((v.dvd_iff_aeval_eq_zero b).mp (minpoly.aeval ℚ p))
      (minpoly.ne_zero h))

theorem repeatField_degree (i : Irreducible Q) (z : aeval p Q = 0) :
    finrank ℚ (repeatField p) ∣ Q.natDegree := by
  rw [← bias_degree i z]
  exact finrank_dvd_of_le_right (repeatField_le p)

/-- At prime degree a failed slope test leaves only rational values.
The two endpoint tests already hold whenever a nontrivial row repeats. -/
theorem prime_repeatField (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (g : Nat.Prime Q.natDegree)
    (b : ¬ IsCoprime Q (derivative Q)) :
    repeatField p = ⊥ := by
  have := adjoin.finiteDimensional (rational_integral i z)
  rcases (Nat.dvd_prime g).mp (repeatField_degree i z) with h|h
  · exact finrank_eq_one_iff.mp h
  rw [← bias_degree i z] at h
  exact (b ((repeatField_eq_iff i z l).mp (eq_of_le_of_finrank_eq (repeatField_le p) h))).elim

theorem RepeatValue.rational (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (g : Nat.Prime Q.natDegree)
    (b : ¬ IsCoprime Q (derivative Q)) (h : RepeatValue Q p y) :
    ∃ q : ℚ, (q : ℝ) = y := by
  have t := ((repeat_iff_field i z l).mp h).2
  rwa [prime_repeatField i z l g b,mem_bot] at t

end Rati.Condensation.Law.BitPoly
