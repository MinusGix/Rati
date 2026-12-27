/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitProduct
import Mathlib.Algebra.Polynomial.Mirror
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.Nat.Prime.Int

/-!
# The irreducible polynomial of a reciprocal prime radical
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {P : ℤ[X]} {M d : ℕ}

private theorem mirror_unit (h : IsUnit P) : IsUnit P.mirror := by
  obtain ⟨a,b,rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [mirror_C]
  exact b.map C

private theorem mirror_irreducible (h : Irreducible P) : Irreducible P.mirror := by
  constructor
  · intro u
    exact h.not_isUnit (by simpa only [mirror_mirror] using mirror_unit u)
  intro a b e
  have v := congrArg mirror e
  rw [mirror_mirror,mirror_mul_of_domain] at v
  rcases h.isUnit_or_isUnit v with l | r
  · exact Or.inl (by simpa only [mirror_mirror] using mirror_unit l)
  exact Or.inr (by simpa only [mirror_mirror] using mirror_unit r)

private theorem eisenstein (q : M.Prime) (l : 0 < d) :
    Irreducible ((X : ℤ[X]) ^ d - C (M : ℤ)) := by
  have u := monic_X_pow_sub_C (M : ℤ) l.ne'
  have p := Nat.prime_iff_prime_int.mp q
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime p.ne_zero).mpr p) ?_ ?_ ?_ ?_ u.isPrimitive
  · rw [u.leadingCoeff,Ideal.mem_span_singleton]
    exact p.not_dvd_one
  · intro n e
    rw [degree_X_pow_sub_C l] at e
    have b : n < d := by exact_mod_cast e
    rw [Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,ite_eq_right (fun a => (b.ne a).elim),
      zero_sub,coeff_C]
    split <;> simp
  · rw [degree_X_pow_sub_C l]
    exact WithBot.coe_lt_coe.mpr l
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,coeff_C]
  simp only [l.ne,ite_false,ite_true,zero_sub,dvd_neg,sq]
  intro h
  exact p.not_dvd_one ((mul_dvd_mul_iff_left p.ne_zero).mp (by simpa using h))

/-- The positive root is M to the power minus one over d. -/
def radical (M d : ℕ) : ℤ[X] := 1 - C (M : ℤ) * X ^ d

theorem radical_irreducible (q : M.Prime) (l : 0 < d) :
    Irreducible (radical M d) := by
  let f := (X : ℤ[X]) ^ d - C (M : ℤ)
  have a : f.natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    simp [f,coeff_X_pow,l.ne,q.ne_zero]
  have e : f.mirror = radical M d := by
    rw [mirror,a,pow_zero,mul_one,reverse]
    unfold f radical
    rw [natDegree_X_pow_sub_C,reflect_sub,reflect_monomial,reflect_C,revAt_le le_rfl,
      tsub_self,pow_zero]
  rw [← e]
  exact mirror_irreducible (eisenstein q l)

end Rati.Condensation.Law.BitPoly
