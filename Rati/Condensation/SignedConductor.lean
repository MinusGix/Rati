/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformInteger
import Rati.Condensation.ContactSubstitution
import Rati.Condensation.AlgebraicWeights

/-!
# One multiplier for all signed means of a given order

In the truncated Taylor algebra, the variables and the
corresponding constants differ by nilpotents. Adjoining these
constants to the integer polynomial image gives a finite module.
This makes the denominator bound independent of the target.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open MvPolynomial
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ} {x : ℝ}

theorem signed_conductor (σ : Law E) (r : ℕ) :
    ∃ M : ℤ, 0 < M ∧ ∀ x ∈ sourceRing σ, IsAlgebraic ℚ x → Signed σ r (M * x) := by
  let I := Jet.atPoint σ.p.prob ^ (r+1)
  let B := MvPolynomial E ℝ ⧸ I
  let π := Ideal.Quotient.mk I
  let f := π.comp (MvPolynomial.map (Int.castRingHom ℝ))
  let g := π.comp C
  let R := f.range
  have t : IsNoetherianRing R :=
    isNoetherianRing_of_surjective _ _ f.rangeRestrict f.rangeRestrict_surjective
  have e (x : ℝ) : g x ∈ R ↔ Signed σ r x := by
    rw [signed_contact_iff]
    exact exists_congr fun P => Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _
  let u (i : E) : B := g (σ.p i)
  let D := Algebra.adjoin R (Set.range u)
  have finite : Module.Finite R D := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
    rintro _ ⟨i,rfl⟩
    have b : IsIntegral R (π (X i)) := by
      have h : π (X i) ∈ R := ⟨X i,by simp [f]⟩
      exact isIntegral_algebraMap (x := (⟨_,h⟩ : R))
    have d : IsIntegral R (π (X i) - u i) := by
      apply IsIntegral.of_pow (Nat.succ_pos r)
      change IsIntegral R ((π (X i) - π (C (σ.p i))) ^ (r+1))
      rw [← map_sub,← map_pow]
      have a : π ((X i - C (σ.p i)) ^ (r+1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Jet.shift_mem σ.p.prob i) _)
      rw [a]
      exact isIntegral_zero
    simpa only [sub_sub_cancel] using b.sub d
  have h : sourceRing σ ≤ D.toSubring.comap g := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self (f := u) i)
  obtain ⟨M,l,b⟩ := Jet.uniform_integer D
  refine ⟨M,l,fun y m a => (e _).mp ?_⟩
  rw [map_mul,map_intCast]
  apply b (h m)
  obtain ⟨N,p,v⟩ := signed_multiple m a r
  exact ⟨N,p,by rw [← map_intCast g,← map_mul]; exact (e _).mpr v⟩

theorem signed_field (σ : Law E) (h : 1 ≤ r) :
    Subfield.closure (signedRing σ r : Set ℝ) = algebraicField σ := by
  refine le_antisymm (Subfield.closure_le.mpr fun x a =>
    algebraicField_mem (Signed.mem a) (Signed.algebraic a h)) ?_
  apply Subfield.closure_le.mpr
  rintro x ⟨m,a⟩
  obtain ⟨M,l,v⟩ := signed_multiple m a r
  have w := div_mem (Subfield.subset_closure (s := (signedRing σ r : Set ℝ)) v)
    (intCast_mem _ M)
  rw [mul_div_cancel_left₀ x (show (M:ℝ) ≠ 0 by positivity)] at w
  exact w

theorem signed_multiple_iff {x : ℝ} (m : x ∈ sourceRing σ) (h : 1 ≤ r) :
    (∃ M : ℤ, 0 < M ∧ Signed σ r (M * x)) ↔ IsAlgebraic ℚ x := by
  refine ⟨?_,fun a => signed_multiple m a r⟩
  rintro ⟨M,l,b⟩
  have d : M * x ∈ algebraicField σ := algebraicField_mem b.mem (b.algebraic h)
  have u := div_mem d (intCast_mem (algebraicField σ) M)
  rw [mul_div_cancel_left₀ x (show (M:ℝ) ≠ 0 by positivity)] at u
  exact (algebraicField_iff m).mp u

end Rati.Condensation.Law.Marginal.Arithmetic
