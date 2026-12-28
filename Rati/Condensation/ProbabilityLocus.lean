/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PointIdeal
import Rati.Condensation.PositiveMass

/-!
# The probability vectors satisfying the source relations

Nonnegative substitutions preserving all integer polynomial
relations are exactly the real specializations of the weight
ring allowed by the sign test.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function Rati.Learning

open MvPolynomial
variable {E R S : Type} [CommRing R] [CommRing S]
    {p : E → ℝ} {P : MvPolynomial E ℤ} {x : ℝ} {r : ℕ}

def substitute (s : E → R) : MvPolynomial E ℤ →+* R := eval₂Hom (Int.castRingHom R) s

@[simp] theorem substitute_X (s : E → R) (i : E) : substitute s (X i) = s i :=
  eval₂Hom_X' _ _ _

theorem substitute_map (s : E → R) (φ : R →+* S) (P : MvPolynomial E ℤ) :
    substitute (φ ∘ s) P = φ (substitute s P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [substitute]
  | add _ _ a b => rw [map_add,map_add,a,b,map_add]
  | mul_X _ i h => rw [map_mul,map_mul,h,substitute_X,substitute_X,map_mul,comp_apply]

theorem Contact.substitute_eq (a : Contact p (r + 1) x P) : substitute p P = x := by
  have b := a.value
  rw [eval_map] at b
  exact b

variable [Fintype E] {σ : Law E}

def locus (σ : Law E) : Set (E → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∀ F : MvPolynomial E ℤ, substitute σ.p.prob F = 0 → substitute p F = 0}

theorem in_simplex (a : p ∈ locus σ) : p ∈ Sampling.simplex E := by
  have t := a.2 (∑ i, X i - (1 : MvPolynomial E ℤ))
  refine Sampling.mem_simplex a.1 ?_
  simpa [σ.p.sum_eq_one,sub_eq_zero] using t

theorem in_locus_iff :
    p ∈ locus σ ↔ ∃ φ : sourceRing σ →+* ℝ,
      (∀ i, 0 ≤ φ (weight σ i)) ∧ φ ∘ weight σ = p := by
  constructor
  · intro a
    have b : Sampling.Compatible σ p := by
      intro n f w
      let F : MvPolynomial E ℤ := ∑ z, (∏ i, X (z i)) * (f z : MvPolynomial E ℤ)
      have h (u : E → ℝ) : substitute u F = Sampling.value u f := by
        simp only [F,map_sum,map_mul,map_prod,substitute_X,map_intCast,Sampling.value]
      rw [← h]
      exact a.2 F (by rw [h]; exact w)
    obtain ⟨φ,t⟩ := b.factors (in_simplex a)
    exact ⟨φ,fun i => by rw [t]; exact a.1 _,funext t⟩
  rintro ⟨φ,w,rfl⟩
  refine ⟨w,fun F b => ?_⟩
  rw [substitute_map]
  have e : substitute (weight σ) F = 0 := by
    apply (sourceRing σ).subtype_injective
    rw [map_zero,← substitute_map]
    exact b
  rw [e,map_zero]

theorem Contact.signs (a : Contact σ.p.prob (r + 1) x P) :
    Positive σ x ↔ ∀ y ∈ locus σ, 0 < substitute y P := by
  let z := substitute (weight σ) P
  have b : z.val = x := by
    change (sourceRing σ).subtype z = _
    unfold z
    rw [← substitute_map]
    exact a.substitute_eq
  constructor
  · rintro ⟨m,h⟩ y l
    obtain ⟨φ,w,rfl⟩ := in_locus_iff.mp l
    rw [substitute_map]
    exact (show φ ⟨x,m⟩ = φ z from congrArg φ (Subtype.ext b.symm)) ▸ h φ w
  intro h
  refine ⟨b ▸ z.property,fun φ w => ?_⟩
  have t := h _ (in_locus_iff.mpr ⟨φ,w,rfl⟩)
  rw [substitute_map] at t
  exact t.trans_eq (congrArg φ (Subtype.ext b))

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
