/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitConjugates
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The intermediate field associated with a bias
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open IntermediateField
variable {p : ℝ} {t : ℂ} {Q H : ℤ[X]}

/-- The subfield of ℚ(p) fixed by every embedding which sends p to
a conjugate colliding with it. This field depends only on the source. -/
def repeatField (p : ℝ) : IntermediateField ℚ ℝ where
  carrier := {y | ∃ a : ℚ⟮p⟯, (a : ℝ) = y ∧
    ∀ f : ℚ⟮p⟯ →ₐ[ℚ] ℂ, Collides p (f (AdjoinSimple.gen ℚ p)) → f a = (y : ℂ)}
  zero_mem' := ⟨0,rfl,fun f _ => by simp⟩
  one_mem' := ⟨1,rfl,fun f _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl,h⟩ ⟨b,rfl,k⟩
    exact ⟨a+b,rfl,fun f e => by rw [map_add,h f e,k f e,Complex.ofReal_add]⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl,h⟩ ⟨b,rfl,k⟩
    exact ⟨a*b,rfl,fun f e => by rw [map_mul,h f e,k f e,Complex.ofReal_mul]⟩
  algebraMap_mem' := by
    intro x
    exact ⟨algebraMap ℚ ℚ⟮p⟯ x,rfl,fun f _ => by rw [f.commutes]; simp⟩
  inv_mem' := by
    rintro _ ⟨a,rfl,h⟩
    exact ⟨a⁻¹,rfl,fun f e => by rw [map_inv₀,h f e,Complex.ofReal_inv]⟩

theorem repeatField_le (p : ℝ) : repeatField p ≤ ℚ⟮p⟯ := by
  rintro _ ⟨a,rfl,_⟩
  exact a.property

/-- An integral polynomial evaluated inside the simple extension. -/
def genValue (p : ℝ) (H : ℤ[X]) : ℚ⟮p⟯ :=
  aeval (AdjoinSimple.gen ℚ p) (H.map (algebraMap ℤ ℚ))

theorem genValue_coe (p : ℝ) (H : ℤ[X]) : (genValue p H : ℝ) = aeval p H := by
  change (ℚ⟮p⟯).val _ = _
  rw [genValue,← aeval_algHom_apply,aeval_map_algebraMap]
  rfl

theorem genValue_map (f : ℚ⟮p⟯ →ₐ[ℚ] ℂ) (H : ℤ[X]) :
    f (genValue p H) = aeval (f (AdjoinSimple.gen ℚ p)) H := by
  rw [genValue,← aeval_algHom_apply,aeval_map_algebraMap]

theorem rational_integral (i : Irreducible Q) (z : aeval p Q = 0) : IsIntegral ℚ p :=
  IsAlgebraic.isIntegral ⟨Q.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff
    (by intro x y e; simpa using e : Function.Injective (algebraMap ℤ ℚ))).mpr i.ne_zero,
    (aeval_map_algebraMap ℚ p Q).trans z⟩

theorem realize_conjugate (i : Irreducible Q) (z : aeval p Q = 0) (a : aeval t Q = 0) :
    ∃ f : ℚ⟮p⟯ →ₐ[ℚ] ℂ, f (AdjoinSimple.gen ℚ p) = t := by
  have v : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    ((primitive i z).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp i
  have h := rational_integral i z
  have b := (v.dvd_iff_aeval_eq_zero ((aeval_map_algebraMap ℚ p Q).trans z)).mp
    (minpoly.aeval ℚ p)
  have e := (v.dvd_iff_aeval_eq_zero ((aeval_map_algebraMap ℚ t Q).trans a)).mpr b
  let x : {t // t ∈ (minpoly ℚ p).aroots ℂ} := ⟨t,mem_aroots.mpr ⟨minpoly.ne_zero h,e⟩⟩
  exact ⟨_,algHomAdjoinIntegralEquiv_symm_apply_gen ℚ h x⟩

end Rati.Condensation.Law.BitPoly
