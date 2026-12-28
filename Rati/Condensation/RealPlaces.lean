/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FractionArithmetic

/-!
# Finitely many real sign tests for each source

On the common subring of the weights and the source field,
every nonnegative specialization of the weights agrees with
a real embedding of that field. There may be infinitely many
different specializations on the weights themselves.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E : Type} [Fintype E] {σ : Law E}

/-- Restrict any real image to the algebraic intersection. It
extends to the entire source field because that intersection
already generates the field. -/
theorem extend_image (φ : sourceRing σ →+* ℝ) :
    ∃ ι : sourceField σ →ₐ[ℚ] ℝ, ∀ (x : sourceField σ) (a : x.val ∈ sourceRing σ),
      ι x = φ ⟨x.val,a⟩ := by
  let B := sourceRing σ ⊓ (sourceField σ).toSubring
  let u : B →+* sourceRing σ := Subring.inclusion inf_le_left
  have a : Injective (φ.comp u) := by
    refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
    apply Subtype.ext
    by_contra b
    have k := (sourceField_comparison σ).algebraic ⟨x.val,x.property.2⟩
    exact algebraic_ne_zero (u x) k b φ h
  let f : FractionRing B →+* ℝ := IsFractionRing.lift B.subtype_injective
  let g : FractionRing B →+* ℝ := IsFractionRing.lift a
  have v (x : B) : f (algebraMap B (FractionRing B) x) = x.val :=
    IsFractionRing.lift_algebraMap B.subtype_injective x
  have w : sourceField σ ≤ f.fieldRange := by
    apply Subfield.closure_le.mpr
    rintro x ⟨m,c⟩
    let y : B := ⟨x,m,c.mem () m⟩
    exact RingHom.mem_fieldRange.mpr ⟨_,v y⟩
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  let b := Subring.inclusion (show (sourceField σ).toSubring ≤ f.range from fun x h => w h)
  let i : sourceField σ →+* ℝ := g.comp (e.symm.toRingHom.comp b)
  refine ⟨{ i with commutes' := fun q => map_ratCast i q },fun x h => ?_⟩
  let y : B := ⟨x.val,h,x.property⟩
  have d : b x = e (algebraMap B (FractionRing B) y) := Subtype.ext (v y).symm
  change g (e.symm (b x)) = φ ⟨x.val,h⟩
  rw [d,e.symm_apply_apply]
  exact IsFractionRing.lift_algebraMap a y

/-- The real embeddings compatible with a nonnegative law on
the original alphabet. This set depends only on the source. -/
def places (σ : Law E) : Set (sourceField σ →ₐ[ℚ] ℝ) :=
  {ι | ∃ φ : sourceRing σ →+* ℝ, (∀ e, 0 ≤ φ (weight σ e)) ∧
    ∀ (x : sourceField σ) (a : x.val ∈ sourceRing σ), ι x = φ ⟨x.val,a⟩}

theorem places_finite (σ : Law E) : (places σ).Finite := by
  let _ := minpoly.AlgHom.fintype ℚ (sourceField σ) ℝ
  exact Set.toFinite _

theorem places_nonempty (σ : Law E) : (places σ).Nonempty := by
  obtain ⟨ι,u⟩ := extend_image (sourceRing σ).subtype
  exact ⟨ι,_,fun e => (σ.pos e).le,u⟩

theorem places_bound (σ : Law E) :
    (places σ).ncard ≤ Module.finrank ℚ (sourceField σ) := by
  let _ := minpoly.AlgHom.fintype ℚ (sourceField σ) ℝ
  exact (Set.ncard_le_card _).trans (card_algHom_le_finrank ℚ (sourceField σ) ℝ)

theorem positive_iff_places {x : ℝ} (h : x ∈ sourceField σ) :
    Positive σ x ↔ x ∈ sourceRing σ ∧ ∀ ι ∈ places σ, 0 < ι ⟨x,h⟩ := by
  refine ⟨?_,?_⟩
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro ι ⟨φ,l,v⟩
    rw [v _ a]
    exact b φ l
  rintro ⟨a,b⟩
  refine ⟨a,fun φ l => ?_⟩
  obtain ⟨ι,t⟩ := extend_image φ
  exact (b ι ⟨φ,l,t⟩).trans_eq (t _ a)

end Rati.Condensation.Law.Marginal.Arithmetic
