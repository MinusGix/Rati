/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitSlopeLift
import Rati.Condensation.BitIntersection
import Mathlib.RingTheory.Polynomial.Basic

/-!
# One identity on the diagonal of two copies of the bias
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p : ℝ} {Q H P : ℤ[X]} {r : ℕ}

/-- The coefficient ring ℤ[p], retaining exactly the allowed denominators. -/
def biasRing (p : ℝ) : Subring ℝ := (aeval p : ℤ[X] →ₐ[ℤ] ℝ).toRingHom.range

def atBias (p : ℝ) : ℤ[X] →+* biasRing p :=
  (aeval p : ℤ[X] →ₐ[ℤ] ℝ).toRingHom.rangeRestrict

theorem atBias_surjective (p : ℝ) : Function.Surjective (atBias p) :=
  RingHom.rangeRestrict_surjective _

instance (p : ℝ) : IsNoetherianRing (biasRing p) :=
  isNoetherianRing_of_surjective _ _ (atBias p) (atBias_surjective p)

theorem atBias_eq (p : ℝ) (P : ℤ[X]) : (atBias p P).val = aeval p P := rfl

theorem atBias_zero (z : aeval p Q = 0) : atBias p Q = 0 := Subtype.ext z

abbrev over (p : ℝ) (H : ℤ[X]) := H.map (algebraMap ℤ (biasRing p))

theorem eval_over (p : ℝ) (P : ℤ[X]) : eval (atBias p X) (over p P) = atBias p P := by
  apply (biasRing p).subtype_injective
  rw [← eval_map_apply]
  unfold over
  rw [Polynomial.map_map, RingHom.ext_int
    ((biasRing p).subtype.comp (algebraMap ℤ (biasRing p))) (algebraMap ℤ ℝ)]
  change eval (aeval p X) (P.map _) = aeval p P
  rw [aeval_X, aeval_def, eval₂_eq_eval_map]

/-- A single polynomial identity along the diagonal of two copies
of the bias. The multiplier W must take value 1 at the diagonal. -/
def Diagonal (Q : ℤ[X]) (p : ℝ) (H : ℤ[X]) :=
  VanishesAt (over p Q) (atBias p X) (over p H - C (atBias p H))

theorem Diagonal.congr (i : Irreducible Q) (z : aeval p Q = 0)
    (h : Diagonal Q p H) (e : aeval p P = aeval p H) : Diagonal Q p P := by
  obtain ⟨W,v,c⟩ := h
  have b := int_dvd i z (H := P-H) (by rw [map_sub,e,sub_self])
  have a := Polynomial.map_dvd (algebraMap ℤ (biasRing p)) b
  rw [Polynomial.map_sub] at a
  have g : atBias p P = atBias p H := Subtype.ext e
  refine ⟨W,v,?_⟩
  rw [g,← sub_add_sub_cancel (over p P) (over p H),mul_add]
  exact dvd_add (dvd_mul_of_dvd_right a _) c

theorem Diagonal.of_all (i : Irreducible Q) (z : aeval p Q = 0)
    (h : ∀ r : ℕ, ∃ P, Contact p (aeval p H) (r+1) P) : Diagonal Q p H := by
  suffices ∀ k : ℕ, ∃ F, (X - C (atBias p X)) ^ k ∣ F ∧
      over p Q ∣ (over p H - C (atBias p H)) - F by
    obtain ⟨W,b,c⟩ := all_powers.mp this
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_one,sub_eq_zero] at b
    exact ⟨W,b,c⟩
  intro k
  obtain ⟨P,a⟩ := h k
  obtain ⟨b,c⟩ := (contact_iff i z).mp a
  refine ⟨over p P - C (atBias p H),?_,?_⟩
  · apply (pow_dvd_pow _ (Nat.le_succ k)).trans
    apply pow_dvd_of_slope
    · rw [IsRoot.def,eval_sub,eval_C,eval_over,show atBias p P = atBias p H from Subtype.ext b,
        sub_self]
    have t : (X - C (atBias p X)) ∣ over p Q := by
      rw [dvd_iff_isRoot,IsRoot.def,eval_over,atBias_zero z]
    have l := Polynomial.map_dvd (algebraMap ℤ (biasRing p)) c
    rw [Polynomial.map_pow] at l
    rw [map_sub,derivative_C,sub_zero,derivative_map]
    exact (pow_dvd_pow_of_dvd t k).trans l
  rw [sub_sub_sub_cancel_right]
  unfold over
  rw [← Polynomial.map_sub]
  exact Polynomial.map_dvd _ (int_dvd i z (H := H-P) (by rw [map_sub,b,sub_self]))

end Rati.Condensation.Law.BitPoly
