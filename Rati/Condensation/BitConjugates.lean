/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitRepeatValue
public import Rati.Condensation.BitJointRing
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The conjugates on which a repeatable label has to agree
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p y : ℝ} {Q H : ℤ[X]}

/-- Include ℤ[p] into the complex numbers. -/
def complexIn (p : ℝ) := Complex.ofRealHom.comp (biasRing p).subtype

theorem eval_complex (p : ℝ) (t : ℂ) (H : ℤ[X]) :
    eval t ((over p H).map (complexIn p)) = aeval t H := by
  rw [over,Polynomial.map_map, RingHom.ext_int
    ((complexIn p).comp (algebraMap ℤ (biasRing p))) (algebraMap ℤ ℂ), eval_map,aeval_def]

/-- A conjugate t collides with p if p-t has no inverse in ℤ[p,t].
The coefficient ring uses the actual bias, even for a nonmonic Q. -/
def Collides (p : ℝ) (t : ℂ) := Collision (complexIn p) (atBias p X) t

theorem collides_iff (p : ℝ) (t : ℂ) :
    Collides p t ↔ ¬∃ U : (biasRing p)[X],
      ((p:ℂ) - t) * eval t (U.map (complexIn p)) = 1 := by
  have e : complexIn p (atBias p X) = (p : ℂ) := by
    change ((aeval p (X : ℤ[X]) : ℝ) : ℂ) = _
    rw [aeval_X]
  rw [Collides,Collision,e]

/-- Local constancy has a finite test over the conjugates. A nonunit
difference forces equality of the values. -/
theorem diagonal_iff_collision (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) :
    Diagonal Q p H ↔
      ∀ t : ℂ, aeval t Q = 0 → Collides p t → aeval t H = (aeval p H : ℝ) := by
  have u : IsUnit ((over p Q).coeff 0) := by
    rw [coeff_map,coeff_zero_eq_eval_zero]
    exact l.map _
  have v : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    ((primitive i z).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp i
  have a : ((over p Q).map (complexIn p)).Separable := by
    have t := v.separable.map (f := algebraMap ℚ ℂ)
    rw [Polynomial.map_map] at t
    rw [over,Polynomial.map_map,RingHom.ext_int
      ((complexIn p).comp (algebraMap ℤ (biasRing p))) ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))]
    exact t
  have j : Function.Injective (complexIn p) :=
    Complex.ofReal_injective.comp (biasRing p).subtype_injective
  unfold Diagonal
  rw [vanishes_iff_collision _ j u (IsAlgClosed.splits _) a]
  simp only [eval_complex,Polynomial.map_sub,map_C,eval_sub,eval_C,sub_eq_zero]
  rfl

/-- Any chosen polynomial for the row entry may be used. -/
theorem repeat_iff_collision (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (e : aeval p H = y) :
    RepeatValue Q p y ↔ PositiveValue Q p y ∧
      ∀ t : ℂ, aeval t Q = 0 → Collides p t → aeval t H = (y : ℂ) := by
  subst y
  rw [← diagonal_iff_collision i z l]
  refine and_congr_right fun _ => ⟨?_,fun b => ⟨H,rfl,b⟩⟩
  rintro ⟨P,b,u⟩
  exact u.congr i z b.symm

end Rati.Condensation.Law.BitPoly
