/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitField
import Mathlib.Tactic.Ring

/-!
# Repeatable probabilities are cut out by one subfield
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open IntermediateField
variable {p y : ℝ} {Q H : ℤ[X]}

theorem diagonal_iff_field (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) : Diagonal Q p H ↔ aeval p H ∈ repeatField p := by
  rw [diagonal_iff_collision i z l]
  constructor
  · intro h
    refine ⟨genValue p H,genValue_coe _ _,fun f a => ?_⟩
    have e : genValue p Q = 0 := Subtype.ext ((genValue_coe p Q).trans z)
    rw [genValue_map]
    exact h _ (by rw [← genValue_map,e,map_zero]) a
  rintro ⟨x,e,g⟩ t h a
  obtain ⟨f,rfl⟩ := realize_conjugate i z h
  have u : genValue p H = x := Subtype.ext ((genValue_coe p H).trans e.symm)
  rw [← genValue_map,u,g f a]

theorem repeat_iff_field (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) :
    RepeatValue Q p y ↔ PositiveValue Q p y ∧ y ∈ repeatField p := by
  refine and_congr_right fun h => ?_
  obtain ⟨P,rfl,_⟩ := h
  rw [← diagonal_iff_field i z l]
  exact ⟨fun ⟨_,e,b⟩ => b.congr i z e.symm, fun b => ⟨_,rfl,b⟩⟩

/-- Full retention of the field is exactly the slope part of the
copying test. Endpoints are accounted for separately. -/
theorem repeatField_eq_iff (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) :
    repeatField p = ℚ⟮p⟯ ↔ IsCoprime Q (derivative Q) := by
  have g : derivative (X : ℤ[X]) = Q ^ 0 * 1 := by simp
  constructor
  · intro e
    have h : Diagonal Q p X :=
      (diagonal_iff_field i z l).mpr (by rw [aeval_X,e]; exact mem_adjoin_simple_self _ _)
    obtain ⟨T,U,b⟩ := h.can_raise i z l g
    simp only [Nat.cast_zero,zero_add,map_one,one_mul] at b
    refine ⟨U,T,?_⟩
    rw [mul_comm U,← b,mul_comm T,sub_add_cancel]
  rintro ⟨A,B,h⟩
  apply le_antisymm (repeatField_le p)
  rw [adjoin_simple_le_iff]
  suffices Diagonal Q p X by simpa using (diagonal_iff_field i z l).mp this
  have eq : eval (atBias p X) (over p (B * derivative Q)) = 1 := by
    rw [eval_over,map_mul]
    have a := congrArg (atBias p) h
    rwa [map_add,map_mul,atBias_zero z,mul_zero,zero_add,map_mul,map_one] at a
  obtain ⟨D,e⟩ := dvd_iff_isRoot.mpr (show IsRoot (over p Q) (atBias p X) by
    rw [IsRoot.def,eval_over,atBias_zero z])
  have v : eval (atBias p X) (over p B * D) = 1 := by
    rw [over,Polynomial.map_mul,← derivative_map] at eq
    change eval _ (over p B * derivative (over p Q)) = _ at eq
    rw [e,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at eq
    rwa [eval_mul]
  refine ⟨_,v,over p B,?_⟩
  rw [show over p X = X from Polynomial.map_X _,e]
  ring

end Rati.Condensation.Law.BitPoly
