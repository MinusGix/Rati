/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ReductionModTwo
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A copyable bias with two interior real conjugates
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

/-- The roots satisfy p(1-p)=1/5. -/
def fifth : ℤ[X] := 1 - C 5 * X * (1-X)

theorem fifth_passes : Passes fifth := by
  refine ⟨by simp [fifth],by simp [fifth],
    1 - 20 * X * (1-X),X * (1-X) * derivative fifth,?_⟩
  norm_num [fifth,derivative_mul]
  ring

theorem fifth_irreducible : Irreducible fifth := by
  have h : fifth.map (Int.castRingHom (ZMod 2)) = 1 - X * (1-X) := by
    simp only [fifth,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,
      Polynomial.map_one,Int.coe_castRingHom]
    rw [show ((5 : ℤ) : ZMod 2) = 1 by decide,C_1,one_mul]
  apply irreducible_of_mod_two (by simp [fifth])
  · rw [h]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (1 - X * (1-X) : (ZMod 2)[X]).natDegree = 2 by compute_degree!]
      decide
    simp only [IsRoot.def,eval_sub,eval_one,eval_mul,eval_X]
    decide
  rw [h]
  exact le_trans (show fifth.natDegree ≤ 2 by unfold fifth; compute_degree!)
    (ge_of_eq (by compute_degree!))

end Rati.Condensation.Law.BitPoly
