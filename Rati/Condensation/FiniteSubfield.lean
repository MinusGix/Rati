/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.Basic.Real.Basic

/-!
# A number field inside a finite type rational algebra
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function

theorem finite_subfield {K : Subfield ℝ} {S : Set ℝ} (s : S.Finite)
    (h : ∀ {x : ℝ}, x ∈ K → x ∈ Algebra.adjoin ℚ S) :
    FiniteDimensional ℚ K := by
  let A := Algebra.adjoin ℚ S
  let _ : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite s
  let i : K →+* A := Subring.inclusion (show K.toSubring ≤ A.toSubring from fun _ a => h a)
  let f : K →ₐ[ℚ] A :=
    { i with
      commutes' := fun q => by
        apply Subtype.ext
        exact (map_ratCast K.subtype q).trans (A.val.commutes q).symm }
  exact finite_of_algHom_finiteType_of_isJacobsonRing f

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
