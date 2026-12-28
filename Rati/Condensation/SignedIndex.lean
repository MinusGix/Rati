/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteResidues
import Rati.Condensation.SignedConductor

/-!
# Only finitely many additive classes at each finite stage

The algebraic part of the weight ring need not be finitely
generated as an additive group. The size bound comes from its
rational dimension and the uniform multiplier.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ}

/-- Additive classes of algebraic weight expressions modulo the
signed means. At positive orders the latter are all algebraic. -/
def signedClasses (σ : Law E) (r : ℕ) :=
  (QuotientAddGroup.mk' (signedRing σ r).toAddSubgroup) ''
    {x : ℝ | x ∈ sourceRing σ ∧ IsAlgebraic ℚ x}

theorem signed_index_bound {M : ℤ} (l : 0 < M)
    (t : ∀ x ∈ sourceRing σ, IsAlgebraic ℚ x → Signed σ r (M * x)) :
    (signedClasses σ r).Finite ∧
    (signedClasses σ r).ncard ≤ M.toNat ^ Module.finrank ℚ (algebraicField σ) := by
  let K := algebraicField σ
  let D := (sourceRing σ).toAddSubgroup.comap K.subtype.toAddMonoidHom
  let f := (QuotientAddGroup.mk' (signedRing σ r).toAddSubgroup) ∘ K.subtype
  have a : signedClasses σ r = f '' (D : Set K) := by
    ext z
    constructor
    · rintro ⟨x,⟨m,b⟩,rfl⟩
      exact ⟨⟨x,algebraicField_mem m b⟩,m,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨x.val,⟨m,(algebraicField_spec x.property).2⟩,rfl⟩
  rw [a]
  apply Jet.finite_residues (by omega)
  intro x y z h w
  apply QuotientAddGroup.eq.mpr
  have g := congrArg K.subtype w
  rw [map_sub,map_zsmul,Int.toNat_of_nonneg l.le,zsmul_eq_mul,sub_eq_neg_add] at g
  rw [g]
  exact t _ h (algebraicField_spec z.property).2

theorem signed_classes_finite (σ : Law E) (r : ℕ) : (signedClasses σ r).Finite := by
  obtain ⟨_,l,t⟩ := signed_conductor σ r
  exact (signed_index_bound l t).1

theorem signed_classes_eq (σ : Law E) (r : ℕ) (x y : ℝ) :
    QuotientAddGroup.mk' (signedRing σ r).toAddSubgroup x =
      QuotientAddGroup.mk' (signedRing σ r).toAddSubgroup y ↔ Signed σ r (x-y) := by
  rw [eq_comm,QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq,
    ← sub_eq_neg_add]
  rfl

end Rati.Condensation.Law.Marginal.Arithmetic
