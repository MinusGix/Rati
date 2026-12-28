/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Uniform clearing of integer multipliers

Inside a finite module over a Noetherian subring, saturation
by all positive integers reduces to one positive integer.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function

variable {B : Type} [CommRing B] {R : Subring B} (D : Subalgebra R B)

private def clears (n : ℤ) : Submodule R D where
  carrier := {x | (n:B) * x.val ∈ R}
  zero_mem' := by simp
  add_mem' := by
    intro x y a b
    change (n:B) * (x.val + y.val) ∈ R
    rw [mul_add]
    exact add_mem a b
  smul_mem' := by
    intro r x a
    change (n:B) * (r.val * x.val) ∈ R
    rw [mul_left_comm]
    exact mul_mem r.property a

private theorem clears_mul (n m : ℤ) : clears D n ≤ clears D (n*m) := by
  intro x a
  change ((n*m:ℤ):B) * x.val ∈ R
  rw [Int.cast_mul,mul_comm (n:B),mul_assoc]
  exact mul_mem (intCast_mem R _) a

theorem uniform_integer [IsNoetherianRing R] [Module.Finite R D] :
    ∃ n : ℤ, 0 < n ∧ ∀ {x : B}, x ∈ D →
      (∃ m : ℤ, 0 < m ∧ (m:B) * x ∈ R) → (n:B) * x ∈ R := by
  let S := {W : Submodule R D | ∃ n : ℤ, 0 < n ∧ W = clears D n}
  have a : S.Nonempty := ⟨_,1,zero_lt_one,rfl⟩
  obtain ⟨_,⟨n,l,rfl⟩,u⟩ := WellFoundedGT.exists_maximal inferInstance S a
  refine ⟨n,l,?_⟩
  rintro x d ⟨m,p,h⟩
  have b : clears D (n*m) ∈ S := ⟨_,mul_pos l p,rfl⟩
  apply (u b (clears_mul D n m) : clears D (n*m) ≤ clears D n) (x := ⟨x,d⟩)
  rw [mul_comm]
  exact clears_mul D m n h

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
