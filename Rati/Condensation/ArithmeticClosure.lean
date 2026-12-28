/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Filtration

/-!
# One integral multiplier for infinitely many orders

In a Noetherian ring, membership in every power of an ideal
gives a single annihilator congruent to one modulo the ideal.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function

variable {R : Type} [CommRing R]

theorem annihilator [IsNoetherianRing R] {I : Ideal R} {x : R}
    (h : ∀ k : ℕ, x ∈ I ^ k) : ∃ w : R, 1 - w ∈ I ∧ w * x = 0 := by
  have t : x ∈ (⨅ k : ℕ, I ^ k • ⊤ : Submodule R R) := by
    rw [Submodule.mem_iInf]
    intro k
    simpa using h k
  obtain ⟨⟨a,c⟩,v⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp t
  exact ⟨1-a,by simpa using c,by rw [sub_mul,one_mul,sub_eq_zero]; exact v.symm⟩

theorem product_power {I : Ideal R} {V : Type} {s : Finset V} {f : V → R}
    (h : ∀ i ∈ s, f i ∈ I) : ∏ i ∈ s, f i ∈ I ^ s.card := by
  simpa only [prod_const] using (Ideal.prod_mem_prod (I := fun _ => I) h)

end Rati.Condensation.Law.Marginal.Arithmetic
