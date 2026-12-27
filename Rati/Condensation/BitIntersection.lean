/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitHigher
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.GeomSum

/-!
# From all powers to one polynomial identity
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {A : Type} [CommRing A]

/-- Divisibility by all powers of T modulo Q is witnessed by a single
annihilator congruent to 1 modulo T. This is Krull intersection in
the cyclic module A/(Q). -/
theorem all_powers [IsNoetherianRing A] {Q T H : A} :
    (∀ k : ℕ, ∃ F, T ^ k ∣ F ∧ Q ∣ H - F) ↔
      ∃ W, T ∣ W - 1 ∧ Q ∣ W * H := by
  let I := Ideal.span {Q}
  let J := Ideal.span {T}
  let f := Ideal.Quotient.mk I
  constructor
  · intro h
    have a : f H ∈ (⨅ k : ℕ, J ^ k • ⊤ : Submodule A (A ⧸ I)) := by
      rw [Submodule.mem_iInf]
      intro k
      obtain ⟨F,⟨G,rfl⟩,b⟩ := h k
      have e := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mpr
        (Ideal.mem_span_singleton.mpr b)
      rw [e]
      change Submodule.Quotient.mk (T ^ k • G) ∈ _
      rw [Submodule.Quotient.mk_smul I]
      apply Submodule.smul_mem_smul _ (Submodule.mem_top)
      rw [show J ^ k = _ from Ideal.span_singleton_pow T k]
      exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨⟨B,c⟩,b⟩ := (J.mem_iInf_smul_pow_eq_bot_iff (f H)).mp a
    refine ⟨1 - B,by simpa using (Ideal.mem_span_singleton.mp c),?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_dvd,sub_mul,one_mul,map_sub, sub_eq_zero]
    exact b.symm
  rintro ⟨W,u,v⟩ k
  refine ⟨(1 - W)^k * H, dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by
    simpa using dvd_neg.mpr u) k) _, ?_⟩
  have e : W ∣ 1 - (1 - W)^k := by
    simpa using dvd_neg.mpr (sub_one_dvd_pow_sub_one (1 - W) k)
  rw [← one_sub_mul]
  exact v.trans (mul_dvd_mul e dvd_rfl)

end Rati.Condensation.Law.BitPoly
