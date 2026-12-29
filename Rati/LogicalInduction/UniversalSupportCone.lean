/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Positive sums on independent subfamilies

A positive linear combination of finitely many vectors can be rewritten
on an independent subset with strictly positive coefficients. At each
step subtract a multiple of a dependence until one coefficient vanishes.
All operations take place in the original ordered field.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Support

open Finset

variable {R V I : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]

private theorem relation (v : I → V) (s : Finset I)
    (dep : ¬ LinearIndependent R (fun i : s => v i)) :
    ∃ c : I → R, (∑ i ∈ s, c i • v i) = 0 ∧ ∃ j ∈ s, 0 < c j := by
  classical
  obtain ⟨f, eq, j, ne⟩ := Fintype.not_linearIndependent_iff.mp dep
  let u := fun i => if h : i ∈ s then f ⟨i, h⟩ else 0
  have zero : (∑ i ∈ s, u i • v i) = 0 := by
    rw [sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (fun _ => Iff.rfl)]
    simpa only [u, dite_eq_left (Subtype.property _), Subtype.coe_eta] using eq
  have nonzero : u j ≠ 0 := by simpa [u] using ne
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · refine ⟨fun i => -u i, ?_, j, j.property, neg_pos.mpr neg⟩
    simp only [neg_smul, sum_neg_distrib, zero, neg_zero]
  exact ⟨u, zero, j, j.property, pos⟩

/-- Conic support reduction. Repeated vectors are allowed, and neither
the index set nor the ambient vector space needs finite dimension. -/
theorem independent (v : I → V) (s : Finset I) (a : I → R) (pos : ∀ i ∈ s, 0 < a i) :
    ∃ t ⊆ s, LinearIndependent R (fun i : t => v i) ∧
      ∃ b : I → R, (∀ i ∈ t, 0 < b i) ∧
        (∑ i ∈ t, b i • v i) = ∑ i ∈ s, a i • v i := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases free : LinearIndependent R (fun i : s => v i)
    · exact ⟨s, Subset.rfl, free, a, pos, rfl⟩
    obtain ⟨c, zero, j, hj, positive⟩ := relation v s free
    let r := fun i => c i / a i
    obtain ⟨m, hm, top⟩ := s.exists_max_image r ⟨j, hj⟩
    have hp : 0 < r m := (div_pos positive (pos j hj)).trans_le (top j hj)
    let w := fun i => a i - c i / r m
    have nn (i) (hi : i ∈ s) : 0 ≤ w i := by
      unfold w
      rw [sub_nonneg, div_le_iff₀ hp, mul_comm]
      exact (div_le_iff₀ (pos i hi)).mp (top i hi)
    have drop : w m = 0 := by
      unfold w
      rw [sub_eq_zero, eq_div_iff hp.ne', mul_comm]
      exact div_mul_cancel₀ _ (pos m hm).ne'
    let u := s.filter fun i => 0 < w i
    have less : u ⊂ s :=
      (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨m, hm, by simp [drop]⟩
    obtain ⟨t, sub, lin, b, good, sum⟩ := ih u less w (fun _ h => (mem_filter.mp h).2)
    refine ⟨t, sub.trans (filter_subset _ _), lin, b, good, sum.trans ?_⟩
    calc
      _ = ∑ i ∈ s, w i • v i := by
        refine sum_subset (filter_subset _ _) (fun i hi gone => ?_)
        have h := le_of_not_gt fun p => gone (mem_filter.mpr ⟨hi, p⟩)
        rw [le_antisymm h (nn i hi), zero_smul]
      _ = _ := by
        simp only [w, sub_smul, div_eq_inv_mul, mul_smul, sum_sub_distrib, ← smul_sum, zero,
          smul_zero, sub_zero]

/-- The dimension bound is for the space of the vectors being summed. -/
theorem compress (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]
    (v : I → V) (s : Finset I) :
    ∃ t ⊆ s, t.card ≤ Module.finrank R V ∧ ∃ b : I → R, (∀ i ∈ t, 0 < b i) ∧
      (∑ i ∈ t, b i • v i) = ∑ i ∈ s, v i := by
  obtain ⟨t, sub, lin, b, pos, eq⟩ := independent v s (fun _ => (1 : R)) (fun _ _ => zero_lt_one)
  refine ⟨t, sub, ?_, b, pos, by simpa using eq⟩
  simpa only [Fintype.card_coe] using lin.fintype_card_le_finrank

end Rati.LogicalInduction.Universal.Support
