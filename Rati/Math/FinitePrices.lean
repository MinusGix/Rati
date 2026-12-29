/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Math.FiniteSeparation
import Mathlib.Algebra.BigOperators.Field

/-!
# Separating resource overruns from a finite family of tests

The coordinates on the left are costs minus budgets. Those
on the right are test losses minus the proposed guarantee.
One strictly affordable design ensures positive test weight.
-/

public section
namespace Rati.Math
open Set

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]

/-- Strict feasibility permits normalization by the mass of the tests.
The convex set need not be closed or bounded. -/
theorem finite_prices {T : Set (I ⊕ J → ℝ)} (conv : Convex ℝ T)
    (strict : ∃ v ∈ T, ∀ i, v (.inl i) < 0)
    (loss : ∀ v ∈ T, (∀ i, v (.inl i) ≤ 0) → ∃ j, 0 ≤ v (.inr j)) :
    ∃ (c : I → ℝ) (p : J → ℝ), (∀ i, 0 ≤ c i) ∧ (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ v ∈ T, 0 ≤ (∑ i, c i * v (.inl i)) + ∑ j, p j * v (.inr j) := by
  classical
  have good (v) (h : v ∈ T) : ∃ i, 0 ≤ v i := by
    by_cases a : ∀ i, v (.inl i) ≤ 0
    · obtain ⟨j,l⟩ := loss v h a
      exact ⟨.inr j,l⟩
    push Not at a
    obtain ⟨i,l⟩ := a
    exact ⟨.inl i,l.le⟩
  obtain ⟨w,n,s,r⟩ := mixture_of_nonneg conv good
  rw [Fintype.sum_sum_type] at s
  let d := ∑ j, w (.inr j)
  have pos : 0 < d := by
    by_contra! b
    have e : ∀ j, w (.inr j) = 0 :=
      fun j => le_antisymm ((Finset.single_le_sum (f:=fun k => w (.inr k))
        (fun _ _ => n _) (Finset.mem_univ j)).trans b) (n _)
    obtain ⟨v,h,l⟩ := strict
    have a := r v h
    rw [Fintype.sum_sum_type] at a
    simp only [e,zero_mul,Finset.sum_const_zero,add_zero] at a
    have m : ∀ i, w (.inl i) * v (.inl i) ≤ 0 :=
      fun i => mul_nonpos_of_nonneg_of_nonpos (n _) (l i).le
    have k (i) : w (.inl i) = 0 := by
      have b' := (Finset.sum_eq_zero_iff_of_nonpos
        (fun j (_ : j ∈ Finset.univ) => m j)).mp
        ((Finset.sum_nonpos (fun j _ => m j)).antisymm a) i (Finset.mem_univ _)
      exact (mul_eq_zero.mp b').resolve_right (l i).ne
    simp [k,e] at s
  refine ⟨fun i => w (.inl i)/d,fun j => w (.inr j)/d,
    fun i => div_nonneg (n _) pos.le,fun j => div_nonneg (n _) pos.le,?_,?_⟩
  · rw [← Finset.sum_div]
    exact div_self pos.ne'
  intro v h
  have a := r v h
  rw [Fintype.sum_sum_type] at a
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← add_div]
  exact div_nonneg a pos.le

end Rati.Math
