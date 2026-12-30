/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalVariation
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A gap for independent claims on finite supports

Fix finitely many claims, with one distinguished. Either a portfolio
containing exactly one share of the distinguished claim has constant
payoff, or the payoff spread of every such portfolio is bounded away
from zero. The payoff set need not be finite, closed or bounded. The proof
uses linear algebra over the quote field, with no passage to its completion.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

section Linear
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem value_congr {p p' : Φ → R} {q : Portfolio Φ R}
    (agree : ∀ i ∈ q.support, p i = p' i) : value p q = value p' q :=
  Finset.sum_congr rfl fun i hi => congrArg (q i * ·) (agree i hi)

theorem value_add_left (p p' : Φ → R) (q : Portfolio Φ R) :
    value (p+p') q = value p q + value p' q := by
  simp only [value, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem value_sub_left (p p' : Φ → R) (q : Portfolio Φ R) :
    value (p-p') q = value p q - value p' q := by
  simp only [value, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem value_smul_left (c : R) (p : Φ → R) (q : Portfolio Φ R) :
    value (c • p) q = c * value p q := by
  simp only [value, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

@[simp] theorem value_single_left [DecidableEq Φ] (i : Φ) (c : R) (q : Portfolio Φ R) :
    value (Pi.single i c) q = q i * c := by
  unfold value Finsupp.sum
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    simp [Finsupp.notMem_support_iff.mp hi]

theorem value_finset_sum {ι : Type*} (p : Φ → R) (t : Finset ι)
    (q : ι → Portfolio Φ R) : value p (∑ i ∈ t, q i) = ∑ i ∈ t, value p (q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [Finset.sum_insert hi, value_add, ih, Finset.sum_insert hi]

variable [DecidableEq Φ]

private def project (t : Finset Φ) (p : Φ → R) : Φ → R :=
  ∑ i ∈ t, p i • Pi.single i (1 : R)

private theorem value_project {q : Portfolio Φ R} {t : Finset Φ}
    (small : q.support ⊆ t) (p : Φ → R) :
    value (project t p) q = value p q := by
  apply value_congr
  intro i hi
  have hit := small hi
  unfold project
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hit]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]

private noncomputable def dualShares (t : Finset Φ) (f : (Φ → R) →ₗ[R] R) :
    Portfolio Φ R := ∑ i ∈ t, Finsupp.single i (f (Pi.single i 1))

private theorem value_dualShares (t : Finset Φ) (f : (Φ → R) →ₗ[R] R) (p : Φ → R) :
    value p (dualShares t f) = f (project t p) := by
  simp only [dualShares, value_finset_sum, value_single, project, map_sum,
    map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private theorem dualShares_apply (t : Finset Φ) (f : (Φ → R) →ₗ[R] R) (x : Φ) :
    dualShares t f x = if x ∈ t then f (Pi.single x 1) else 0 := by
  simp [dualShares, Finsupp.finsetSum_apply, Finsupp.single_apply]

end Linear

/-- A finite list of differences suffices to control every direction in
their span, with one uniform constant for all portfolios. -/
private theorem span_bound {s : Set World} {t : Finset Φ} [DecidableEq Φ] {p : Φ → R}
    (mem : p ∈ Submodule.span R
      (Set.range fun z : s × s => project t (eval z.1 - eval z.2))) :
    ∃ A : R, 0 ≤ A ∧ ∀ (q : Portfolio Φ R), q.support ⊆ t →
      ∀ d ≥ 0, Spread s eval q d → |value p q| ≤ A * d := by
  induction mem using Submodule.span_induction with
  | mem f h =>
    obtain ⟨⟨w, v⟩, rfl⟩ := h
    refine ⟨1, zero_le_one, fun q hq d _ width => ?_⟩
    rw [value_project hq, value_sub_left, one_mul]
    exact abs_sub_le_iff.mpr ⟨width _ w.2 _ v.2, width _ v.2 _ w.2⟩
  | zero => exact ⟨0, le_rfl, by simp [value]⟩
  | add f g _ _ hf hg =>
    obtain ⟨A, ha, h⟩ := hf
    obtain ⟨B, hb, k⟩ := hg
    refine ⟨A+B, add_nonneg ha hb, fun q hq d hd width => ?_⟩
    rw [value_add_left, add_mul]
    exact (abs_add_le ..).trans (add_le_add (h q hq d hd width) (k q hq d hd width))
  | smul c f _ hf =>
    obtain ⟨A, ha, h⟩ := hf
    refine ⟨|c| * A, mul_nonneg (abs_nonneg _) ha, fun q hq d hd width => ?_⟩
    rw [value_smul_left, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h q hq d hd width) (abs_nonneg _)

/-- A unit position in `x` can be hedged exactly with the other claims of
`t` or else every such hedge leaves a uniform positive spread. -/
theorem hedge_or_gap (s : Set World) (eval : World → Φ → R) {t : Finset Φ} {x : Φ}
    (hx : x ∈ t) :
    (∃ q : Portfolio Φ R, q.support ⊆ t ∧ q x = 1 ∧ Spread s eval q 0) ∨
    ∃ δ : R, 0 < δ ∧ ∀ q : Portfolio Φ R, q.support ⊆ t → q x = 1 →
      ∀ d ≥ 0, Spread s eval q d → δ ≤ d := by
  classical
  let rows := Set.range fun z : s × s => project t (eval z.1 - eval z.2)
  by_cases h : Pi.single x (1 : R) ∈ Submodule.span R rows
  · right
    obtain ⟨A, ha, lim⟩ := span_bound (s := s) (eval := eval) (t := t) h
    refine ⟨1 / (A+1), by positivity, fun q small hit d hd width => ?_⟩
    have l := lim q small d hd width
    rw [value_single_left, hit, one_mul, abs_one] at l
    rw [div_le_iff₀ (by positivity : 0 < A+1)]
    linarith
  left
  obtain ⟨f, nonzero, vanishes⟩ := Submodule.exists_le_ker_of_notMem h
  let a := f (Pi.single x 1)
  let r := dualShares t f
  refine ⟨a⁻¹ • r, Finsupp.support_smul.trans ?_, ?_, ?_⟩
  · intro i hi
    by_contra out
    exact Finsupp.mem_support_iff.mp hi (by simp [r, dualShares_apply, out])
  · rw [Finsupp.smul_apply, smul_eq_mul, dualShares_apply, ite_eq_left hx]
    exact inv_mul_cancel₀ nonzero
  · intro w hw v hv
    have z : f (project t (eval w - eval v)) = 0 :=
      LinearMap.mem_ker.mp (vanishes (Submodule.subset_span ⟨(⟨w, hw⟩, ⟨v, hv⟩), rfl⟩))
    rw [value_smul, value_smul, ← mul_sub, ← value_sub_left, value_dualShares, z, mul_zero]

end Rati.LogicalInduction.Universal
