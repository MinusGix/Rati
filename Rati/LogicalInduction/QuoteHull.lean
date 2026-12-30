/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteDistance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# A fixed finite bank of exact quote tests

For a fixed table of listed worlds, choose the tests once, before
observing any quotes. At every quote vector the largest positive
violation is exactly the uniform distance from the rational hull.

The underlying inequalities describe a nonnegative mixture. Two signed
cash constraints force total mass one. The signed claim constraints
allow the same error in both directions. Eliminating the mixture weights
leaves a finite bank independent of the quote vector and error budget.
-/

public section

namespace Rati.LogicalInduction.QuoteHull

open Finset QuoteDistance

/-- A signed portfolio with its proposed upper bound. -/
structure Face (Φ : Type) [Fintype Φ] where
  h : Φ → ℚ
  upper : ℚ
  norm : ∑ φ, |h φ| ≤ 1

variable {I Φ : Type} [Fintype I] [Fintype Φ]

@[expose] def Face.excess (f : Face Φ) (v : Φ → ℚ) :=
  max 0 ((∑ φ, f.h φ * v φ) - f.upper)

section Bank

variable [Nonempty I] [Nonempty Φ]

/-- The same list works for all quotes and all nonnegative tolerances. -/
structure Bank (pay : I → Φ → ℚ) where
  faces : List (Face Φ)
  valid : ∀ f ∈ faces, ∀ i, ∑ φ, f.h φ * pay i φ ≤ f.upper
  complete : ∀ v ε, 0 ≤ ε → (∀ f ∈ faces, f.excess v ≤ ε) → (optimal pay v).δ ≤ ε

variable {pay : I → Φ → ℚ} (b : Bank pay)

theorem Bank.excess_le {f : Face Φ} (hf : f ∈ b.faces) (v : Φ → ℚ) :
    f.excess v ≤ (optimal pay v).δ := by
  refine max_le (optimal pay v).nonneg (((optimal pay v).guarantees_iff _).mpr
    ⟨f.h, f.norm, fun i => ?_⟩)
  simp only [mul_sub, sum_sub_distrib]
  exact sub_le_sub_left (b.valid f hf i) _

theorem Bank.exact_iff (v : Φ → ℚ) (ε : ℚ) :
    (optimal pay v).δ ≤ ε ↔ 0 ≤ ε ∧ ∀ f ∈ b.faces, f.excess v ≤ ε :=
  ⟨fun h => ⟨(optimal pay v).nonneg.trans h, fun _ hf => (b.excess_le hf v).trans h⟩,
    fun h => b.complete v ε h.1 h.2⟩

/-- Maximum positive violation, starting at zero. -/
@[expose] def Bank.maximum (v : Φ → ℚ) :=
  (b.faces.map (fun f => f.excess v)).foldr max 0

theorem Bank.maximum_eq (v : Φ → ℚ) : b.maximum v = (optimal pay v).δ := by
  have fold (l : List (Face Φ)) (ε : ℚ) :
      (l.map (fun f => f.excess v)).foldr max 0 ≤ ε ↔
        0 ≤ ε ∧ ∀ f ∈ l, f.excess v ≤ ε := by
    induction l with
    | nil => simp
    | cons f l ih =>
      simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have iff (ε) : b.maximum v ≤ ε ↔ (optimal pay v).δ ≤ ε :=
    (fold b.faces ε).trans (b.exact_iff v ε).symm
  exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

end Bank

/-! ## Elimination in signed coordinates -/

private abbrev Coord (Φ : Type) := (Φ × Bool) ⊕ Bool

private def row (v : Φ → ℚ) (ε : ℚ) : Coord Φ → ℚ
  | .inl (φ, true) => v φ - ε
  | .inl (φ, false) => -v φ - ε
  | .inr true => 1
  | .inr false => -1

private def coeff (y : Coord Φ → ℚ) (φ : Φ) := y (.inl (φ, true)) - y (.inl (φ, false))

private def cash (y : Coord Φ → ℚ) := y (.inr false) - y (.inr true)

private def mass (y : Coord Φ → ℚ) :=
  ∑ φ, (y (.inl (φ, true)) + y (.inl (φ, false)))

private theorem decompose (y : Coord Φ → ℚ) (v : Φ → ℚ) (ε : ℚ) :
    ∑ k, y k * row v ε k = (∑ φ, coeff y φ * v φ) - cash y - mass y * ε := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, row,
    coeff, mass, cash, sub_mul, add_mul, mul_sub, mul_neg, mul_one, sum_mul,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  linarith

omit [Fintype I] in
/-- Normalize by total noncash weight, which is exactly the coefficient
of the error budget. A pure cash row is harmless, since it is already
valid at any one listed world. In this case division by zero produces
the trivial inequality. -/
private theorem normalize [Nonempty I] (pay : I → Φ → ℚ)
    (y : Coord Φ → ℚ) (hy : ∀ k, 0 ≤ y k)
    (col : ∀ i, ∑ k, y k * row (pay i) 0 k ≤ 0) :
    ∃ f : Face Φ, (∀ i, ∑ φ, f.h φ * pay i φ ≤ f.upper) ∧
      ∀ v ε, f.excess v ≤ ε → ∑ k, y k * row v ε k ≤ 0 := by
  have raw (i) : ∑ φ, coeff y φ * pay i φ ≤ cash y := by
    simpa only [decompose, mul_zero, sub_zero, sub_nonpos] using col i
  have total : ∑ φ, |coeff y φ| ≤ mass y := by
    refine sum_le_sum fun φ _ => ?_
    unfold coeff
    rw [abs_le]
    constructor <;> linarith only [hy (.inl (φ, true)), hy (.inl (φ, false))]
  have nn : 0 ≤ mass y := (sum_nonneg fun _ _ => abs_nonneg _).trans total
  have norm : ∑ φ, |coeff y φ / mass y| ≤ 1 := by
    simp only [abs_div, abs_of_nonneg nn, ← sum_div]
    rcases nn.eq_or_lt with z | pos
    · simp [← z]
    · exact (div_le_one pos).mpr total
  let f : Face Φ := ⟨fun φ => coeff y φ / mass y, cash y / mass y, norm⟩
  refine ⟨f, fun i => ?_, fun v ε h => ?_⟩
  · simp only [f, div_mul_eq_mul_div, ← sum_div]
    exact div_le_div_of_nonneg_right (raw i) nn
  rw [decompose, sub_nonpos]
  rcases nn.eq_or_lt with z | pos
  · have vanish (φ : Φ) : coeff y φ = 0 := by
      apply abs_nonpos_iff.mp
      exact (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ φ)).trans (total.trans_eq z.symm)
    simpa [vanish, ← z] using raw (Classical.arbitrary I)
  · have le : (∑ φ, f.h φ * v φ) - f.upper ≤ ε := (le_max_right _ _).trans h
    simp only [f, div_mul_eq_mul_div, ← sum_div, ← sub_div] at le
    rw [mul_comm (mass y)]
    exact (div_le_iff₀ pos).mp le

private theorem fit [Nonempty I] [Nonempty Φ] (pay : I → Φ → ℚ) (v : Φ → ℚ)
    (ε : ℚ) (x : I → ℚ) (hx : ∀ i, 0 ≤ x i)
    (ok : ∀ k, row v ε k ≤ ∑ i, x i * row (pay i) 0 k) :
    (optimal pay v).δ ≤ ε := by
  refine ((optimal pay v).fits_iff _).mpr ⟨x, hx, ?_, fun φ => ?_⟩
  · have plus := ok (.inr true)
    have minus := ok (.inr false)
    simp only [row, mul_one, mul_neg, sum_neg_distrib] at plus minus
    exact le_antisymm (neg_le_neg_iff.mp minus) plus
  · have plus := ok (.inl (φ, true))
    have minus := ok (.inl (φ, false))
    simp only [row, sub_zero, mul_neg, sum_neg_distrib] at plus minus
    rw [abs_le]
    constructor <;> linarith only [plus, minus]

/-- A uniform upper bound depending only on the numbers of claims and
worlds. Elimination need not give an economical list. -/
@[expose] def bound (I Φ : Type) [Fintype I] [Fintype Φ] : ℕ :=
  Rati.Math.farkasBound (Fintype.card I) (Fintype.card ((Φ × Bool) ⊕ Bool))

variable [Nonempty I] [Nonempty Φ] (pay : I → Φ → ℚ)

/-- Choose all tests before observing any quote. -/
theorem exists_bank : ∃ b : Bank pay, b.faces.length ≤ bound I Φ := by
  obtain ⟨y, hy, col, cert⟩ := Rati.Math.rational_farkas_bank (fun i => row (pay i) 0)
  choose f hf using fun j => normalize pay (y j) (hy j) (col j)
  refine ⟨⟨List.ofFn f, ?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
    exact (hf j).1
  · intro v ε _ ok
    obtain ⟨x, hx, constraints⟩ := cert (row v ε) (fun j =>
      (hf j).2 v ε (ok (f j) (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    exact fit pay v ε x hx constraints
  · exact (List.length_ofFn (f := f)).le

noncomputable def bank : Bank pay := Classical.choose (exists_bank pay)

theorem bank_length : (bank pay).faces.length ≤ bound I Φ :=
  Classical.choose_spec (exists_bank pay)

end Rati.LogicalInduction.QuoteHull
