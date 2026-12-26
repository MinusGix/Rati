/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.CommonPart
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod

/-! # Shared scalar records as zero-energy modes of a weighted graph -/

@[expose] public section

namespace Rati.Condensation

variable {I E : Type} [Fintype E] {X : I → Type} (obs : (i : I) → E → X i) (A : Finset I)

/-- Unnormalized Dirichlet energy over ordered pairs. For symmetric conductances
each undirected edge contributes twice. -/
noncomputable def energy (w : E → E → ℝ) (f : E → ℝ) : ℝ :=
  ∑ p : E × E, w p.1 p.2 * (f p.1 - f p.2) ^ 2

theorem edge_le_energy {w : E → E → ℝ} (nonneg : ∀ x y, 0 ≤ w x y) (f : E → ℝ)
    (x y : E) : w x y * (f x - f y) ^ 2 ≤ energy w f :=
  Finset.single_le_sum (f := fun p : E × E => w p.1 p.2 * (f p.1 - f p.2) ^ 2)
    (fun _ _ => mul_nonneg (nonneg _ _) (sq_nonneg _)) (Finset.mem_univ (x, y))

/-- Any strictly positive conductances on exactly the confusable pairs
give the same zero modes. No lower bound on their size is needed. -/
theorem energy_zero_iff {w : E → E → ℝ} (nonneg : ∀ x y, 0 ≤ w x y)
    (support : ∀ x y, 0 < w x y ↔ Edge obs A x y) (f : E → ℝ) :
    energy w f = 0 ↔ Function.FactorsThrough f (part obs A) := by
  rw [universal]
  constructor
  · intro he i hi x y hxy
    have h := edge_le_energy nonneg f x y
    rw [he] at h
    by_contra hne
    exact (mul_pos ((support x y).mpr ⟨i, hi, hxy⟩)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).not_ge h
  · intro hf
    apply Finset.sum_eq_zero
    rintro ⟨x, y⟩ _
    change w x y * (f x - f y) ^ 2 = 0
    rcases (nonneg x y).eq_or_lt with he | hp
    · rw [← he, zero_mul]
    · obtain ⟨i, hi, hxy⟩ := (support x y).mp hp
      rw [hf i hi hxy, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]

end Rati.Condensation
