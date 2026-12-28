/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RepeatableParts

/-!
# Recover the ring and field from the repeatable probabilities

The nonconstant events determine the additive positive cone,
the intersection with the source ring and its full fraction field.
The only exception is when there are no such events.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set TwoReader.Experiment
variable {E : Type} [Fintype E] {σ : Law E} {x : ℝ}

theorem split_sums_iff (a : (splitValues σ).Nonempty) :
    x ∈ AddSubmonoid.closure (splitValues σ) ↔
      x = 0 ∨ x ∈ sourceField σ ∧ Positive σ x := by
  constructor
  · intro u
    induction u using AddSubmonoid.closure_induction with
    | mem x h =>
      exact .inr ⟨h.2.field,((recurring_iff h.1).mp h.2).2.2.1⟩
    | zero => exact .inl rfl
    | add x y _ _ h k =>
      rcases h with rfl|⟨p,q⟩
      · simpa only [zero_add] using k
      rcases k with rfl|⟨i,j⟩
      · exact .inr (by simpa using And.intro p q)
      exact .inr ⟨add_mem p i,q.add j⟩
  rintro (rfl|⟨p,q⟩)
  · exact zero_mem _
  exact sum_of_positive a ⟨x,p⟩ q

theorem split_ring (a : (splitValues σ).Nonempty) :
    Subring.closure (splitValues σ) = sourceRing σ ⊓ (sourceField σ).toSubring := by
  have s := split_interior (split_data a).1
  rw [s] at a ⊢
  exact interior_ring (places_finite σ) a

theorem split_field (a : (splitValues σ).Nonempty) :
    Subfield.closure (splitValues σ) = sourceField σ := by
  have s := split_interior (split_data a).1
  rw [s] at a ⊢
  exact interior_field (source_generates σ) (places_finite σ) a

end Rati.Condensation.Law.Marginal.Arithmetic
