/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChannelCutoff

/-!
# A copy test decides the cutoff alternative for algebraic sources

When each letter has algebraic mass and the mixing ideal is the
unit ideal, there is a single operational test. If the source
fails to copy itself on a pair then binary tags already exhibit
unboundedly many dense finite cutoffs.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] [Nontrivial E] {σ : Law E}

theorem eligible_of_letter (i : E) (a : IsAlgebraic ℚ (σ.p i)) :
    σ.p i ∈ eligible σ :=
  eligible_of_event (r := 0) ⟨⟨σ.pos i,letter_lt_one σ i⟩,1,
    row_event (IsolatedDraw.one σ) i⟩ a

theorem copy_fields_iff (m : Mixed σ) (a : ∀ i, IsAlgebraic ℚ (σ.p i)) :
    (∃ n, 0 < n ∧ Supplies σ σ n 2) ↔ sourceField σ = algebraicField σ := by
  rw [← finite_copy_fraction_iff,finite_copy_field_iff,and_iff_right m]
  constructor
  · intro b
    have l : sourceRing σ ≤ (sourceField σ).toSubring := by
      apply Subring.closure_le.mpr
      rintro _ ⟨i,rfl⟩
      exact b i
    exact le_antisymm (sourceField_le σ) (Subfield.closure_le.mpr fun _ h => l h.1)
  intro e i
  rw [e]
  exact algebraicField_mem (weight σ i).property (a i)

theorem fails_copy_iff_high_cutoffs (m : Mixed σ) (a : ∀ i, IsAlgebraic ℚ (σ.p i)) :
    (¬ ∃ n, 0 < n ∧ Supplies σ σ n 2) ↔
      ∀ k : ℕ, ∃ t : ℕ, k < t ∧ (cutoffBits σ t).Nonempty := by
  obtain ⟨i⟩ := σ.nonempty
  have h : (eligible σ).Nonempty := ⟨_,eligible_of_letter i (a i)⟩
  rw [high_cutoffs_iff m,copy_fields_iff m a,and_iff_right h]

theorem fails_copy_dense (m : Mixed σ) (a : ∀ i, IsAlgebraic ℚ (σ.p i))
    (b : ¬ ∃ n, 0 < n ∧ Supplies σ σ n 2) (k : ℕ) :
    ∃ t : ℕ, k < t ∧ ∀ V : Set ℝ, IsOpen V → (V ∩ Ioo (0 : ℝ) 1).Nonempty →
      (V ∩ cutoffBits σ t).Nonempty := by
  obtain ⟨_|r,l,h⟩ := (fails_copy_iff_high_cutoffs m a).mp b 1
  · omega
  exact high_cutoffs_of_one m (by omega) h k

end Rati.Condensation.TwoReader.Experiment
