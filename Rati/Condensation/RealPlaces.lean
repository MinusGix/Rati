/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.VisibleFields

/-!
# Finitely many real sign tests for each source

On the common subring of the weights and the source field,
every nonnegative specialization of the weights agrees with
a real embedding of that field. There may be infinitely many
different specializations on the weights themselves.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E : Type} [Fintype E] {σ : Law E}

theorem source_generates (σ : Law E) : Generates (sourceRing σ) (sourceField σ) := by
  apply Subfield.closure_le.mpr
  intro x h
  exact Subfield.subset_closure ⟨h.1,Subfield.subset_closure h⟩

/-- Restrict any real image to the algebraic intersection. It
extends to the entire source field because that intersection
already generates the field. -/
theorem extend_image (φ : sourceRing σ →+* ℝ) :
    ∃ ι : sourceField σ →ₐ[ℚ] ℝ, ∀ (x : sourceField σ) (a : x.val ∈ sourceRing σ),
      ι x = φ ⟨x.val,a⟩ :=
  extend_weight_image (source_generates σ) φ

/-- The real embeddings compatible with a nonnegative law on
the original alphabet. This set depends only on the source. -/
def places (σ : Law E) : Set (sourceField σ →ₐ[ℚ] ℝ) :=
  visibleEmbeddings σ (sourceField σ)

theorem places_finite (σ : Law E) : (places σ).Finite :=
  visible_finite σ _

theorem places_nonempty (σ : Law E) : (places σ).Nonempty :=
  ⟨_,original_visible σ _⟩

theorem places_bound (σ : Law E) :
    (places σ).ncard ≤ Module.finrank ℚ (sourceField σ) :=
  visible_bound σ _

theorem positive_iff_places {x : ℝ} (h : x ∈ sourceField σ) :
    Positive σ x ↔ x ∈ sourceRing σ ∧ ∀ ι ∈ places σ, 0 < ι ⟨x,h⟩ :=
  positive_iff_visible (source_generates σ) h

end Rati.Condensation.Law.Marginal.Arithmetic
