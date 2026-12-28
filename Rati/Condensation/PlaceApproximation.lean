/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RecoverField
import Rati.Condensation.InteriorApproximation

/-!
# Simultaneous approximation at the visible embeddings

A single repeatable nonconstant event suffices. After that, one
may ask for a different open interval of probabilities at every
visible embedding and realize all of them with a single element.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set
variable {E : Type} [Fintype E] {σ : Law E}

theorem separate_places {i j : sourceField σ →ₐ[ℚ] ℝ} (v : i ≠ j) :
    ∃ x : sourceField σ, x.val ∈ sourceRing σ ∧ i x ≠ j x :=
  (source_generates σ).separate v

theorem place_interpolation {q : sourceField σ} (a : q.val ∈ sourceRing σ)
    (T : Set (sourceField σ →ₐ[ℚ] ℝ)) (p : ∀ i ∈ T, i q ∈ Set.Ioo (0 : ℝ) 1)
    (U : T → Set ℝ) (o : ∀ i, IsOpen (U i)) (n : ∀ i, (U i).Nonempty) :
    ∃ x : sourceField σ, x.val ∈ sourceRing σ ∧ ∀ i : T, i.val x ∈ U i :=
  (source_generates σ).interpolate a T p U o n

theorem split_interpolation (a : (splitValues σ).Nonempty)
    (U : places σ → Set ℝ) (o : ∀ i, IsOpen (U i)) (n : ∀ i, (U i).Nonempty)
    (s : ∀ i, U i ⊆ Set.Ioo (0 : ℝ) 1) :
    ∃ x : sourceField σ, x.val ∈ splitValues σ ∧ ∀ i : places σ, i.val x ∈ U i := by
  obtain ⟨h,q,b,t⟩ := split_data a
  obtain ⟨x,m,w⟩ := place_interpolation b _ t U o n
  exact ⟨x,(split_iff x).mpr ⟨h,m,fun i u => s ⟨i,u⟩ (w _)⟩,w⟩

/-- The actual probabilities alone recover every visible real
embedding. A spurious embedding can be made negative. -/
theorem places_iff (a : (splitValues σ).Nonempty) (i : sourceField σ →ₐ[ℚ] ℝ) :
    i ∈ places σ ↔ ∀ x : sourceField σ, x.val ∈ splitValues σ → i x ∈ Ioo (0 : ℝ) 1 := by
  have s := split_interior (split_data a).1
  rw [s] at a ⊢
  exact (source_generates σ).visible_iff a i

end Rati.Condensation.Law.Marginal.Arithmetic
