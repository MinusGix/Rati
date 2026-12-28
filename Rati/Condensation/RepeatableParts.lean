/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.VisibleValues
import Rati.Condensation.InteriorValues

/-!
# Expressing positive values as sums of repeatable probabilities

Once there is a single nonconstant repeatable bit, independently
split by that bit until every piece lies strictly between zero
and one at all the visible embeddings.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set Filter Topology TwoReader.Experiment
variable {E : Type} [Fintype E] {σ : Law E}

def splitValues (σ : Law E) := {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ Recurring σ q}

def realPlace (σ : Law E) : sourceField σ →ₐ[ℚ] ℝ := original _

theorem realPlace_mem (σ : Law E) : realPlace σ ∈ places σ :=
  original_visible σ _

theorem split_iff (x : sourceField σ) :
    x.val ∈ splitValues σ ↔ Mixed σ ∧ x.val ∈ sourceRing σ ∧
      ∀ ι ∈ places σ, ι x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun ⟨p,h⟩ => ?_,fun ⟨m,a,t⟩ => ?_⟩
  · obtain ⟨b,c,_,v⟩ := (recurring_places_iff p).mp h
    exact ⟨b,c,v⟩
  have p : x.val ∈ Ioo (0 : ℝ) 1 := t _ (realPlace_mem σ)
  exact ⟨p,(recurring_places_iff p).mpr ⟨m,a,x.property,t⟩⟩

theorem split_data (a : (splitValues σ).Nonempty) :
    Mixed σ ∧ ∃ q : sourceField σ, q.val ∈ sourceRing σ ∧
      ∀ ι ∈ places σ, ι q ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨y,v⟩ := a
  obtain ⟨h,m,t⟩ := (split_iff ⟨y,v.2.field⟩).mp v
  exact ⟨h,_,m,t⟩

theorem split_interior (m : Mixed σ) :
    splitValues σ = interiorValues (sourceRing σ) (sourceField σ) (places σ) := by
  ext x
  constructor
  · intro h
    have f := h.2.field
    have a := (split_iff ⟨x,f⟩).mp h
    exact ⟨a.2.1,f,a.2.2⟩
  rintro ⟨b,f,t⟩
  exact (split_iff ⟨x,f⟩).mpr ⟨m,b,t⟩

/-- Every strictly positive element in the intersection is a finite
sum of repeatable probabilities, with no real coefficients. -/
theorem sum_of_positive (a : (splitValues σ).Nonempty) (x : sourceField σ)
    (b : Positive σ x.val) : x.val ∈ AddSubmonoid.closure (splitValues σ) := by
  have s := split_interior (split_data a).1
  rw [s] at a ⊢
  obtain ⟨i,p⟩ := (positive_iff_places x.property).mp b
  exact sum_of_visible (places_finite σ) a x i p

end Rati.Condensation.Law.Marginal.Arithmetic
