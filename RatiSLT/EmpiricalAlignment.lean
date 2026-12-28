/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeAlignment
import Rati.Learning.NestedFrequency

/-! # Estimating directed disagreement from observed deployment shares

The comparison is simultaneous over both prices. It uses the two
marginal frequencies at the current horizon, even when these have
no limiting values.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open NormalBand

theorem nested_prices (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (x y : ℝ) :
    ∃ c, Nested (H.directLevel X ω) (H.latentLevel X ω) x y (H.misaligned X ω c) ∨
      Nested (H.latentLevel X ω) (H.directLevel X ω) y x (H.misaligned X ω c) := by
  have he (c : ℝ) (hc : 0 ≤ c) (i : ℕ) (hi : ¬ H.misaligned X ω c i) :
      Aligned |H.standardized X i ω| (H.directLevel X ω i) (H.latentLevel X ω i) c := by
    unfold misaligned at hi
    rwa [abs_of_nonneg hc, not_not] at hi
  have h₀ (i : ℕ) (hi : ¬ H.misaligned X ω 0 i) :
      1 < H.directLevel X ω i ∧ logShift 0 < H.latentLevel X ω i := by
    have hh := ((he 0 le_rfl i hi).resolve_left (fun h => (abs_nonneg _).not_gt h.1)).2
    simpa using hh
  rcases le_total x 1 with hx | hx
  · exact ⟨0, Or.inl fun i hi => Or.inl (hx.trans_lt (h₀ i hi).1)⟩
  rcases le_total y (logShift 0) with hy | hy
  · exact ⟨0, Or.inr fun i hi => Or.inl (hy.trans_lt (h₀ i hi).2)⟩
  obtain ⟨a, ha, rfl⟩ := direct_report.preimage (x := x) (by simpa using hx)
  obtain ⟨b, hb, rfl⟩ := logShift_report.preimage hy
  rcases le_total a b with h | h
  · refine ⟨a, Or.inl fun i hi => ?_⟩
    rcases he a ha i hi with hh | hh
    · exact Or.inr ⟨hh.2.1, hh.2.2.trans_le (logShift_report.mono ha hb h)⟩
    exact Or.inl hh.2.1
  refine ⟨b, Or.inr fun i hi => ?_⟩
  rcases he b hb i hi with hh | hh
  · exact Or.inr ⟨hh.2.2, hh.2.1.trans_le (direct_report.mono hb ha h)⟩
  exact Or.inl hh.2.2

theorem empirical_alignment (hw : Weights w) (he : UniformRare w (H.misaligned X ω)) :
    EmpiricalComparison w (H.directLevel X ω) (H.latentLevel X ω) ∧
    EmpiricalComparison w (H.latentLevel X ω) (H.directLevel X ω) :=
  empirical_of_nested hw he (H.nested_prices X ω)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_empirical (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      EmpiricalComparison (H.infoStep X ω) (H.directLevel X ω) (H.latentLevel X ω) ∧
      EmpiricalComparison (H.infoStep X ω) (H.latentLevel X ω) (H.directLevel X ω) := by
  filter_upwards [hx.ae_supported hb, hx.ae_aligned hb] with ω hh he ht
  exact empirical_alignment (hh ht).info_weights.toWeights (he ht)

end Rati.SLT.DiscountProbe.ProbePlan
