/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.BinaryStream

/-!
# A single changed action under the law of fair streams

If changing each sufficiently late action eventually takes us
outside a measurable event, that event has probability zero.
This gives an atom test for statistics of an infinite record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel
open scoped Topology

def toggle (m : ℕ) (s : Stream) (i : ℕ) : Bool :=
  if i = m then !(s i) else s i

theorem toggle_fair (m : ℕ) : MeasurePreserving (toggle m) (streamLaw 0) (streamLaw 0) := by
  let f (i : ℕ) (b : Bool) := if i = m then !b else b
  have r (i) : MeasurePreserving (f i) (choice 0).toPMF.toMeasure
      (choice 0).toPMF.toMeasure := by
    refine ⟨measurable_of_finite _, ?_⟩
    ext A h
    rw [Measure.map_apply (measurable_of_finite _) h]
    change ((choice 0).toPMF.toMeasure {a | f i a ∈ A}) =
      (choice 0).toPMF.toMeasure {a | a ∈ A}
    rw [ProbDist.measure_chance, ProbDist.measure_chance, choice_zero]
    by_cases e : i = m
    · subst i
      have v : f m = Bool.not := by funext b; simp [f]
      rw [v]
      simp only [ProbDist.chance, ProbDist.expect, ProbDist.uniform_apply, Fintype.sum_bool]
      exact congrArg ENNReal.ofReal (add_comm _ _)
    simp [f, e]
  apply fair_preserving (X := fun i => f i ∘ coord i)
  exact ⟨fun i => (r i).comp (BinaryEvidence.fair_sample.measurePreserving i),
    BinaryEvidence.fair_sample.indep.comp f (fun _ => measurable_of_finite _)⟩

theorem toggle_null {A : Set Stream} (a : MeasurableSet A) (φ : ℕ → ℕ)
    (h : ∀ᵐ s ∂streamLaw 0, ∀ᶠ m in atTop, toggle (φ m) s ∉ A) :
    ∀ᵐ s ∂streamLaw 0, s ∉ A := by
  let P := streamLaw 0
  let B m := toggle (φ m) ⁻¹' A
  have e (m) : MeasurableSet (B m) := (toggle_fair (φ m)).measurable a
  have t : Tendsto (fun m => ∫ s, (B m).indicator (1 : Stream → ℝ) s ∂P)
      atTop (𝓝 (∫ _ : Stream, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _)
      (fun m => ae_of_all _ fun s => ?_) ?_
    · exact fun m => (measurable_one.indicator (e m)).aestronglyMeasurable
    · by_cases b : s ∈ B m <;> simp [b]
    filter_upwards [h] with s hs
    exact tendsto_const_nhds.congr' (hs.mono fun m b =>
      (indicator_of_notMem (show s ∉ B m from b) _).symm)
  have v (m) : P.real (B m) = P.real A := by
    rw [measureReal_def, measureReal_def, (toggle_fair (φ m)).measure_preimage a.nullMeasurableSet]
  simp only [integral_indicator_one (e _), v, integral_zero] at t
  have z := tendsto_nhds_unique tendsto_const_nhds t
  rw [ae_iff]
  simp only [not_not, ofPred_mem_eq]
  change P A = 0
  rw [← ofReal_measureReal (μ := P), z, ENNReal.ofReal_zero]

end Rati.SLT.DiscountProbe.ProbePlan
