/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Probabilities of strict decisions under joint weak convergence

The two costs and the comparison price may all depend on the record.
If neither limiting cost ties the limiting price with positive probability,
the strict reversal probability converges.
-/

noncomputable section
namespace Rati.Learning
open Filter MeasureTheory Set
open scoped Topology

variable {ι Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
  {L : Filter ι} {Y : ι → Ω → E} {X : Ω' → E}

theorem event_probability (h : TendstoInDistribution Y L X (fun _ => P) Q)
    {s : Set E} (hs : MeasurableSet s) (hn : Q (X ⁻¹' frontier s) = 0) :
    Tendsto (fun i => P.real (Y i ⁻¹' s)) L (𝓝 (Q.real (X ⁻¹' s))) := by
  have hb : Q.map X (frontier s) = 0 := by
    rwa [Measure.map_apply_of_aemeasurable h.aemeasurable_limit isClosed_frontier.measurableSet]
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
  change Tendsto (fun i => P.map (Y i) s) L (𝓝 (Q.map X s)) at he
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hs] at he
  have hl := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he
  refine hl.congr fun i => ?_
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hs]
  rfl

theorem straddle_probability (h : TendstoInDistribution Y L X (fun _ => P) Q)
    {f p g : E → ℝ} (hf : Continuous f) (hp : Continuous p) (hg : Continuous g)
    (h₁ : Q {z | f (X z) = p (X z)} = 0) (h₂ : Q {z | g (X z) = p (X z)} = 0) :
    Tendsto (fun i => P.real {ω | f (Y i ω) < p (Y i ω) ∧ p (Y i ω) < g (Y i ω)}) L
      (𝓝 (Q.real {z | f (X z) < p (X z) ∧ p (X z) < g (X z)})) := by
  let s := {y | f y < p y}
  let t := {y | p y < g y}
  refine event_probability h (s := s ∩ t)
    ((isOpen_lt hf hp).inter (isOpen_lt hp hg)).measurableSet ?_
  refine measure_mono_null ?_ (measure_union_null h₁ h₂)
  intro z hz
  rcases frontier_inter_subset s t hz with hs | ht
  · exact Or.inl (frontier_lt_subset_eq hf hp hs.1)
  exact Or.inr (Eq.symm (frontier_lt_subset_eq hp hg ht.2))

end Rati.Learning
