/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.LocalTranslation
import RatiSLT.PopulationMean

/-! # Overlap of the predictive laws of two priors

A common subprobability measure on pairs of parameters need only
match the data laws, rather than the parameters. The coupling can
change at every stage, while the priors stay fixed.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {E W Y : Type*} [MeasurableSpace E] [MeasurableSpace W] [Fintype Y]
    {μ : Measure E} {π ρ : ProbabilityMeasure W} {f g : E → W}

private theorem contribution_le (P : LawFamily W Y) (hf : Measurable f)
    (hπ : μ.map f ≤ (π : Measure W)) (y : Y) :
    (∫ t, P.law (f t) y ∂μ) ≤ P.population π y := by
  rw [← integral_map hf.aemeasurable (P.measurable y).aestronglyMeasurable]
  exact integral_mono_measure hπ (.of_forall fun w => (P.law w).nonneg _) (P.integrable _ y)

/-- A partial coupling with identical data laws yields a lower
bound on the sum of the optimal two testing errors. -/
theorem common_data (P : LawFamily W Y) [IsFiniteMeasure μ] (hf : Measurable f)
    (hg : Measurable g) (hπ : μ.map f ≤ (π : Measure W)) (hρ : μ.map g ≤ (ρ : Measure W))
    (he : ∀ᵐ t ∂μ, P.law (f t) = P.law (g t)) :
    μ.real univ ≤ 1 - tvDist (P.population π) (P.population ρ) := by
  have hi (y) : Integrable (fun t => P.law (f t) y) μ := by
    refine Integrable.of_bound ((P.measurable y).comp hf).aestronglyMeasurable 1
      (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg ((P.law _).nonneg _)]
    exact (P.law _).le_one _
  rw [← sum_min_eq_one_sub_tvDist]
  have hsum : ∑ y, (∫ t, P.law (f t) y ∂μ) = μ.real univ := by
    rw [← integral_finsetSum _ fun y _ => hi y]
    simp [ProbDist.sum_eq_one]
  rw [← hsum]
  refine Finset.sum_le_sum fun y _ => le_min (contribution_le P hf hπ y) ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (contribution_le P hg hρ y)
  filter_upwards [he] with t ht
  exact congrArg (fun p : ProbDist Y ℝ => p y) ht

variable [AddGroup E] [MeasurableAdd E] [μ.IsAddRightInvariant] {U : Set E}

/-- Condition on a set of finite positive mass, then translate
within that set. The cost of the shift is the mass which leaves. -/
theorem translated_data (P : LawFamily W Y) (hU : MeasurableSet U)
    (hp : μ U ≠ 0) (ht : μ U ≠ ∞) (hf : Measurable f) (hg : Measurable g)
    (hπ : (π : Measure W) = (cond μ U).map f)
    (hρ : (ρ : Measure W) = (cond μ U).map g) (c : E)
    (he : ∀ t ∈ U, t + c ∈ U → P.law (f t) = P.law (g (t + c))) :
    (cond μ U).real (Math.staysIn U c) ≤ 1 - tvDist (P.population π) (P.population ρ) := by
  have := Math.cond_probability hp ht
  have hm : Measurable (fun t => t + c) := measurable_id.add_const _
  rw [← univ_inter (Math.staysIn U c), ← measureReal_restrict_apply MeasurableSet.univ]
  refine P.common_data hf (hg.comp hm) ?_ ?_ ?_
  · rw [hπ]
    exact Measure.map_mono Measure.restrict_le_self hf
  · rw [hρ, ← Measure.map_map hg hm]
    exact Measure.map_mono (Math.translate_cond_le hU c) hg
  filter_upwards [ae_restrict_of_ae (Math.cond_mem hU hp ht),
    ae_restrict_mem (Math.measurableSet_staysIn hU c)] with t hs ht'
  exact he t hs ht'

variable [TopologicalSpace E] [OpensMeasurableSpace E] [ContinuousAdd E]

/-- Even arbitrarily large experiments cannot identify which
prior generated the parameter when such a shift is available. -/
theorem translated_limit {A : ℕ → Type*} [∀ i, Fintype (A i)]
    {P : ∀ i, LawFamily W (A i)} {short : ℕ → Prop}
    (hU : IsOpen U) (hp : μ U ≠ 0) (ht : μ U ≠ ∞) (hf : Measurable f)
    (hg : Measurable g) (hπ : (π : Measure W) = (cond μ U).map f)
    (hρ : (ρ : Measure W) = (cond μ U).map g) {c : ℕ → E} (hc : Tendsto c atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, short i → ∀ t ∈ U, t + c i ∈ U →
      (P i).law (f t) = (P i).law (g (t + c i))) :
    ∀ ε > 0, ∀ᶠ i in atTop, short i →
      tvDist ((P i).population π) ((P i).population ρ) < ε := by
  intro ε hε
  have hs := Math.staysIn_limit hU hp ht hc
  filter_upwards [hs.eventually (lt_mem_nhds (sub_lt_self _ hε)), he] with i hi hi' h
  have hu := (P i).translated_data hU.measurableSet hp ht hf hg hπ hρ (c i) (hi' h)
  linarith

end Rati.SLT.LawFamily
