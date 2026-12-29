/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationMean

/-!
# Continuous targets of a population

Mixtures give a path between any two laws. Any continuous target
that separates them already has infinitely many possible values.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {W D : Type*} [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    [MetricSpace D]

def segment (μ ν : ProbabilityMeasure W) (t : ℝ) : ProbabilityMeasure W :=
  let a := projIcc (0 : ℝ) 1 zero_le_one t
  populationMix μ ν (sub_nonneg.mpr a.property.2) a.property.1 (sub_add_cancel _ _)

omit [TopologicalSpace W] [OpensMeasurableSpace W] in
theorem segment_mean {f : W → ℝ} {μ ν : ProbabilityMeasure W} (t : ℝ)
    (hμ : Integrable f (μ : Measure W)) (hν : Integrable f (ν : Measure W)) :
    let a := projIcc (0 : ℝ) 1 zero_le_one t
    populationMean f (segment μ ν t) =
      (1 - a.val) * populationMean f μ + a.val * populationMean f ν := by
  intro a
  exact populationMean_mix μ ν (sub_nonneg.mpr a.property.2) a.property.1 (sub_add_cancel _ _)
    hμ hν

theorem continuous_segment : Continuous fun p : ProbabilityMeasure W × ProbabilityMeasure W × ℝ =>
    segment p.1 p.2.1 p.2.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let A (p : ProbabilityMeasure W × ProbabilityMeasure W × ℝ) :=
    projIcc (0 : ℝ) 1 zero_le_one p.2.2
  have ha : Continuous fun p => (A p).val :=
    continuous_subtype_val.comp (continuous_projIcc.comp (continuous_snd.comp continuous_snd))
  have hf := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have hc := ((continuous_const (y := (1 : ℝ)) |>.sub ha).mul
    (hf.comp continuous_fst)).add (ha.mul (hf.comp (continuous_fst.comp continuous_snd)))
  have he (p : ProbabilityMeasure W × ProbabilityMeasure W × ℝ) :
      populationMean f (segment p.1 p.2.1 p.2.2) =
        (1 - (A p).val) * populationMean f p.1 + (A p).val * populationMean f p.2.1 :=
    segment_mean _ (f.integrable _) (f.integrable _)
  simp only [populationMean] at he
  simp_rw [he]
  exact hc.tendsto p

/-- The weak topology makes interpolation between populations continuous. -/
theorem continuous_populationMix (μ ν : ProbabilityMeasure W) :
    Continuous fun t : Icc (0 : ℝ) 1 =>
      populationMix μ ν (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _) := by
  let f := fun t : Icc (0 : ℝ) 1 => (μ, ν, t.val)
  have cf : Continuous f := continuous_const.prodMk
    (continuous_const.prodMk continuous_subtype_val)
  apply ((continuous_segment (W := W)).comp cf).congr
  intro t
  have he : projIcc (0 : ℝ) 1 zero_le_one t.val = t := projIcc_of_mem _ t.property
  change segment μ ν t.val = _
  apply ProbabilityMeasure.toMeasure_injective
  simp only [segment, populationMix, he]

theorem infinite_population_target {F : ProbabilityMeasure W → D}
    (hf : Continuous F) {μ ν : ProbabilityMeasure W} (h : F μ ≠ F ν) :
    (range F).Infinite := by
  let z (t : Icc (0 : ℝ) 1) :=
    populationMix μ ν (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  let a : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let b : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have ha : z a = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [z, a, populationMix]
  have hb : z b = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [z, b, populationMix]
  have hc : Continuous fun t => dist (F μ) (F (z t)) :=
    continuous_const.dist (hf.comp (continuous_populationMix μ ν))
  have hl := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b) hc.continuousOn
  rw [ha, hb, dist_self] at hl
  intro ht
  apply Icc_infinite (dist_pos.mpr h)
  refine (ht.image (dist (F μ))).subset ?_
  intro r hr
  obtain ⟨s, _, hs⟩ := hl hr
  exact ⟨_, ⟨z s, rfl⟩, hs⟩

end Rati.SLT.LawFamily
