/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

/-- The weak topology makes interpolation between populations continuous. -/
theorem continuous_populationMix (μ ν : ProbabilityMeasure W) :
    Continuous fun t : Icc (0 : ℝ) 1 =>
      populationMix μ ν (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h := continuous_subtype_val (p := fun x : ℝ => x ∈ Icc (0 : ℝ) 1)
  have hc := ((continuous_const (y := (1 : ℝ)) |>.sub h).mul
    (continuous_const (y := populationMean f μ))).add
    (h.mul (continuous_const (y := populationMean f ν)))
  have he (s : Icc (0 : ℝ) 1) := populationMean_mix (g := f) μ ν
    (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)
    (f.integrable _) (f.integrable _)
  simp only [populationMean] at he
  simp_rw [he]
  exact hc.tendsto t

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
