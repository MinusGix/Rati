/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Measurability of priors on spaces of probability measures

Identify the evaluation σ-algebra with the weak Borel σ-algebra
when a continuous, measurably computed statistic embeds the compact
space of probability measures into a Hausdorff Borel space.
-/

public section
namespace Rati.Math
open MeasureTheory Set Filter MeasurableSpace
open scoped Topology

variable {W : Type*} [MeasurableSpace W]

theorem measurable_probability_integral {g : W → ℝ} (hg : Measurable g)
    (hi : ∀ μ : ProbabilityMeasure W, Integrable g (μ : Measure W)) :
    Measurable fun μ : ProbabilityMeasure W => ∫ w, g w ∂(μ : Measure W) := by
  simp_rw [fun μ => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi μ)]
  exact ((Measure.measurable_lintegral hg.ennreal_ofReal).comp
    measurable_subtype_coe).ennreal_toReal.sub
      ((Measure.measurable_lintegral hg.neg.ennreal_ofReal).comp
        measurable_subtype_coe).ennreal_toReal

variable [TopologicalSpace W] [BorelSpace W] [HasOuterApproxClosed W]

theorem probability_measurable_le_borel :
    (inferInstance : MeasurableSpace (ProbabilityMeasure W)) ≤ borel (ProbabilityMeasure W) := by
  change MeasurableSpace.comap (fun μ : ProbabilityMeasure W => (μ : Measure W)) _ ≤ _
  let := borel (ProbabilityMeasure W)
  have : BorelSpace (ProbabilityMeasure W) := ⟨rfl⟩
  apply Measurable.comap_le
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iff_le_liminf.mpr fun μ =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_id (x := 𝓝 μ)) hs

theorem probability_borel_of_statistic [CompactSpace (ProbabilityMeasure W)]
    {D : Type*} [TopologicalSpace D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
    {f : ProbabilityMeasure W → D} (hc : Continuous f) (hm : Measurable f)
    (hi : Function.Injective f) : BorelSpace (ProbabilityMeasure W) := by
  refine ⟨le_antisymm probability_measurable_le_borel ?_⟩
  rw [borel_eq_generateFrom_isClosed]
  refine generateFrom_le fun s hs => ?_
  have h : IsClosed s := hs
  rw [← Set.preimage_image_eq s hi]
  exact hm (h.isCompact.image hc).isClosed.measurableSet

end Rati.Math
