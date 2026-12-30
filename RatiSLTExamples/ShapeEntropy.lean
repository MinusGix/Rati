/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ConditionalShapes
import RatiSLT.EntropyMixture

/-! # The cost in KL of changing the conditional shape

The inverse minority probability is unbounded. Its logarithm
has mean one on the uniform part of the prior. This gives a
finite KL budget even when the change favors the minority
shape at every positive distance from the endpoint.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Real Asymptotics
open scoped Topology

variable {S : Schedule}
open scoped ENNReal
open SingularLearningTheory ConfidenceRadius
variable {p h z : unitInterval} {μ : Population}
    {ρ σ : ProbabilityMeasure Population} {C U : ℕ → ℝ} {ε : ℝ}

theorem log_uniformWeight :
    Integrable (fun u => log u.val) (uniformWeight : Measure unitInterval) ∧
    (∫ u, log u.val ∂(uniformWeight : Measure unitInterval)) = -1 := by
  have h : Measurable (Subtype.val : unitInterval → ℝ) := measurable_subtype_coe
  have hm : (uniformWeight : Measure unitInterval).map Subtype.val =
      volume.restrict (Icc (0 : ℝ) 1) := MeasurableSet.map_coe_volume measurableSet_Icc
  constructor
  · refine (integrable_map_measure (g := log) measurable_log.aestronglyMeasurable
      h.aemeasurable).mp ?_
    rw [hm]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log')
  rw [← integral_map h.aemeasurable measurable_log.aestronglyMeasurable, hm,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_log]
  simp

def shapeLog (μ : Population) := log (minorityWeight (moment 1 μ))

theorem shapeLog_path (z u : unitInterval) : shapeLog (equalMeanPath z u) = log u.val := by
  rw [shapeLog, moment_path, minorityWeight]
  rcases u.property.1.eq_or_lt with hu|hu
  · simp [← hu]
  rw [ite_eq_left (by linarith), show (1 - (1 - 2 * u.val)) / 2 = u.val by ring,
    min_eq_left u.property.2]

theorem shapeLog_mean (p z : unitInterval) :
    Integrable shapeLog (shapePrior p z : Measure Population) ∧
    (∫ μ, shapeLog μ ∂(shapePrior p z : Measure Population)) = -(1 - p.val) := by
  let ν := (equalMeanSlab uniformWeight z : Measure Population)
  have hg : Measurable shapeLog :=
    (minorityWeight_measurable.comp (continuous_moment 1).measurable).log
  have hm := (continuous_equalMeanPath z).measurable
  have hi : Integrable shapeLog ν := by
    rw [show ν = (uniformWeight : Measure unitInterval).map (equalMeanPath z) from
        ProbabilityMeasure.toMeasure_map _,
      integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable]
    simpa only [Function.comp_def, shapeLog_path] using log_uniformWeight.1
  have he : (∫ μ, shapeLog μ ∂ν) = -1 := by
    rw [show ν = (uniformWeight : Measure unitInterval).map (equalMeanPath z) from
        ProbabilityMeasure.toMeasure_map _,
      integral_map hm.aemeasurable hg.aestronglyMeasurable]
    simp_rw [shapeLog_path]
    exact log_uniformWeight.2
  let ξ := ENNReal.ofReal p.val • Measure.dirac (point high)
  let η := ENNReal.ofReal (1 - p.val) • ν
  have hξ : Integrable shapeLog ξ :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hη : Integrable shapeLog η := hi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hξ.add_measure hη, ?_⟩
  change (∫ μ, shapeLog μ ∂(ξ + η)) = _
  rw [integral_add_measure hξ hη, integral_smul_measure, integral_smul_measure,
    integral_dirac, he, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  simp [shapeLog, point_moment, high, minorityWeight]

theorem splitPrior_entropy (p : unitInterval) :
    InformationTheory.klDiv (shapePrior p 0 : Measure Population)
      (splitPrior p : Measure Population) ≠ ∞ ∧
    (InformationTheory.klDiv (shapePrior p 0 : Measure Population)
      (splitPrior p : Measure Population)).toReal ≤ 1 - p.val := by
  have hb := kl_weight_bound (μ := (shapePrior p 0 : Measure Population))
    (ν := (splitPrior p : Measure Population))
    (minorityWeight_measurable.comp (continuous_moment 1).measurable)
    (.of_forall fun μ => (minorityWeight_range (moment 1 μ)).1) (shapeLog_mean p 0).1
    (conditionalMix_dominates _ _ _ _)
  exact ⟨hb.1, hb.2.trans_eq (congrArg Neg.neg (shapeLog_mean p 0).2 |>.trans (neg_neg _))⟩

/-- Both directions can be made small with a fixed choice of the mixing weight. -/
theorem shiftedPrior_entropy (p : unitInterval) (hh : h.val < 1) :
    InformationTheory.klDiv (shiftedPrior p h : Measure Population)
      (splitPrior p : Measure Population) ≤ ENNReal.ofReal (h.val * (1 - p.val)) ∧
    InformationTheory.klDiv (splitPrior p : Measure Population)
      (shiftedPrior p h : Measure Population) ≤ ENNReal.ofReal (-log (1 - h.val)) := by
  obtain ⟨hf, hb⟩ := splitPrior_entropy p
  obtain ⟨hr, hc⟩ := kl_priorMix (splitPrior p) (shapePrior p 0) hh
  refine ⟨(priorMix_kl (InformationTheory.klDiv_ne_top_iff.mp hf).1 h).trans ?_, ?_⟩
  · rw [ENNReal.ofReal_mul h.property.1]
    gcongr
    simpa only [ENNReal.ofReal_toReal hf] using ENNReal.ofReal_le_ofReal hb
  simpa only [shiftedPrior, ENNReal.ofReal_toReal hr] using ENNReal.ofReal_le_ofReal hc

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
