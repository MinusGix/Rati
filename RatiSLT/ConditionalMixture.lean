/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorSegment
import RatiSLT.Decision

/-! # Mixing priors conditionally on a common observable

If two priors agree on the law of a statistic, we may choose
their mixing weights as measurable functions of that statistic.
The new prior still gives exactly the same law to the statistic.
No regular conditional probability is required.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology
variable {W V : Type*} [MeasurableSpace W] [MeasurableSpace V] {ρ σ : ProbabilityMeasure W}
    {g : W → V} {f : V → ℝ}

theorem weightedPrior_map (μ : Measure W) (hg : Measurable g) (hf : Measurable f) :
    (weightedPrior μ (f ∘ g)).map g = weightedPrior (μ.map g) f := by
  ext s hs
  rw [weightedPrior, weightedPrior, Measure.map_apply hg hs,
    withDensity_apply _ (hg hs), withDensity_apply _ hs,
    setLIntegral_map hs hf.ennreal_ofReal hg]
  rfl

def conditionalLaw (ρ σ : ProbabilityMeasure W) (g : W → V) (f : V → ℝ) :=
  weightedPrior (ρ : Measure W) (f ∘ g) +
    weightedPrior (σ : Measure W) ((fun v => 1 - f v) ∘ g)

theorem conditionalLaw_map (hg : Measurable g) (hf : Measurable f)
    (hr : ∀ v, f v ∈ Icc (0 : ℝ) 1)
    (h : (ρ : Measure W).map g = (σ : Measure W).map g) :
    (conditionalLaw ρ σ g f).map g = (ρ : Measure W).map g := by
  rw [conditionalLaw, Measure.map_add _ _ hg, weightedPrior_map _ hg hf,
    weightedPrior_map _ hg (f := fun v => 1 - f v) (measurable_const.sub hf), h,
    weightedPrior, weightedPrior,
    ← withDensity_add_left hf.ennreal_ofReal]
  convert withDensity_one (μ := (σ : Measure W).map g) using 2
  funext v
  simp only [Pi.add_apply, Pi.one_apply]
  rw [← ENNReal.ofReal_add (hr v).1 (sub_nonneg.mpr (hr v).2), add_sub_cancel,
    ENNReal.ofReal_one]

def conditionalMix (hg : Measurable g) (hf : Measurable f)
    (hr : ∀ v, f v ∈ Icc (0 : ℝ) 1)
    (h : (ρ : Measure W).map g = (σ : Measure W).map g) : ProbabilityMeasure W :=
  ⟨conditionalLaw ρ σ g f, ⟨by
    have he := congrArg (fun μ : Measure V => μ univ) (conditionalLaw_map hg hf hr h)
    simpa only [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ] using he⟩⟩

theorem conditionalMix_map (hg : Measurable g) (hf : Measurable f)
    (hr : ∀ v, f v ∈ Icc (0 : ℝ) 1)
    (h : (ρ : Measure W).map g = (σ : Measure W).map g) :
    (conditionalMix hg hf hr h : Measure W).map g = (ρ : Measure W).map g :=
  conditionalLaw_map hg hf hr h

theorem conditionalMix_dominates (hg : Measurable g) (hf : Measurable f)
    (hr : ∀ v, f v ∈ Icc (0 : ℝ) 1)
    (h : (ρ : Measure W).map g = (σ : Measure W).map g) :
    weightedPrior (ρ : Measure W) (f ∘ g) ≤ (conditionalMix hg hf hr h : Measure W) :=
  Measure.le_add_right le_rfl

end Rati.SLT.LawFamily
