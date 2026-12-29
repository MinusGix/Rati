/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EqualMeanPriors

/-! # Weak continuity in how the displacement is distributed

Fix the radius law. Changing the exponent moves the fraction
of the population and the individual displacement. Even at
the extreme exponents the resulting priors vary continuously
in the weak topology.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {p a u : unitInterval} {σ : ProbabilityMeasure unitInterval}

theorem continuous_path_parameter (u : unitInterval) :
    Continuous (fun a => equalMeanPath a u) := by
  by_cases hu : u.val = 0
  · rw [show u = 0 from Subtype.ext hu]
    simp only [equalMeanPath_zero, continuous_const]
  have hc : Continuous (fun a : unitInterval => u.val ^ a.val) :=
    continuous_const.rpow continuous_subtype_val fun _ => .inl hu
  have hm : Continuous (fun a => movingSignal a u) :=
    (continuous_const.sub (continuous_const.mul hc)).subtype_mk _
  have hs : Continuous fun a => (movingShare a u).val :=
    continuous_const.rpow (continuous_const.sub continuous_subtype_val) fun _ => .inl hu
  have hp : Continuous fun a => point (movingSignal a u) := continuous_diracProba.comp hm
  have hf := continuous_segment.comp (continuous_const (y := point high) |>.prodMk (hp.prodMk hs))
  refine hf.congr fun a => ?_
  change LawFamily.segment _ _ _ = _
  simp only [LawFamily.segment, projIcc_of_mem _ (movingShare a u).property]
  rfl

theorem equalMean_integral (p : unitInterval) (σ : ProbabilityMeasure unitInterval)
    (a : unitInterval) (hg : Continuous g) :
    (∫ μ, g μ ∂(equalMeanPrior p σ a : Measure Population)) =
      p.val * g (point high) + (1 - p.val) *
        ∫ u, g (equalMeanPath a u) ∂(σ : Measure unitInterval) := by
  let δ : ProbabilityMeasure Population := ⟨Measure.dirac (point high), inferInstance⟩
  have hi (ρ : ProbabilityMeasure Population) : Integrable g (ρ : Measure Population) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := populationMean_mix δ (equalMeanSlab σ a) p.property.1
    (sub_nonneg.mpr p.property.2) (add_sub_cancel _ _) (hi _) (hi _)
  unfold populationMean at he
  refine he.trans ?_
  rw [show (δ : Measure Population) = Measure.dirac (point high) from rfl,
    integral_dirac, equalMeanSlab, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_equalMeanPath a).measurable.aemeasurable
      hg.measurable.aestronglyMeasurable]

theorem continuous_equalMeanPrior (p : unitInterval) (σ : ProbabilityMeasure unitInterval) :
    Continuous (equalMeanPrior p σ) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have ht : Continuous (fun b => ∫ u, f (equalMeanPath b u) ∂(σ : Measure unitInterval)) :=
    continuous_of_dominated (F := fun b u => f (equalMeanPath b u))
      (fun b => (f.continuous.comp (continuous_equalMeanPath b)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => f.norm_coe_le_norm _) (integrable_const ‖f‖)
      (.of_forall fun u => f.continuous.comp (continuous_path_parameter u))
  simp_rw [equalMean_integral _ _ _ f.continuous]
  exact (continuous_const.add (continuous_const.mul ht)).tendsto a

end Rati.SLT.DiscountProbe.FreshPanel
