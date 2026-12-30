/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConditionalMixture
import RatiSLTExamples.EqualMeanRates

/-! # Two shapes with a common mean

At mean 1 - 2u, the first population puts mass u at the low
endpoint and the remainder at the high endpoint. The other
population is constant. Their costs are 4u and 4u². The reference
prior draws the first shape with probability u on the open
interval. Both shapes coincide at the endpoints.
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

def shapePrior (p z : unitInterval) := equalMeanPrior p uniformWeight z

def minorityWeight (m : ℝ) := if m < 1 then min ((1 - m) / 2) 1 else 1

theorem minorityWeight_measurable : Measurable minorityWeight := by
  unfold minorityWeight
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (((measurable_const.sub measurable_id).div_const _).min measurable_const) measurable_const

theorem minorityWeight_range (m : ℝ) : minorityWeight m ∈ Ioc (0 : ℝ) 1 := by
  unfold minorityWeight
  split_ifs with hm
  · exact ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
  exact ⟨one_pos, le_rfl⟩

theorem minorityWeight_unit (m : ℝ) : minorityWeight m ∈ Icc (0 : ℝ) 1 :=
  Ioc_subset_Icc_self (minorityWeight_range m)

def splitPrior (p : unitInterval) : ProbabilityMeasure Population :=
  conditionalMix (ρ := shapePrior p 0) (σ := shapePrior p 1) (continuous_moment 1).measurable
    minorityWeight_measurable minorityWeight_unit (equalMeanPrior_law _ _ _ _)

def shiftedPrior (p h : unitInterval) := priorMix (splitPrior p) (shapePrior p 0) h

theorem splitPrior_mean (p : unitInterval) :
    (splitPrior p : Measure Population).map (moment 1) =
      (shapePrior p 0 : Measure Population).map (moment 1) :=
  conditionalMix_map _ _ _ _

theorem shiftedPrior_mean (p h : unitInterval) :
    (shiftedPrior p h : Measure Population).map (moment 1) =
      (splitPrior p : Measure Population).map (moment 1) :=
  (priorMix_map _ _ _ (continuous_moment 1).measurable (splitPrior_mean p)).trans
    (splitPrior_mean p).symm

theorem shapePrior_mass (p z : unitInterval) :
    (shapePrior p z : Measure Population).real {point high} = p.val :=
  equalMeanPrior_mass uniformWeight_volume one_pos p z

theorem splitPrior_mass (p : unitInterval) :
    (splitPrior p : Measure Population).real {point high} = p.val := by
  rw [← shapePrior_mass p 0]
  change (conditionalLaw (shapePrior p 0) (shapePrior p 1) (moment 1)
    minorityWeight).real {point high} = _
  simp [conditionalLaw, weightedPrior, Measure.real,
    withDensity_apply _ (measurableSet_singleton _), point_moment,
    high, minorityWeight]

theorem shiftedPrior_mass (p h : unitInterval) :
    (shiftedPrior p h : Measure Population).real {point high} = p.val := by
  rw [shiftedPrior, priorMix_value, splitPrior_mass, shapePrior_mass]
  ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
