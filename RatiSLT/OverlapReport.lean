/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeedbackComparison
import Rati.Learning.LimitExperiment

/-! # Reporting only whether the state was identified

The observer gets the true state on the singular histories and a
single silence symbol on all the overlap histories. This report
can always be simulated in the limit. Silence can discard evidence
about the state even though it preserves the chance of identification.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Rati.Math Channel.TwoState
open ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {t : ℝ}

/-- Probability of the overlap event under the first law. -/
def commonMass (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :=
  (H.actionLaw u).real (H.overlapSet u J v)

def silenceMass (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (b : Bool) :=
  if b then J.commonMass v H u else H.commonMass u J v

theorem commonMass_mem (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    H.commonMass u J v ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

theorem commonMass_zero_iff :
    H.commonMass u J v = 0 ↔ H.actionLaw u ⟂ₘ J.actionLaw v := by
  rw [commonMass, measureReal_eq_zero_iff (measure_ne_top _ _), actionLaw_singular_iff, ae_iff]
  simp only [not_not, overlapSet]

theorem commonMass_pos_iff :
    0 < H.commonMass u J v ↔ ¬H.actionLaw u ⟂ₘ J.actionLaw v := by
  rw [← commonMass_zero_iff]
  exact ⟨fun h => h.ne', fun h => (commonMass_mem H u J v).1.lt_of_ne (Ne.symm h)⟩

theorem silenceMass_mem (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (b : Bool) :
    0 ≤ H.silenceMass u J v b ∧ H.silenceMass u J v b ≤ 1 := by
  cases b
  · exact commonMass_mem _ _ _ _
  exact commonMass_mem _ _ _ _

def overlapReport (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :=
  Channel.disclosure (H.silenceMass u J v) (H.silenceMass_mem u J v)

theorem residualRisk_comm (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    H.residualRisk u J v t = J.residualRisk v H u (1 - t) := by
  refine tendsto_nhds_unique (pair_risk_limit H u J v ht)
    ((pair_risk_limit J v H u (t := 1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).congr ?_)
  intro n
  simp only [Channel.TwoState.risk, pairChannel, sub_sub_cancel, Bool.false_eq_true, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ => min_comm _ _

theorem residualRisk_restrict (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (ht : 0 ≤ t) :
    H.residualRisk u J v t =
      ∫ s in H.overlapSet u J v, min t ((H.densityLimit u J v s).toReal * (1 - t))
        ∂H.actionLaw u := by
  rw [residualRisk, ← integral_indicator (measurable_overlapSet _ _ _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(H.follows_actionLaw u).ae_hellinger_zero J v] with s hs
  by_cases ha : s ∈ H.overlapSet u J v
  · rw [Set.indicator_of_mem ha]
  rw [Set.indicator_of_notMem ha, densityLimit_eq (hs.mpr ha), ENNReal.ofReal_zero,
    ENNReal.toReal_zero, zero_mul, min_eq_right ht]

theorem residualRisk_le_mass (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    H.residualRisk u J v t ≤ H.commonMass u J v * t := by
  rw [residualRisk_restrict _ _ _ _ ht.1, commonMass, ← smul_eq_mul, ← setIntegral_const]
  refine integral_mono ?_ (integrable_const t) (fun _ => min_le_left _ _)
  refine (integrable_const t).mono' ?_ (Eventually.of_forall fun s => ?_)
  · exact (measurable_const.min ((measurable_densityLimit _ _ _ _).ennreal_toReal.mul
      measurable_const)).aestronglyMeasurable
  rw [Real.norm_of_nonneg (le_min ht.1 (mul_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.mpr ht.2)))]
  exact min_le_left _ _

theorem overlapReport_risk (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    H.residualRisk u J v t ≤ Channel.TwoState.risk (H.overlapReport u J v) 1 t := by
  rw [overlapReport, risk_disclosure _ _ ht]
  refine le_min (residualRisk_le_mass _ _ _ _ ht) ?_
  rw [residualRisk_comm H u J v ht]
  exact residualRisk_le_mass _ _ _ _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem simulate_overlapReport (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    Tendsto (fun n => (H.pairChannel u J v n).deficiency (H.overlapReport u J v)) atTop (𝓝 0) :=
  ((H.pair_limit u J v).deficiency_zero_iff
    (constant_risk_limit (H.overlapReport u J v) atTop)).mpr
      fun _ => H.overlapReport_risk u J v

end Rati.SLT.DiscountProbe.ProbePlan
