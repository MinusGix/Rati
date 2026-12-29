/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OverlapReport
import RatiSLT.ConditionalVariation

/-! # The exact cost of erasing inconclusive histories

The two states have overlap masses a and b. At prior b/(a+b)
the weighted masses tie. The limiting deficiency from the coarse
report to the record is ab/(a+b) times the total variation distance
of the conditional laws, with the probability distance normalized
to lie in [0,1].
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Rati.Math Channel.TwoState
open ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {t : ℝ}

def commonLaw (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :=
  (H.actionLaw u)[|H.overlapSet u J v]

def commonVariation (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :=
  MeasureTheory.tvDist (J.commonLaw v H u) (H.commonLaw u J v) / 2

theorem commonLaw_probability (h : ¬ H.actionLaw u ⟂ₘ J.actionLaw v) :
    IsProbabilityMeasure (H.commonLaw u J v) := by
  apply cond_isProbabilityMeasure
  exact fun he => (commonMass_pos_iff.mpr h).ne'
    (by rw [commonMass, measureReal_def, he, ENNReal.toReal_zero])

theorem commonLaw_zero (h : H.actionLaw u ⟂ₘ J.actionLaw v) :
    H.commonLaw u J v = 0 := by
  have he := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (commonMass_zero_iff.mpr h)
  rw [commonLaw, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr he, smul_zero]

theorem commonVariation_zero_iff :
    H.commonVariation u J v = 0 ↔ H.commonLaw u J v = J.commonLaw v H u := by
  by_cases h : H.actionLaw u ⟂ₘ J.actionLaw v
  · simp [commonVariation, commonLaw_zero h, commonLaw_zero h.symm]
  have := commonLaw_probability h
  have := commonLaw_probability (fun h' => h h'.symm : ¬J.actionLaw v ⟂ₘ H.actionLaw u)
  rw [commonVariation, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    MeasureTheory.tvDist_eq_zero_iff, eq_comm]

theorem tie_error (h : ¬H.actionLaw u ⟂ₘ J.actionLaw v) :
    let a := H.commonMass u J v
    let b := J.commonMass v H u
    H.residualRisk u J v (b / (a + b)) = a * b / (a + b) * (1 - H.commonVariation u J v) := by
  have ha := commonMass_pos_iff.mpr h
  have hb := commonMass_pos_iff.mpr (fun h' => h h'.symm : ¬J.actionLaw v ⟂ₘ H.actionLaw u)
  dsimp only
  rw [residualRisk_restrict _ _ _ _ (div_pos hb (add_pos ha hb)).le]
  unfold commonMass commonVariation commonLaw
  rw [overlapSet_comm J v H u]
  apply Testing.conditional_error (measurable_overlapSet _ _ _ _) ha _
    (measurable_densityLimit H u J v) (withDensity_limit H u J v)
  rw [overlapSet_comm]
  exact hb

theorem overlap_deficiency (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) :
    Tendsto (fun n => (H.overlapReport u J v).deficiency (H.pairChannel u J v n)) atTop
      (𝓝 (Coordinate.uncertainty (H.silenceMass u J v) * H.commonVariation u J v)) := by
  by_cases h : H.actionLaw u ⟂ₘ J.actionLaw v
  · simp only [overlapReport, Channel.deficiency_from_disclosure, silenceMass, ↓reduceIte,
      Bool.false_eq_true, commonMass_zero_iff.mpr h, commonMass_zero_iff.mpr h.symm,
      Coordinate.uncertainty, zero_add, div_zero, max_self, zero_mul]
    exact tendsto_const_nhds
  have ha := commonMass_pos_iff.mpr h
  have hb := commonMass_pos_iff.mpr (fun h' => h h'.symm : ¬J.actionLaw v ⟂ₘ H.actionLaw u)
  let a := H.commonMass u J v
  let b := J.commonMass v H u
  have hp : 0 < a + b := add_pos ha hb
  have ht : b / (a + b) ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hb hp).le, (div_le_one hp).mpr (le_add_of_nonneg_left ha.le)⟩
  have hl := pair_risk_limit H u J v ht
  rw [tie_error h] at hl
  have hn := (tendsto_const_nhds (x := (0 : ℝ))).max (hl.const_sub (a * b / (a + b)))
  have hv : 0 ≤ H.commonVariation u J v :=
    div_nonneg MeasureTheory.tvDist_nonneg zero_le_two
  have he : max 0 (a * b / (a + b) - a * b / (a + b) * (1 - H.commonVariation u J v)) =
      a * b / (a + b) * H.commonVariation u J v := by
    rw [show a * b / (a + b) - a * b / (a + b) * (1 - H.commonVariation u J v) =
      a * b / (a + b) * H.commonVariation u J v by ring, max_eq_right
      (mul_nonneg (div_pos (mul_pos ha hb) hp).le hv)]
  simp only [overlapReport, disclosure_test _ _ (show 0 < H.silenceMass u J v false +
    H.silenceMass u J v true from hp)]
  rw [he] at hn
  exact hn


/-- Silence is sufficient exactly when the conditional laws of the
inconclusive histories coincide. If the histories are null both
conditional measures are zero. -/
theorem overlapReport_limit_iff :
    Channel.LimitExperiment (H.pairChannel u J v) (H.overlapReport u J v) ↔
      H.commonLaw u J v = J.commonLaw v H u := by
  have hl := overlap_deficiency H u J v
  refine ⟨fun h => ?_, fun h => ⟨simulate_overlapReport _ _ _ _, ?_⟩⟩
  · by_cases hs : H.actionLaw u ⟂ₘ J.actionLaw v
    · rw [commonLaw_zero hs, commonLaw_zero hs.symm]
    have ha := commonMass_pos_iff.mpr hs
    have hb := commonMass_pos_iff.mpr (fun h' => hs h'.symm : ¬J.actionLaw v ⟂ₘ H.actionLaw u)
    have hp : 0 < Coordinate.uncertainty (H.silenceMass u J v) :=
      div_pos (mul_pos ha hb) (add_pos ha hb)
    exact commonVariation_zero_iff.mp
      ((mul_eq_zero.mp (tendsto_nhds_unique hl h.from_limit)).resolve_left hp.ne')
  rwa [commonVariation_zero_iff.mpr h, mul_zero] at hl

theorem overlapReport_dominates_iff :
    (∀ n, (H.overlapReport u J v).BlackwellDominates (H.pairChannel u J v n)) ↔
      H.commonLaw u J v = J.commonLaw v H u := by
  rw [← overlapReport_limit_iff]
  refine ⟨fun h => ⟨simulate_overlapReport _ _ _ _, ?_⟩,
    fun h => h.dominates (pair_refining _ _ _ _)⟩
  exact tendsto_const_nhds.congr fun n => (Channel.deficiency_zero.mpr (h n)).symm

end Rati.SLT.DiscountProbe.ProbePlan
