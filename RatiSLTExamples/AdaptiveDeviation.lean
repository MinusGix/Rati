/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DeviationQuestions
import RatiSLT.DeviationRisk
import RatiSLT.CommonRisk
import RatiSLTExamples.PanelPooling
import RatiSLTExamples.RetainedPanels

/-!
# Asking about distance from a first estimate

The target is a single number. Compare one common question,
two successive questions and arbitrarily long preassigned lists.
For short records we also compare retaining the original observations
with discarding each panel after computing its estimate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink TwoReports

variable {Y : Type*} [Fintype Y] {n m : ℕ} {d : ℝ}

/-- Every common question has exactly the risk of ignoring the data.
This holds for each panel, regardless of its size and link quality. -/
theorem one_question_dispersion_risk (L : Fin n → Channel Bool Y ℝ)
    (b : Channel (Row m) Bool ℝ) :
    let P := fun μ => replies L (((records m d).population μ).bind b.kernel)
    minimaxMSE P dispersion = 1/4 ∧ minimaxMSE P meanDeviation = 1/4 := by
  have : PreconnectedSpace Signal := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact ⟨common_risk (records m d) (continuous_record _ _) L b
      variance_mem point_dispersion extremes_dispersion,
    common_risk (records m d) (continuous_record _ _) L b
      deviation_mem point_deviation extremes_deviation⟩

namespace Pooling

theorem same_panel {I : ℕ → Type*} [∀ i, Nonempty (I i)] [∀ i, Fintype (I i)]
    (hi : Tendsto (fun i => Fintype.card (I i)) atTop atTop) :
    WithFollowup marked design.individual I meanDeviation ∧
    Planned marked design.individual I meanDeviation ∧
    ∀ k : ℕ, ¬ Prepared marked design.individual (fun _ => Fin k) meanDeviation := by
  have h := deviation_two attenuates (L := marked) (fun j _ => every_order j) hi
  refine ⟨h, (deviation_planned_iff attenuates).mpr h, fun k hk => ?_⟩
  have ht := deviation_prepared_grows (S := design) hk
  obtain ⟨i, hi⟩ := (ht.eventually (eventually_gt_atTop k)).exists
  simp at hi

theorem feedback_budget {I : ℕ → Type*} [∀ i, Nonempty (I i)] [∀ i, Fintype (I i)] :
    WithFollowup marked design.individual I meanDeviation ↔
      Tendsto (fun i => Fintype.card (I i)) atTop atTop :=
  (deviation_followup_iff attenuates).trans (and_iff_right fun j _ => every_order j)

end Pooling

open MeasureTheory.LevyProkhorov

theorem deviation_keep_or_forget :
    Tendsto (twoActions.minimax meanDeviation) atTop (𝓝 (1/64 : ℝ)) ∧
    Estimable twoActions.pooled meanDeviation ∧
    ¬ ∃ R, Consistent twoActions.experiments meanDeviation R := by
  refine ⟨deviation_minimax twoActions_vanish
    ⟨twoActions_length, twoActions_enough 2⟩ (.of_forall fun _ => show 2 < 4 by decide),
    (deviation_pooled twoActions_vanish).mpr
      ((pooled_full_law_iff twoActions_vanish).mp twoActions_retained), ?_⟩
  rw [consistent_iff_available twoActions_vanish continuous_meanDeviation, deviation_moments,
    ← estimable_iff_available twoActions_vanish probabilityMeasureHomeomorph.continuous,
    full_law_iff_available twoActions_vanish]
  intro h
  obtain ⟨i, hi⟩ := (h.1.eventually (eventually_gt_atTop 2)).exists
  exact (lt_irrefl 2) hi

end Rati.SLT.DiscountProbe.FreshPanel
