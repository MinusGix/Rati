/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorEvents
import RatiSLTExamples.PowerPosterior

/-! # All surviving posterior events for power schedules -/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

open BinaryEvidence.HistoryModel

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {H : ProbePlan}
    {r : W → ℝ → ℝ} {f g : ℝ → ℝ} {n k : ℕ} {s : Stream}
variable [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure ν] {α : ℝ}

/-- Use the derivatives up through the critical order, including equality. -/
def powerData (α : ℝ) (r : W → ℝ → ℝ) (w : W) :=
  derivativeData (fun k => α * k ≤ 1 / 2) (r w)

theorem power_sameNullSets (ha : 0 < α) (hr : ∀ d, Measurable fun w => r w d)
    (hf : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0) :
    ((powerPlan α).responseModel r hr).SameNullSets ν (powerData α r) := by
  have hl := (power_identifies_derivatives ha hr hf).1
  refine hl.sameNullSets_of_ae hf ?_
  intro w z hw hz he
  rw [response_stream, response_stream]
  have h := derivativeData_eq_iff.mp he
  have hd : ∀ s, agrees ((powerPlan α).inputs coord s) (r w) (r z) :=
    fun s j hj => h j ((power_visible α coord s j).mp hj)
  have hd' : ∀ s, agrees ((powerPlan α).inputs coord s) (r z) (r w) :=
    fun s j hj => (hd s j hj).symm
  exact le_antisymm ((readout_ac_iff (.of_forall (power_inputs ha coord)) hw hz).mpr
    (.of_forall hd)).ae_le ((readout_ac_iff (.of_forall (power_inputs ha coord)) hz hw).mpr
      (.of_forall hd')).ae_le

theorem power_event_vanishes (ha : 0 < α) (hr : ∀ d, Measurable fun w => r w d)
    (hf : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0) {A : Set W} (hA : MeasurableSet A) :
    let M := (powerPlan α).responseModel r hr
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      Tendsto (fun n => (M.pathLaw ν id n s : Measure W).real A) atTop (𝓝 0) ↔
        ProbabilityTheory.condDistrib id (powerData α r) ν (powerData α r w) A = 0 :=
  (power_sameNullSets ha hr hf).event_vanishes
    (power_identifies_derivatives ha hr hf).1.aemeasurable measurable_id hA

end Rati.SLT.DiscountProbe.ProbePlan
