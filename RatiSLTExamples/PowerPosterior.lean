/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorConcentration
import RatiSLT.ResponseIdentification
import RatiSLTExamples.PowerResponse

/-! # Power schedules for an arbitrary prior over analytic responses -/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

open BinaryEvidence.HistoryModel

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {H : ProbePlan}
    {r : W → ℝ → ℝ} {f g : ℝ → ℝ} {n k : ℕ} {s : Stream}

variable [StandardBorelSpace W] [IsProbabilityMeasure ν] {α : ℝ}

theorem power_identifies_derivatives (hα : 0 < α) (hr : ∀ d, Measurable fun w => r w d)
    (ha : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0) :
    ((powerPlan α).responseModel r hr).Identifies ν
      (fun w => derivativeData (fun k => α * k ≤ 1 / 2) (r w)) :=
  response_identifies hr ha
    (.of_forall fun _ => .of_forall (power_inputs hα coord))
    (.of_forall fun _ => .of_forall (power_visible α coord))

theorem power_learns_iff (hα : 0 < α) (hr : ∀ d, Measurable fun w => r w d)
    (ha : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0)
    {u : W → ℝ} (hm : Measurable u) (hi : Integrable u ν) :
    ((powerPlan α).responseModel r hr).Learns ν u ↔
      Factors ν (fun w => derivativeData (fun k => α * k ≤ 1 / 2) (r w)) u :=
  (power_identifies_derivatives hα hr ha).learns_iff hm hi

theorem power_concentrates_iff (hα : 0 < α) (hr : ∀ d, Measurable fun w => r w d)
    (ha : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0)
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    [TopologicalSpace T] [SecondCountableTopology T] [BorelSpace T]
    [T2Space (ProbabilityMeasure T)] {u : W → T} (hm : Measurable u) :
    ((powerPlan α).responseModel r hr).Concentrates ν u ↔
      Factors ν (fun w => derivativeData (fun k => α * k ≤ 1 / 2) (r w)) u :=
  (power_identifies_derivatives hα hr ha).concentrates_iff hm

end Rati.SLT.DiscountProbe.ProbePlan
