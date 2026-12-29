/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PredictiveMoment
import RatiSLT.PricedChoice

/-! # Value of a posterior decision with two actions

Start with always taking the safe action. Each record saves
the positive part of the predictive advantage of switching,
already weighted by its probability.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {g : W → ℝ}
    (P : LawFamily W Y)

theorem binary_advantage {L : W → Bool → ℝ} (hl : BoundedLoss L) :
    P.optimalRisk π L +
      ∑ y, max (P.predictiveMoment π (fun w => L w false) y -
        P.predictiveMoment π (fun w => L w true) y) 0 =
      ∫ w, L w false ∂π := by
  rw [optimalRisk, P.policyRisk_eq hl, ProbDist.expect, ← P.sum_predictiveMoment (hl.report false),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  let v := fun b => P.predictiveMoment π (fun w => L w b) y
  let d := P.posteriorAction π L y
  have hu (b) : v d ≤ v b := by
    unfold v
    rw [P.predictiveMoment_eq (hl.report _), P.predictiveMoment_eq (hl.report _)]
    exact mul_le_mul_of_nonneg_left (P.posteriorAction_optimal π L y b) ((P.average π).nonneg y)
  rw [← P.predictiveMoment_eq (hl.report _)]
  change v d + max (v false - v true) 0 = v false
  cases hd : d
  · have hh := hu true
    rw [hd] at hh
    rw [max_eq_right (sub_nonpos.mpr hh), add_zero]
  have hh := hu false
  rw [hd] at hh
  rw [max_eq_left (sub_nonneg.mpr hh)]
  ring

namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    (D : PricedChoice W) (c : ℝ)

omit [MeasurableSpace W] [OpensMeasurableSpace W] [CompactSpace W] in
theorem regret_gap (w : W) :
    D.regret c w false - D.regret c w true = D.safe w - c * D.costly w := by
  simp only [regret, actionRegret, reward, Bool.false_eq_true, ↓reduceIte]
  ring

def advantage (π : Measure W) [IsProbabilityMeasure π] (y : Y) :=
  max (P.predictiveMoment π D.safe y - P.average π y * (c * P.posterior π D.costly y)) 0

theorem risk_advantage :
    P.optimalRisk π (D.regret c) + ∑ y, D.advantage P c π y =
      ∫ w, D.regret c w false ∂π := by
  rw [← P.binary_advantage (D.bounded c)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have ha := BoundedReport.of_continuous D.safe_continuous
  have hb := BoundedReport.of_continuous D.costly_continuous
  rw [advantage, mul_left_comm (P.average π y) c, ← P.predictiveMoment_eq hb]
  congr 1
  simp only [predictiveMoment]
  rw [← integral_const_mul, ← integral_sub (P.predictiveMoment_integrable ha y)
    ((P.predictiveMoment_integrable hb y).const_mul _),
    ← integral_sub (P.predictiveMoment_integrable ((D.bounded c).report false) y)
      (P.predictiveMoment_integrable ((D.bounded c).report true) y)]
  apply integral_congr_ae
  filter_upwards with w
  rw [← mul_assoc, ← sub_mul, ← sub_mul, D.regret_gap]

end PricedChoice

end Rati.SLT.LawFamily
