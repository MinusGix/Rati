/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchRisk
import RatiSLT.ThresholdShift

/-! # Cost of always taking the safe action

The triangle of residual regret has base 1/(1+C) and height
four. The atom at the left endpoint incurs the full height.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {c : ℝ}

theorem switch_safe (S : Schedule) (n : ℕ) (p : unitInterval) (hc : 0 ≤ c) :
    (S.pooledFamily n).policyRisk (equalMeanPrior p uniformWeight 0 : Measure Population)
        (prediction.regret c) (fun _ => false) =
      4 * p.val + 2 * (1 - p.val) * switchPoint c := by
  rw [switch_policy S n p hc]
  have he (x : unitInterval) :
      cutRisk (contaminationLaw S n) (fun _ => false) (switchPoint c) x =
        max (switchPoint c - x.val) 0 := by
    simp [cutRisk, cutLoss, ProbDist.expect_const]
  simp_rw [he]
  rw [integral_ramp (switch_mem hc), show (0 : unitInterval).val = 0 from rfl,
    sub_zero, max_eq_left (switch_mem hc).1]
  unfold switchPoint
  field_simp
  ring

theorem switch_blind (S : Schedule) (n : ℕ) (p : unitInterval) (hc : 0 ≤ c) :
    switchRisk S p n c ≤ 4 * p.val + 2 * (1 - p.val) * switchPoint c :=
  ((S.pooledFamily n).optimalRisk_le (prediction.bounded c) _).trans_eq (switch_safe S n p hc)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
