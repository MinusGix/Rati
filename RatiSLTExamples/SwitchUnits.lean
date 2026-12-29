/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchTradeoff
import RatiSLTExamples.SwitchSlab
import RatiSLT.SwitchCeiling

/-! # Measure the switch in units of statistical resolution

The weight of one squared resolution in the slab is the unit
of regret. The two constant actions give ceilings in these units.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {n : ℕ} {p : unitInterval} {a c : ℝ}

def switchUnit (p : unitInterval) (B c : ℝ) := (1 - p.val) * (1 + c) / B

def switchDistance (B c : ℝ) := B * switchPoint c ^ 2

def switchLog (p : unitInterval) (B c : ℝ) := log (1 + p.val / switchUnit p B c)

def switchEnvelope (p : unitInterval) (B c k : ℝ) :=
  switchUnit p B c * Switch.envelope B (switchDistance B c) (switchLog p B c) k

theorem switchUnit_nonneg (p : unitInterval) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    0 ≤ switchUnit p a c :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) (by positivity)) ha

theorem switchLog_nonneg (p : unitInterval) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    0 ≤ switchLog p a c :=
  log_nonneg (le_add_of_nonneg_right (div_nonneg p.property.1 (switchUnit_nonneg p ha hc)))

theorem switchLog_eq (hp : p.val < 1) (ha : 0 < a) (hc : 0 ≤ c) :
    p.val = switchUnit p a c * (exp (switchLog p a c) - 1) := by
  have hs : 0 < switchUnit p a c :=
    div_pos (mul_pos (sub_pos.mpr hp) (by positivity)) ha
  have h := p.property.1
  rw [switchLog, exp_log (by positivity), add_sub_cancel_left, mul_div_cancel₀ _ hs.ne']

theorem switchUnit_distance (p : unitInterval) (ha : 0 < a) (hc : 0 ≤ c) :
    switchUnit p a c * switchDistance a c = (1 - p.val) * switchPoint c := by
  unfold switchUnit switchDistance switchPoint
  field_simp

theorem switchUnit_min (p : unitInterval) (ha : 0 < a) (hc : 0 ≤ c) :
    switchUnit p a c * min (switchDistance a c) 1 = (1 - p.val) * switchScale a c := by
  rw [mul_min_of_nonneg _ _ (switchUnit_nonneg p ha.le hc), switchUnit_distance p ha hc,
    mul_one, switchScale, mul_min_of_nonneg _ _ (sub_nonneg.mpr p.property.2),
    switchUnit, mul_div_assoc]

theorem switch_fixed (p : unitInterval) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    switchRisk S p n c ≤ 4 * p.val + 2 * switchUnit p (S.exposure n) c *
      switchDistance (S.exposure n) c ∧
    switchRisk S p n c ≤ 4 * switchUnit p (S.exposure n) c * S.exposure n := by
  constructor
  · rw [mul_assoc, switchUnit_distance p hn hc, ← mul_assoc]
    exact switch_blind S n p hc
  refine ((S.pooledFamily n).optimalRisk_le (prediction.bounded c) (fun _ => true)).trans ?_
  let r := cutRisk (contaminationLaw S n) (fun _ => true) (switchPoint c)
  have he (x) : r x = max (x.val - switchPoint c) 0 := by
    simp [r, cutRisk, cutLoss, ProbDist.expect_const]
  have hz : r 0 = 0 := by
    rw [he, show (0 : unitInterval).val = 0 from rfl,
      max_eq_right (sub_nonpos.mpr (switch_mem hc).1)]
  have hi : Integrable r volume := (cutRisk_continuous (continuous_contaminationLaw S n) _ _)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh : (∫ x, r x) ≤ 1 := by
    refine le_trans (integral_mono hi (integrable_const (1 : ℝ)) ?_) (by simp)
    intro x
    rw [he]
    exact max_le ((sub_le_self _ (switch_mem hc).1).trans x.property.2) zero_le_one
  unfold r at hz
  rw [switch_policy S n p hc (fun _ => true), hz, mul_zero, zero_add, mul_assoc 4
    (switchUnit _ _ _), switchUnit, div_mul_cancel₀ _ hn.ne']
  have hp := sub_nonneg.mpr p.property.2
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp hh)
    (by positivity : 0 ≤ 4 * (1 + c))) ?_
  exact le_of_eq (by ring)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
