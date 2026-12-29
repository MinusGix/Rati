/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchUnits

/-! # Invert a finite endpoint stake

For any positive exposure, the normalized stake can be
chosen directly. The construction also gives a valid prior
at zero exposure, where there is no normalization.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {B c r U : ℝ}

def stakeOdds (B c r : ℝ) := max ((1 + c) * r / B) 0

def stakeMass (B c r : ℝ) : unitInterval :=
  let z := stakeOdds B c r
  have hz : 0 ≤ z := le_max_right _ _
  ⟨z / (1 + z), div_nonneg hz (by positivity), (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left zero_le_one)⟩

theorem stakeMass_lt (B c r : ℝ) : (stakeMass B c r).val < 1 := by
  have hz : 0 ≤ stakeOdds B c r := le_max_right _ _
  exact (div_lt_one (show 0 < 1 + stakeOdds B c r by positivity)).mpr (by linarith)

theorem stakeMass_ratio (hb : 0 < B) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (stakeMass B c r).val / switchUnit (stakeMass B c r) B c = r := by
  let z := (1 + c) * r / B
  have hz : 0 ≤ z := by unfold z; positivity
  have he : (stakeMass B c r).val = z / (1 + z) := by
    simp only [stakeMass, stakeOdds, max_eq_left hz, z]
  rw [switchUnit, he, show 1 - z / (1 + z) = 1 / (1 + z) by field_simp; ring]
  field_simp
  unfold z
  field_simp

theorem stakeMass_log (hb : 0 < B) (hc : 0 ≤ c) (hu : 0 ≤ U) :
    switchLog (stakeMass B c (exp U - 1)) B c = U := by
  rw [switchLog, stakeMass_ratio hb hc (sub_nonneg.mpr (one_le_exp_iff.mpr hu)),
    add_sub_cancel, log_exp]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
