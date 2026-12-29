/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MovingDivergence
import RatiSLTExamples.OddsPrior

/-! # Choose the prior by its information budget

An odds adjustment realizes the prescribed log penalty
exactly. It depends only on the announced price, exposure
and exponent, and can be made before observing the data.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {B c d : ℝ}

def tunedOdds (B c d : ℝ) := stakeOdds B c (B ^ d - 1)

def tunedMass (B c d : ℝ) := stakeMass B c (B ^ d - 1)

theorem tunedMass_lt (B c d : ℝ) : (tunedMass B c d).val < 1 :=
  stakeMass_lt _ _ _

theorem tuned_odds (hb : 1 < B) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (tunedMass B c d).val / switchUnit (tunedMass B c d) B c = B ^ d - 1 :=
  stakeMass_ratio (zero_lt_one.trans hb) hc (sub_nonneg.mpr (one_le_rpow hb.le hd))

theorem tuned_log (hb : 1 < B) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    switchLog (tunedMass B c d) B c = d * log B := by
  rw [switchLog, tuned_odds hb hc hd, add_sub_cancel, log_rpow (zero_lt_one.trans hb)]

theorem log_below_root (hs : Pooled S 1) (d : ℝ) :
    ∀ᶠ n in atTop, d * log (S.exposure n) ≤ √(S.exposure n) := by
  have he := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  have h := (he.tendsto_div_nhds_zero.comp hs.exposure).const_mul d
  rw [mul_zero] at h
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0),
    h.eventually (ge_mem_nhds zero_lt_one)] with n hn he
  simp only [Function.comp_apply, ← mul_div_assoc, ← sqrt_eq_rpow] at he
  exact (div_le_one (sqrt_pos_of_pos hn)).mp he

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
