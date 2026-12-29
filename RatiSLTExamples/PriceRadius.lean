/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchInformation
import RatiSLTExamples.SwitchUnits
import RatiSLT.RadiusUpper

/-! # The price-dependent information radius

The radius is computed from the observation laws, prior odds
and price. Its difference from the oracle's decision switch
sets the additional Bayes regret.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {n : ℕ} {p : unitInterval} {c : ℝ}

def priceRadius (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  Switch.radius (contaminationLaw S n) (switchLog p (S.exposure n) c)

def priceProfile (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  switchUnit p (S.exposure n) c *
    Switch.profile (S.exposure n) (switchPoint c) (priceRadius S p n c).val

theorem priceProfile_nonneg (p : unitInterval) (hn : 0 ≤ S.exposure n) (hc : 0 ≤ c) :
    0 ≤ priceProfile S p n c :=
  mul_nonneg (switchUnit_nonneg p hn hc) (Switch.profile_nonneg hn _ _)

theorem switch_third (hc : 2 ≤ c) : switchPoint c ≤ 1 / 3 := by
  rw [switchPoint, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem priceRadius_spec (hi : BoundedInfo S) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    AtRadius (contaminationLaw S n) (switchLog p (S.exposure n) c) (priceRadius S p n c) := by
  obtain ⟨_, _, _, _, h⟩ := contamination_geometry hi
  exact (h n).radius_spec (switchLog_nonneg _ (S.exposure_nonneg n) hc)

theorem priceRadius_le_switch (hi : BoundedInfo S) (p : unitInterval)
    (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    (priceRadius S p n c).val ≤ switchPoint c ↔
      switchLog p (S.exposure n) c ≤ Switch.divergence (contaminationLaw S n)
        ⟨switchPoint c, switch_mem (zero_le_two.trans hc)⟩ := by
  obtain ⟨_, hk, _, _, h⟩ := contamination_geometry hi
  exact (h n).radius_comparison (y := ⟨switchPoint c, switch_mem (zero_le_two.trans hc)⟩)
    hn hk (switchLog_nonneg _ hn.le (zero_le_two.trans hc))
    ((switch_third hc).trans_lt (by norm_num : (1 : ℝ) / 3 < 1 / 2))

theorem price_policy_at {B : ℝ} (hp : p.val < 1) (hn : 0 < B) (hc : 0 ≤ c)
    (f : S.Retained n → Bool) :
    (S.pooledFamily n).policyRisk (equalMeanPrior p uniformWeight 0 : Measure Population)
        (prediction.regret c) f =
      4 * switchUnit p B c * Switch.loss (contaminationLaw S n) f
        B (switchLog p B c) (switchPoint c) := by
  rw [switch_policy S n p hc f, cutRisk_miss_zero _ _ (switch_mem hc).1, Switch.loss,
    mul_add (4 * switchUnit _ _ _), ← mul_assoc (4 * switchUnit _ _ _) (exp _ - 1), mul_assoc 4
    (switchUnit _ _ _) (exp _ - 1), ← switchLog_eq hp hn hc]
  unfold switchPoint switchUnit
  field_simp

theorem price_policy (hp : p.val < 1) (hn : 0 < S.exposure n) (hc : 0 ≤ c)
    (f : S.Retained n → Bool) :
    (S.pooledFamily n).policyRisk (equalMeanPrior p uniformWeight 0 : Measure Population)
        (prediction.regret c) f =
      4 * switchUnit p (S.exposure n) c * Switch.loss (contaminationLaw S n) f
        (S.exposure n) (switchLog p (S.exposure n) c) (switchPoint c) :=
  price_policy_at hp hn hc f

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
