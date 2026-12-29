/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ConditionalPrediction

/-! # Pointwise bounds in threshold units

A prediction opposite the effective decision pays the
distance to its cutoff. Excess conditional regret above
this error is at most the displacement times the
probability of predicting high.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}
variable {K d q : ℝ}
variable {v : unitInterval} {Vn : ℕ → unitInterval}

theorem prediction_sum (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) (v : unitInterval) :
    predictHigh S p n c v + predictLow S p n c v = 1 := accept_add_miss _ _

theorem effectiveLocation_one (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    1 ≤ effectiveLocation S p n c := by
  have h : (1 + c) * switchPoint c = 1 := mul_inv_cancel₀ (by positivity)
  exact h.ge.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

theorem left_action_error (hi : BoundedInfo S) (hp : p.val < 1)
    (hn : 0 < S.exposure n) (hc : 2 ≤ c) (v : unitInterval) :
    4 * (effectiveLocation S p n c - location c v) * predictLow S p n c v ≤
      scaledError S p n c := by
  have h := zero_le_two.trans hc
  have hm : 0 ≤ predictLow S p n c v := miss_nonneg _ _
  unfold scaledError actionError
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (posterior_pointwise hi hp hn hc v)
    (by positivity))
  unfold effectiveLocation location
  rw [← mul_sub]
  rcases le_total v.val (effectiveSwitch S p n c) with he|he
  · rw [cutRisk_miss_left _ _ _ he]
    unfold predictLow
    exact le_of_eq (by ring)
  refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ hm)
    (mul_nonneg (by positivity) (cutRisk_nonneg _ _ _ _))
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))

theorem right_action_error (hi : BoundedInfo S) (hp : p.val < 1)
    (hn : 0 < S.exposure n) (hc : 2 ≤ c) (v : unitInterval) :
    4 * (location c v - effectiveLocation S p n c) * predictHigh S p n c v ≤
      scaledError S p n c := by
  have h := zero_le_two.trans hc
  have hm : 0 ≤ predictHigh S p n c v := accept_nonneg _ _
  unfold scaledError actionError
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (posterior_pointwise hi hp hn hc v)
    (by positivity))
  unfold effectiveLocation location
  rw [← mul_sub]
  rcases le_total (effectiveSwitch S p n c) v.val with he|he
  · rw [cutRisk_accept _ _ _ he]
    unfold predictHigh
    exact le_of_eq (by ring)
  refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ hm)
    (mul_nonneg (by positivity) (cutRisk_nonneg _ _ _ _))
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr he))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
