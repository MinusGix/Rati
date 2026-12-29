/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.WindowAbove

/-! # At, below and above the threshold

The Fisher information in the direction of contamination
locates a sharp transition for all bounded designs.
A factor exactly one costs no extra logarithm.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}

theorem critical_lower (hb : 1 < S.exposure n) (ha : a ^ 2 * S.exposure n ≤
    S.contaminationFisher n) : a * windowScale (S.exposure n) ≤ criticalSwitch S n := by
  have ht := zero_lt_one.trans hb
  rw [criticalSwitch, centerPrice, windowScale, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_sqrt_of_sq_le ?_) (sqrt_nonneg _)
  rwa [mul_pow, sq_sqrt ht.le]

theorem critical_upper (hb : 1 < S.exposure n) (ha : S.contaminationFisher n ≤
    a * S.exposure n) : criticalSwitch S n ≤ √a * windowScale (S.exposure n) := by
  rw [criticalSwitch, centerPrice, windowScale, ← mul_div_assoc,
    ← sqrt_mul' _ (zero_lt_one.trans hb).le]
  exact div_le_div_of_nonneg_right (sqrt_le_sqrt ha) (sqrt_nonneg _)

theorem critical_window (hi : BoundedInfo S) (hs : Pooled S 1) :
    InWindow S (criticalSwitch S) := by
  obtain ⟨L, hl, hu⟩ := contamination_info hi
  refine ⟨2, zero_lt_two, √L, sqrt_pos.mpr hl, ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  exact ⟨critical_lower hn (by norm_num; exact S.fisher_lower n), critical_upper hn (hu n)⟩

theorem InWindow.mul (h : InWindow S C) (hb : 0 < b) : InWindow S (fun n => b * C n) := by
  obtain ⟨a, ha, r, hr, he⟩ := h
  refine ⟨b * a, by positivity, b * r, by positivity, ?_⟩
  filter_upwards [he] with n hn
  rw [mul_assoc, mul_assoc b r]
  exact ⟨mul_le_mul_of_nonneg_left hn.1 hb.le, mul_le_mul_of_nonneg_left hn.2 hb.le⟩

theorem critical_interior (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hp' : p.val < 1) (hb : b ∈ Ioc (0 : ℝ) 1) :
    bestRisk S (equalMeanPrior p uniformWeight 0) (fun n => b * criticalSwitch S n)
      =Θ[atTop] fun n => windowRate (S.exposure n) := by
  refine ((critical_window hi hs).mul hb.1).below hi hs hp hp' ?_
  exact .of_forall fun n => mul_le_of_le_one_left
    (by unfold criticalSwitch centerPrice; positivity) hb.2

theorem critical_exterior (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hp' : p.val < 1) (hb : 1 < b) :
    bestRisk S (equalMeanPrior p uniformWeight 0) (fun n => b * criticalSwitch S n)
      =Θ[atTop] fun n => √(log (S.exposure n)) / √(S.exposure n) := by
  have hb' := zero_lt_one.trans hb
  refine ((critical_window hi hs).mul hb').above hi hs hp hp' (inv_lt_one_of_one_lt₀ hb) ?_
  exact .of_forall fun n => (inv_mul_cancel_left₀ hb'.ne' _).symm.le

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
