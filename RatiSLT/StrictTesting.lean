/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeedbackLabels
import Rati.Learning.InverseResponse

/-! # Strict improvement in binary testing

For equal prior weights the infinite-record error is strictly
below one half exactly when some reachable prediction differs.
Every finite history is reachable under finite half log odds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Channel.TwoState
open scoped ENNReal Topology

variable {H J : ProbePlan} {u v : ℝ}

theorem actionLaw_eq_logits :
    H.actionLaw u = J.actionLaw v ↔ ∀ n a, H.pick n a * u = J.pick n a * v := by
  rw [actionLaw_eq_iff]
  constructor
  · intro h n a
    have he : choice (H.pick n a * u) = choice (J.pick n a * v) := by
      ext b
      have ht := congrArg (fun p : ProbDist (Row (n + 1)) ℝ => p (follow a b)) (h (n + 1))
      rw [law_follow, law_follow, h n] at ht
      exact mul_left_cancel₀ (J.law_pos v a).ne' ht
    have hm := congrArg (fun p : ProbDist Bool ℝ => p.expect sign) he
    simpa only [expect_sign, Real.artanh_tanh] using congrArg Real.artanh hm
  intro h n
  ext a
  simp only [law_apply, likelihood, probes, h]

theorem fair_residual_eq :
    H.residualRisk u J v (1 / 2) = 1 / 2 ↔ H.actionLaw u = J.actionLaw v := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rw [actionLaw_eq_iff]
  constructor
  · intro he n
    have h := residualRisk_le H u J v ht n
    rw [he, fair_risk] at h
    change 1 / 2 ≤ (1 - tvDist (H.law u n) (J.law v n)) / 2 at h
    exact (tvDist_eq_zero_iff _ _).mp ((by linarith only [h] : tvDist (H.law u n)
      (J.law v n) ≤ 0).antisymm (tvDist_nonneg _ _))
  intro he
  have h := pair_risk_limit H u J v ht
  simp only [fair_risk, pairChannel, Bool.false_eq_true, ↓reduceIte, he, Rati.Learning.tvDist_self,
    sub_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem fair_residual_interior :
    H.residualRisk u J v (1 / 2) ∈ Ioo (0 : ℝ) (1 / 2) ↔
      ¬ H.actionLaw u ⟂ₘ J.actionLaw v ∧ H.actionLaw u ≠ J.actionLaw v := by
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨h₁, h₂⟩ := (residualRisk_profile H u J v).bounds _ ht
  have hh := h₂.trans (min_le_left _ _)
  rw [mem_Ioo, h₁.lt_iff_ne, hh.lt_iff_ne, ne_comm (a := (0 : ℝ)),
    Ne, Ne, residualRisk_zero_iff (by norm_num), fair_residual_eq]

end Rati.SLT.DiscountProbe.ProbePlan
