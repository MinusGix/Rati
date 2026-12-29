/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AlarmRemainder

/-! # Endpoint protection from the continuous prior alone

Any nonnegative atom gives at least the correction −u.
With no atom, the posterior is exactly on this boundary.
It attains the best protection compatible with the optimal
leading risk for the uniform prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.any_prior_confidence (h : AtOffset S C u) (P : ℕ → unitInterval) :
    AlarmConfidence S (mixedPosterior S P C) (-u) := by
  intro s hs
  obtain ⟨K, hk, he⟩ := posterior_alarm_bound h.bounded
  obtain ⟨_, hd⟩ := h.window.distance_range h.bounded h.pooled
  have ht := (h.evidence_decay hs 14).add (h.window.moment_decay h.bounded h.pooled hk.le s)
  rw [zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (exp_pos _).le
    (lowProbability_mem _ _ _).1) ?_ ht
  filter_upwards [hd, (h.window.grows h.pooled).eventually (eventually_ge_atTop 2),
    h.pooled.exposure.eventually (eventually_gt_atTop 0)] with n hn hc hb
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (he n hb C hc hn.1 P) (exp_pos _).le

theorem AtOffset.uniform_budget (h : AtOffset S C u) :
    LossBudget (fun n => scaledPolicy S C (mixedPosterior S (fun _ => 0) C) n 0)
      (windowPenalty (u + -u)) := by
  simpa [windowPenalty] using LossBudget.of_limit h.posterior_slab

theorem AtOffset.uniform_alarm (h : AtOffset S C u) :
    Tendsto (fun n => (log (lowProbability S (mixedPosterior S (fun _ => 0) C) n 0) +
      log (S.exposure n) / 2) / √(log (S.exposure n))) atTop (𝓝 u) := by
  simpa only [neg_neg] using
    h.alarm_slope h.uniform_budget (h.any_prior_confidence _) (by simp)

theorem AtOffset.uniform_mismatch (h : AtOffset S C u) (hq : WindowOdds S Q z) :
    Tendsto (fun n => log (relativeRegret S C (mixedPosterior S (fun _ => 0) C) Q n) /
      √(log (S.exposure n))) atTop (𝓝 (max (z + u) 0)) := by
  simpa only [sub_neg_eq_add] using h.relative_log hq
    (h.mismatch_limit hq h.uniform_budget (h.any_prior_confidence _) (by simp))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
