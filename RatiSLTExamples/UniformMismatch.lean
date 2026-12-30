/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MaximumPriorRisk

/-! # Sharp absolute regret across the entire family of evaluation priors

Every posterior with a finite effective displacement has
a uniform half-power exponent, even when its relative regret
under a particular prior is unbounded. The loss here is
averaged over the slab, as opposed to maximized over populations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.maximum_prior_log (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    Tendsto (fun n => (log (maximumPriorRisk S C (mixedPosterior S P C) n) +
      log (S.exposure n) / 2) / √(log (S.exposure n))) atTop (𝓝 (max (-v) 0)) := by
  let f := mixedPosterior S P C
  have hq := windowAtom_odds h.pooled 0
  have ht := h.absolute_mismatch hp hq
  rw [zero_sub, max_self, sub_zero] at ht
  have hh := ((tendsto_const_nhds (x := log 2)).div_atTop
    (window_root_log.comp h.pooled.exposure)).add ht
  rw [zero_add] at hh
  have he := h.priorRisk_half_pos f
  refine ht.squeeze' hh ?_ ?_
  · filter_upwards [he] with n hn
    exact div_le_div_of_nonneg_right (add_le_add (log_le_log hn
      (priorRisk_le_maximum S C f n (windowAtom S 0 n))) le_rfl) (sqrt_nonneg _)
  filter_upwards [he] with n hn
  simp only [Function.comp_apply, ← add_div, ← add_assoc]
  change 0 < predictionRisk S (switchPrior (windowAtom S 0) n) C (mixedPosterior S P C) n at hn
  rw [← log_mul (show (2 : ℝ) ≠ 0 by norm_num) hn.ne']
  exact div_le_div_of_nonneg_right (add_le_add (log_le_log
    (hn.trans_le (priorRisk_le_maximum S C f n (windowAtom S 0 n))) (maximumPriorRisk_half S C f n))
      le_rfl)
      (sqrt_nonneg _)


theorem AtOffset.maximum_prior_power (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    PowerDecay S.exposure (maximumPriorRisk S C (mixedPosterior S P C)) (1 / 2) :=
  half_power_decay h.pooled.exposure ((h.priorRisk_half_pos _).mono fun _ hn =>
    hn.trans_le (priorRisk_le_maximum _ _ _ _ _)) (h.maximum_prior_log hp)

theorem AtOffset.maximum_prior_zero (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    Tendsto (maximumPriorRisk S C (mixedPosterior S P C)) atTop (𝓝 0) := by
  simpa using h.maximum_prior_power hp 0 (by norm_num)

theorem AtOffset.any_evaluation (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (Q : ℕ → unitInterval) :
    Tendsto (fun n => priorRisk S C (mixedPosterior S P C) n (Q n)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => priorRisk_nonneg _ _ _ _ _) (fun _ => priorRisk_le_maximum _ _ _ _ _)
    (h.maximum_prior_zero hp)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
