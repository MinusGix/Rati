/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EffectiveRisk

/-! # Exact mismatch laws for the genuine posterior

Use effective displacements for both priors, even with zeros.
The posterior has an exact log false-alarm correction and an
exact log relative regret. A strict decrease of displacement
from training to evaluation gives the limiting ratio itself.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.posterior_alarm (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    Tendsto (fun n => (log (lowProbability S (mixedPosterior S P C) n 0) +
      log (S.exposure n) / 2) / √(log (S.exposure n))) atTop (𝓝 (-v)) :=
  h.alarm_slope (.of_limit (h.effective_slab hp)) (h.effective_confidence hp) (hp.floor h.pooled)

theorem AtOffset.posterior_mismatch (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) :
    Tendsto (fun n => log (relativeRegret S C (mixedPosterior S P C) Q n) /
      √(log (S.exposure n))) atTop (𝓝 (max (z - v) 0)) := by
  have hv := hp.floor h.pooled
  have hb := h.effective_slab hp
  have he := h.mismatch_limit hq (.of_limit hb) (h.effective_confidence hp) hv
  apply h.effective_log hq
  rcases lt_or_ge v z with hz|hz
  · refine he.congr' ?_
    filter_upwards [hq.eventual h.pooled (by linarith)] with n hn
    rw [hn]
  rw [max_eq_right (sub_nonpos.mpr hz)] at he ⊢
  have hl := (hb.log (windowPenalty_pos _).ne').div_atTop (window_root_log.comp h.pooled.exposure)
  let f := mixedPosterior S P C
  have hh := h.effective_bounds hq f
  refine hl.squeeze' he ?_ ?_
  · filter_upwards [hh, h.slab_positive f] with n hn ht
    exact div_le_div_of_nonneg_right (log_le_log ((half_pos one_pos).trans ht) hn.1)
      (sqrt_nonneg _)
  filter_upwards [hh, h.effective_positive hq f] with n hn ht
  exact div_le_div_of_nonneg_right (log_le_log ht hn.2) (sqrt_nonneg _)

theorem AtOffset.posterior_overweight (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (hz : z < v) :
    Tendsto (relativeRegret S C (mixedPosterior S P C) Q) atTop
      (𝓝 (windowPenalty (u + v) / windowPenalty (u + z))) := by
  let f := mixedPosterior S P C
  have ha := h.effective_slab hp
  have he := ha.add (h.light hq (h.effective_confidence hp) hz)
  rw [add_zero] at he
  have ht : Tendsto (fun n => scaledPolicy S C f n (effectiveMass S Q u n))
      atTop (𝓝 (windowPenalty (u + v))) := by
    refine he.congr' ?_
    filter_upwards [h.affine f, WindowOdds.interior hq] with n hn hh using (hn _ hh.2).symm
  have hh := h.effective_bounds hq f
  exact h.effective_limit hq (ha.squeeze' ht (hh.mono fun _ hn => hn.1) (hh.mono fun _ hn => hn.2))

theorem AtOffset.posterior_underweight (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (hz : v < z) :
    Tendsto (relativeRegret S C (mixedPosterior S P C) Q) atTop atTop := by
  have hh := h.posterior_mismatch hp hq
  have ht := hh.pos_mul_atTop (lt_max_of_lt_left (sub_pos.mpr hz))
    (window_root_log.comp h.pooled.exposure)
  refine (tendsto_exp_atTop.comp ht).congr' ?_
  filter_upwards [h.pooled.exposure.eventually (eventually_gt_atTop 1),
    h.relative_eq hq.interior (mixedPosterior S P C),
    h.effective_positive hq (mixedPosterior S P C),
    h.effective_positive hq (mixedPosterior S Q C)] with n hn he hx hy
  simp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ (sqrt_pos.mpr (log_pos hn)).ne', he, exp_log (div_pos hx hy)]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
