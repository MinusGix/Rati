/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriorEntropyRate
import RatiSLT.LogRateArithmetic

/-! # Absolute regret under a mismatched prior

Multiplication by the Fisher unit restores the half-power
rate. The second order correction has two parts. One comes
from relative regret and the other from the changing mass
of the slab under the evaluation prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem WindowOdds.inverse_slab (hq : WindowOdds S Q z) (hs : Pooled S 1) :
    Tendsto (fun n => log (1 + atomOdds (Q n)) / √(log (S.exposure n))) atTop (𝓝 (max z 0)) := by
  have ht := window_root_log.comp hs.exposure
  rw [max_comm]
  exact log_rate_add ht (.of_forall fun _ => zero_lt_one)
    (hq.interior.mono fun _ hn => atomOdds_pos hn) (tendsto_const_nhds.div_atTop ht) hq.limit

theorem fisherUnit_design (hq : q.val < 1) (hn : 0 < S.exposure n) :
    fisherUnit S q n c = 2 / ((1 + atomOdds q) *
      designFactor (S.exposure n) (S.contaminationFisher n) c * √(S.exposure n)) := by
  have hv := sub_pos.mpr hq
  have he : 1 + atomOdds q = 1 / (1 - q.val) := by unfold atomOdds; field_simp; ring
  rw [he, fisherUnit, designFactor]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have hh := (sqrt_pos.mpr hn).ne'
  field_simp

theorem AtOffset.unit_log (h : AtOffset S C u) (hq : WindowOdds S Q z) :
    Tendsto (fun n => (log (fisherUnit S (Q n) n (C n)) + log (S.exposure n) / 2) /
      √(log (S.exposure n))) atTop (𝓝 (-max z 0)) := by
  obtain ⟨a, ha, b, hb, he⟩ := h.window.factors h.bounded h.pooled
  have ht := window_root_log.comp h.pooled.exposure
  have hl := log_factor ht ha hb (x := fun n =>
    designFactor (S.exposure n) (S.contaminationFisher n) (C n)) (he.mono fun _ hn => hn.1)
  have hx := ((tendsto_const_nhds (x := log 2)).div_atTop ht).sub
    ((hq.inverse_slab h.pooled).add hl)
  rw [add_zero, zero_sub] at hx
  refine hx.congr' ?_
  filter_upwards [hq.interior, h.pooled.exposure.eventually (eventually_gt_atTop 1), he]
    with n hn hh hd
  have hs := zero_lt_one.trans hh
  have hu := (mul_pos ha (sqrt_pos.mpr (log_pos hh))).trans_le hd.1.1
  have hg := add_pos_of_pos_of_nonneg zero_lt_one (atomOdds_nonneg (Q n))
  simp only [Function.comp_apply]
  rw [fisherUnit_design hn.2 hs, log_div (by norm_num) (by positivity),
    log_mul (mul_pos hg hu).ne' (by positivity), log_mul hg.ne' hu.ne', log_sqrt hs.le]
  ring

theorem AtOffset.absolute_mismatch (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : WindowOdds S Q z) :
    Tendsto (fun n => (log (predictionRisk S (switchPrior Q n) C (mixedPosterior S P C) n) +
      log (S.exposure n) / 2) / √(log (S.exposure n))) atTop
        (𝓝 (max (z - v) 0 - max z 0)) := by
  have ht := h.mismatch_limit hq (.of_limit (h.effective_slab hp))
    (h.effective_confidence hp) (hp.floor h.pooled)
  rw [sub_eq_add_neg (max _ _)]
  refine (ht.add (h.unit_log hq)).congr' ?_
  filter_upwards [h.positive hq (mixedPosterior S P C), h.price, hq.interior,
    h.pooled.exposure.eventually (eventually_gt_atTop 0)] with n he hc hn hh
  have hu := fisherUnit_pos hn.2 hh hc
  rw [scaledPolicy] at he
  have hr := (lt_div_iff₀ hu).mp ((half_pos one_pos).trans he)
  rw [zero_mul] at hr
  rw [scaledPolicy, log_div hr.ne' hu.ne', switchPrior]
  ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
