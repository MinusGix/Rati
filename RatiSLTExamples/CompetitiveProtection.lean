/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.IntervalEqualizer

/-! # What bounded relative loss at a single prior forces

Even a very large finite competitive ratio at the upper
endpoint forces the full cost of protecting that endpoint
on the continuous part of every lighter prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
open DecisionInterval
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {R : ℕ → unitInterval}

theorem AtOffset.scaled_bound (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (hf : ∀ᶠ n in atTop, relativeRegret S C f Q n ≤ K) :
    ∃ k : ℝ, ∀ᶠ n in atTop, scaledPolicy S C f n (Q n) ≤ k := by
  refine ⟨K * windowPenalty (u + z) + 1, ?_⟩
  filter_upwards [h.relative_eq hq.interior f, h.effective_positive hq (mixedPosterior S Q C),
    hf, ((h.effective_regret hq).const_mul K).eventually_lt_const (lt_add_one _)]
    with n he hp hn ht
  rw [he, div_le_iff₀ hp] at hn
  exact hn.trans ht.le

theorem AtOffset.competitive_slab (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (hf : ∀ᶠ n in atTop, relativeRegret S C f Q n ≤ K) (hr : r < windowPenalty (u + z)) :
    ∀ᶠ n in atTop, r < scaledPolicy S C f n 0 := by
  rcases (hq.floor h.pooled).eq_or_lt with he|he
  · rw [← he, windowPenalty, max_self, zero_pow (by decide : 2 ≠ 0), add_zero] at hr
    filter_upwards [h.posterior_slab.eventually_const_lt hr, h.price,
      h.pooled.exposure.eventually (eventually_gt_atTop 0)] with n hn hc hb
    rw [scaledPolicy_posterior S C (fun _ => 0) n] at hn
    exact hn.trans_le (scaledPolicy_lower (p := 0) zero_lt_one hb hc f)
  obtain ⟨k, hk⟩ := h.scaled_bound hq hf
  refine h.slab_floor (v := z) ((h.weight hq).force_decay h.pooled.exposure
    (.of_forall fun n => (lowProbability_mem f n 0).1) (k := k) ?_) hr
  filter_upwards [hk, hq.eventual h.pooled (by linarith), h.affine f, hq.interior,
    h.slab_positive f] with n hn ht ha hh hp
  rw [ha _ hh] at hn
  rw [alarmWeight_cost, ← ht]
  linarith only [hn, hp]

theorem AtOffset.competitive_floor (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (hf : ∀ᶠ n in atTop, relativeRegret S C f Q n ≤ K)
    (hr : r < windowPenalty (u + z) / windowPenalty (u + v)) :
    ∀ᶠ n in atTop, r < relativeRegret S C f P n := by
  obtain ⟨s, hs, hs'⟩ := exists_between ((lt_div_iff₀ (windowPenalty_pos _)).mp hr)
  filter_upwards [h.relative_eq hp.interior f, h.effective_positive hp (mixedPosterior S P C),
    h.effective_bounds hp f, h.competitive_slab hq hf hs',
    ((h.effective_regret hp).const_mul r).eventually_lt_const hs] with n he ha hb hc hd
  rw [he, lt_div_iff₀ ha]
  exact (hd.trans hc).trans_le hb.1

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
