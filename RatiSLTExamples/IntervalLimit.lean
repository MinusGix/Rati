/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CompetitiveProtection

/-! # The exact price of uncertainty about a spike

The best possible worst ratio converges to the ratio
of the endpoint penalties. One deterministic rule, the
ordinary posterior at the upper endpoint, attains this
limit for all lower endpoints simultaneously.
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

theorem AtOffset.interval_limit (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) :
    Tendsto (intervalValue S C P Q) atTop
      (𝓝 (windowPenalty (u + z) / windowPenalty (u + v))) := by
  have hu := h.upper_prior hp hq he
  have hl := h.interval_lower hp hq he (mixedPosterior S Q C)
  obtain ⟨f, hf⟩ := h.equalizer hp hq he
  have hb : ∀ᶠ n in atTop, relativeRegret S C f Q n ≤
      windowPenalty (u + z) / windowPenalty (u + v) + 1 := by
    filter_upwards [hf, hl, hu.eventually_lt_const (lt_add_one _)] with n hn h₁ h₂
    exact hn.2.trans_le (h₁.trans h₂.le)
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
  · filter_upwards [hf, h.competitive_floor hp hq hb hr] with n hn ht
    exact ht.trans_eq hn.1
  filter_upwards [hl, hu.eventually_lt_const hr] with n hn ht
  exact hn.trans_lt ht

def IntervalBudget (S : Schedule) (C : ℕ → ℝ) (f : Predictor S)
    (P Q : ℕ → unitInterval) (r : ℝ) : Prop :=
  ∀ t > r, ∀ᶠ n in atTop, ∀ x ∈ Icc (P n) (Q n),
    priorRisk S C f n x / switchRisk S x n (C n) ≤ t

theorem AtOffset.interval_budget (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) (f : Predictor S) :
    IntervalBudget S C f P Q r ↔ LossBudget (intervalRegret S C f P Q) r := by
  constructor
  · intro hf t ht
    filter_upwards [he, hf t ht] with n hn hx
    exact max_le (hx _ (left_mem_Icc.mpr hn)) (hx _ (right_mem_Icc.mpr hn))
  intro hf t ht
  filter_upwards [h.interval_upper hp hq f, hf t ht] with n hx hn
  exact fun x hh => (hx x hh).trans hn

theorem AtOffset.interval_iff (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) :
    (∃ f : Predictor S, IntervalBudget S C f P Q r) ↔
      windowPenalty (u + z) / windowPenalty (u + v) ≤ r := by
  constructor
  · rintro ⟨f, hf⟩
    exact ((h.interval_budget hp hq he f).mp hf).no_larger (h.interval_limit hp hq he)
      (h.interval_lower hp hq he f)
  intro hr
  exact ⟨mixedPosterior S Q C, (h.interval_budget hp hq he _).mpr
    (fun _ ht => (h.upper_prior hp hq he).eventually (ge_mem_nhds (hr.trans_lt ht)))⟩

theorem AtOffset.no_penalty (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) :
    (∃ f : Predictor S, IntervalBudget S C f P Q 1) ↔ v = z := by
  rw [h.interval_iff hp hq he, div_le_one (windowPenalty_pos _)]
  constructor
  · intro hr
    refine (hp.ordered hq h.pooled he).antisymm (le_of_not_gt fun hz => ?_)
    rw [windowPenalty, windowPenalty, max_eq_left (hp.floor h.pooled),
      max_eq_left (hq.floor h.pooled)] at hr
    exact (add_lt_add_right (pow_lt_pow_left₀ (add_lt_add_right hz u) (hp.floor h.pooled)
      (by decide : 2 ≠ 0)) _).not_ge hr
  rintro rfl
  exact le_rfl

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
