/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.IntervalPrediction

/-! # A finite equalizer and a simpler one-sided choice

At every sufficiently late horizon an exact minimax predictor
equalizes the endpoint ratios. An ordinary posterior trained at
the upper endpoint gives an explicit asymptotic upper bound.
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

theorem EffectiveOdds.ordered (hp : EffectiveOdds S P u v) (hq : EffectiveOdds S Q u z)
    (hs : Pooled S 1) (he : ∀ᶠ n in atTop, P n ≤ Q n) : v ≤ z :=
  WindowOdds.ordered hp hq hs (he.mono fun _ hn => max_le_max hn le_rfl)

theorem AtOffset.equalizer (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) :
    ∃ f : Predictor S, ∀ᶠ n in atTop,
      relativeRegret S C f P n = intervalValue S C P Q n ∧
      relativeRegret S C f Q n = intervalValue S C P Q n := by
  classical
  let A := switchProblem S C
  have ht (n : ℕ) : ∃ d : S.Retained n → ProbDist Bool ℝ,
      (0 < (A n).best (P n) ∧ 0 < (A n).best (Q n) ∧ P n ≤ Q n) →
      (A n).ratio d (P n) = intervalValue S C P Q n ∧
      (A n).ratio d (Q n) = intervalValue S C P Q n := by
    by_cases hh : 0 < (A n).best (P n) ∧ 0 < (A n).best (Q n) ∧ P n ≤ Q n
    · obtain ⟨_, _, i, j, t, _, _, _, ha, hb, _⟩ := (A n).minimax hh.2.2 hh.1 hh.2.1
      exact ⟨(A n).draw t i j, fun _ => ⟨ha, hb⟩⟩
    exact ⟨fun _ => ProbDist.dirac false, fun hn => (hh hn).elim⟩
  choose f hf using ht
  exact ⟨f, ((h.best_pos hp).and ((h.best_pos hq).and he)).mono hf⟩

theorem AtOffset.upper_prior_ratio (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) :
    Tendsto (relativeRegret S C (mixedPosterior S Q C) P) atTop
      (𝓝 (windowPenalty (u + z) / windowPenalty (u + v))) := by
  let f := mixedPosterior S Q C
  refine h.effective_limit hp ((h.effective_slab hq).squeeze' (h.effective_regret hq)
    ((h.effective_bounds hp f).mono fun _ hn => hn.1) ?_)
  filter_upwards [h.affine f, h.price, hp.interior, hq.interior, he] with n ha hc h₁ h₂ hn
  rw [ha _ h₁, ha _ h₂]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (atomOdds_mono hn h₂)
    (alarmCost_nonneg hc f))

theorem one_le_penalty_ratio (hvz : v ≤ z) : 1 ≤ windowPenalty (u + z) / windowPenalty (u + v) := by
  rw [one_le_div (windowPenalty_pos _), windowPenalty, windowPenalty]
  exact add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le_max
    (add_le_add le_rfl hvz) le_rfl) 2)

theorem AtOffset.upper_prior (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n) :
    Tendsto (intervalRegret S C (mixedPosterior S Q C) P Q) atTop
      (𝓝 (windowPenalty (u + z) / windowPenalty (u + v))) := by
  have hh := h.upper_prior_ratio hp hq he
  have hh' := h.upper_prior_ratio hq hq (.of_forall fun _ => le_rfl)
  rw [div_self (windowPenalty_pos _).ne'] at hh'
  have ht := hh.max hh'
  rw [max_eq_left (one_le_penalty_ratio (hp.ordered hq h.pooled he))] at ht
  exact ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
