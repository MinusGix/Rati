/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EffectiveOdds

/-! # The protection floor and continuous regret

Clipping the training odds from below bounds the continuous
risk from above. If the effective displacement exceeds the
floor then the clipping eventually does nothing. Otherwise
the atom-independent confidence theorem supplies the floor.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem EffectiveOdds.eventual (hp : EffectiveOdds S P u v) (hs : Pooled S 1)
    (hv : -u < v) : ∀ᶠ n in atTop, P n = effectiveMass S P u n := by
  have hh := windowAtom_odds hs (-u)
  filter_upwards [(hh.ratio_top hp hs hv).eventually (eventually_gt_atTop 1),
    hh.interior] with n hn he
  rcases le_total (windowAtom S (-u) n) (P n) with ha|ha
  · rw [effectiveMass, max_eq_left ha]
  have hl := (one_lt_div (atomOdds_pos he)).mp hn
  rw [effectiveMass, max_eq_right ha] at hl
  exact False.elim (lt_irrefl _ hl)

theorem AtOffset.effective_confidence (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    AlarmConfidence S (mixedPosterior S P C) v := by
  rcases (show -u ≤ v by linarith only [hp.floor h.pooled]).eq_or_lt with he|he
  · rw [← he]
    exact h.any_prior_confidence P
  intro s hs
  refine (h.confidence hp (h.posterior hp) s hs).congr' ?_
  filter_upwards [hp.eventual h.pooled he] with n hn
  simp only [lowProbability, mixedPosterior, hn]

theorem AtOffset.prior_comparison (h : AtOffset S C u) (hq : WindowOdds S Q v)
    (he : ∀ᶠ n in atTop, P n ≤ Q n) :
    ∀ᶠ n in atTop,
      scaledPolicy S C (mixedPosterior S P C) n 0 ≤
        scaledPolicy S C (mixedPosterior S P C) n (P n) ∧
      scaledPolicy S C (mixedPosterior S P C) n (P n) ≤
        scaledPolicy S C (mixedPosterior S Q C) n (Q n) := by
  filter_upwards [he, hq.interior, h.affine (mixedPosterior S P C),
    h.affine (mixedPosterior S Q C), h.price,
    h.pooled.exposure.eventually (eventually_gt_atTop 0)] with n hn hq' ha hb hc ht
  have hp : (P n).val < 1 := lt_of_le_of_lt hn hq'.2
  constructor
  · rw [ha _ hp]
    exact le_add_of_nonneg_right (mul_nonneg (atomOdds_nonneg _) (alarmCost_nonneg hc _))
  rw [scaledPolicy_posterior]
  refine (scaledPolicy_lower hp ht hc (mixedPosterior S Q C)).trans ?_
  rw [hb _ hp, hb _ hq'.2]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (atomOdds_mono hn hq'.2) (alarmCost_nonneg hc _))

theorem AtOffset.effective_slab (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    Tendsto (fun n => scaledPolicy S C (mixedPosterior S P C) n 0) atTop
      (𝓝 (windowPenalty (u + v))) := by
  have he := h.prior_comparison hp (P := P) (.of_forall fun _ => le_max_left _ _)
  refine tendsto_order.mpr ⟨fun _ hr => h.slab_floor (h.effective_confidence hp) hr,
    fun _ hr => ?_⟩
  filter_upwards [he, (h.posterior hp).eventually_lt_const hr] with n hn ht
  exact (hn.1.trans hn.2).trans_lt ht

theorem AtOffset.effective_regret (h : AtOffset S C u) (hp : EffectiveOdds S P u v) :
    Tendsto (fun n => scaledPolicy S C (mixedPosterior S P C) n (P n)) atTop
      (𝓝 (windowPenalty (u + v))) := by
  have he := h.prior_comparison hp (P := P) (.of_forall fun _ => le_max_left _ _)
  exact (h.effective_slab hp).squeeze' (h.posterior hp)
    (he.mono fun _ hn => hn.1) (he.mono fun _ hn => hn.2)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
