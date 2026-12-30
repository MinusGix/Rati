/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.IntervalLimit

/-! # Uniform comparison to every competitive predictor

A finite factor at the heaviest prior forces any rule to
pay the full continuous cost. The ordinary posterior trained
at that prior is therefore asymptotically at least as good
at every lighter evaluation weight, uniformly and in relative
terms.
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

theorem AtOffset.below (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (f : Predictor S) :
    ∀ᶠ n in atTop, ∀ x ≤ Q n, scaledPolicy S C f n x ∈
      Icc (scaledPolicy S C f n 0) (scaledPolicy S C f n (Q n)) := by
  filter_upwards [h.affine f, h.price, hq.interior] with n ha hc he
  intro x hx
  have hh : x.val < 1 := lt_of_le_of_lt hx he
  rw [ha _ hh, ha _ he]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (atomOdds_nonneg _) (alarmCost_nonneg hc f)),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (atomOdds_mono hx he) (alarmCost_nonneg hc f))⟩

theorem AtOffset.uniform_scaled (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (R : ℕ → unitInterval) (he : ∀ᶠ n in atTop, R n ≤ Q n) :
    Tendsto (fun n => scaledPolicy S C (mixedPosterior S Q C) n (R n)) atTop
      (𝓝 (windowPenalty (u + z))) := by
  have hh := ((h.below hq (mixedPosterior S Q C)).and he).mono fun n hn => hn.1 (R n) hn.2
  exact (h.effective_slab hq).squeeze' (h.effective_regret hq)
    (hh.mono fun _ hn => hn.1) (hh.mono fun _ hn => hn.2)

theorem AtOffset.uniform_dominance (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (hf : ∀ᶠ n in atTop, relativeRegret S C f Q n ≤ K) (hr : 1 < r) :
    ∀ᶠ n in atTop, ∀ x ≤ Q n,
      priorRisk S C (mixedPosterior S Q C) n x ≤ r * priorRisk S C f n x := by
  have hz := windowPenalty_pos (u + z)
  have hr' := zero_lt_one.trans hr
  obtain ⟨a, ha, hb⟩ := exists_between (div_lt_self hz hr)
  have ht := (h.effective_regret hq).eventually_lt_const ((div_lt_iff₀' hr').mp ha)
  filter_upwards [h.below hq (mixedPosterior S Q C), h.below hq f, h.competitive_slab hq hf hb,
    ht, hq.interior, h.price, h.pooled.exposure.eventually (eventually_gt_atTop 0)]
    with n h₁ h₂ h₃ h₄ he hc hn
  intro x hx
  have hh : x.val < 1 := lt_of_le_of_lt hx he
  have hu := ((h₁ x hx).2.trans h₄.le).trans
    (mul_le_mul_of_nonneg_left (h₃.le.trans (h₂ x hx).1) hr'.le)
  unfold scaledPolicy at hu
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right (fisherUnit_pos hh hn hc)] at hu
  exact hu

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
