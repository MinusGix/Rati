/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriorDominance

/-! # How exact balancing spends the extra allowed regret

Any predictor attaining the asymptotic guarantee at the
light endpoint while staying competitive at the heavy one
pays the same leading continuous cost. For an exact equalizer
the remaining heavy-endpoint regret is entirely due to
false alarms.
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

theorem AtOffset.scaled_of_relative (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hf : Tendsto (relativeRegret S C f P) atTop (𝓝 r)) :
    Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (r * windowPenalty (u + v))) := by
  refine (hf.mul (h.effective_regret hp)).congr' ?_
  filter_upwards [h.relative_eq hp.interior f, h.effective_positive hp (mixedPosterior S P C)]
    with n he hn
  rw [he, div_mul_cancel₀ _ hn.ne']

theorem AtOffset.tight_slab (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z)
    (hf : Tendsto (relativeRegret S C f P) atTop
      (𝓝 (windowPenalty (u + z) / windowPenalty (u + v))))
    (hb : ∀ᶠ n in atTop, relativeRegret S C f Q n ≤ K) :
    Tendsto (fun n => scaledPolicy S C f n 0) atTop (𝓝 (windowPenalty (u + z))) := by
  have ht := h.scaled_of_relative hp hf
  rw [div_mul_cancel₀ _ (windowPenalty_pos _).ne'] at ht
  refine tendsto_order.mpr ⟨fun _ hr => h.competitive_slab hq hb hr, fun _ hr => ?_⟩
  filter_upwards [h.effective_bounds hp f, ht.eventually_lt_const hr] with n hn he
  exact hn.1.trans_lt he

theorem AtOffset.charge_limit (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (hf : Tendsto (relativeRegret S C f Q) atTop (𝓝 r))
    (hb : Tendsto (fun n => scaledPolicy S C f n 0) atTop (𝓝 b)) :
    Tendsto (fun n => atomOdds (Q n) * alarmCost S C f n) atTop
      (𝓝 (r * windowPenalty (u + z) - b)) := by
  refine ((h.scaled_of_relative hq hf).sub hb).congr' ?_
  filter_upwards [h.affine f, hq.interior] with n he hn
  rw [he _ hn, add_sub_cancel_left]

theorem AtOffset.equalizer_cost (h : AtOffset S C u) (hp : EffectiveOdds S P u v)
    (hq : EffectiveOdds S Q u z) (he : ∀ᶠ n in atTop, P n ≤ Q n)
    (hf : ∀ᶠ n in atTop, relativeRegret S C f P n = intervalValue S C P Q n ∧
      relativeRegret S C f Q n = intervalValue S C P Q n) :
    let k := windowPenalty (u + z) / windowPenalty (u + v)
    Tendsto (fun n => scaledPolicy S C f n 0) atTop (𝓝 (windowPenalty (u + z))) ∧
    Tendsto (fun n => atomOdds (P n) * alarmCost S C f n) atTop (𝓝 0) ∧
    Tendsto (fun n => atomOdds (Q n) * alarmCost S C f n) atTop
      (𝓝 ((k - 1) * windowPenalty (u + z))) := by
  intro k
  have ht := h.interval_limit hp hq he
  have ha := ht.congr' (f₂ := relativeRegret S C f P) (hf.mono fun _ hn => hn.1.symm)
  have hb := ht.congr' (f₂ := relativeRegret S C f Q) (hf.mono fun _ hn => hn.2.symm)
  have hh := h.tight_slab hp hq ha (hb.eventually (ge_mem_nhds (lt_add_one _)))
  refine ⟨hh, ?_, ?_⟩
  · have hu := h.charge_limit hp ha hh
    rwa [div_mul_cancel₀ _ (windowPenalty_pos _).ne', sub_self] at hu
  rw [sub_mul, one_mul]
  exact h.charge_limit hq hb hh

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
