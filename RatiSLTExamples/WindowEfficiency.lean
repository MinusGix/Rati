/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FiniteOffset

/-! # Where an efficient learner pays the cost

A posterior decision, or any rule with the same leading
risk, pays its entire leading term on the continuous part
of the prior. Its contribution at zero vanishes in these
units even when the prior there displaces the decision.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.alarm_negligible (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v)))) :
    Tendsto (fun n => atomOdds (P n) * alarmCost S C f n) atTop (𝓝 0) := by
  have hq := hp.half h.pooled
  have ht := (hf.sub (h.posterior hq)).const_mul 2
  rw [sub_self, mul_zero] at ht
  refine squeeze_zero' (h.price.mono fun _ hc =>
    mul_nonneg (atomOdds_nonneg _) (alarmCost_nonneg hc f)) ?_ ht
  filter_upwards [h.affine f, hp.interior, h.optimal hq f] with n ha hn ho
  rw [ha _ hn.2]
  rw [ha _ (halfAtom_mem hn).2, halfAtom_eq hn.2] at ho
  linarith only [ho]

theorem AtOffset.slab_limit (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v)))) :
    Tendsto (fun n => scaledPolicy S C f n 0) atTop (𝓝 (windowPenalty (u + v))) := by
  have ht := hf.sub (h.alarm_negligible hp hf)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.affine f, hp.interior] with n ha hn
  rw [ha _ hn.2, add_sub_cancel_right]

theorem AtOffset.bounded_mismatch (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v))))
    (hq : ∀ᶠ n in atTop, (Q n).val < 1)
    (hb : ∀ᶠ n in atTop, atomOdds (Q n) ≤ K * atomOdds (P n)) :
    Tendsto (fun n => scaledPolicy S C f n (Q n)) atTop (𝓝 (windowPenalty (u + v))) := by
  have ht := (h.alarm_negligible hp hf).const_mul K
  rw [mul_zero] at ht
  have he : Tendsto (fun n => atomOdds (Q n) * alarmCost S C f n) atTop (𝓝 0) := by
    refine squeeze_zero' (h.price.mono fun _ hc =>
      mul_nonneg (atomOdds_nonneg _) (alarmCost_nonneg hc f)) ?_ ht
    filter_upwards [hb, h.price] with n hn hc
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (alarmCost_nonneg hc f)
  have hh := (h.slab_limit hp hf).add he
  rw [add_zero] at hh
  exact hh.congr' ((h.affine f).and hq |>.mono fun _ hn => (hn.1 _ hn.2).symm)

theorem AtOffset.smaller_odds (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hq : WindowOdds S Q z) (hz : z < v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v)))) :
    Tendsto (fun n => scaledPolicy S C f n (Q n)) atTop (𝓝 (windowPenalty (u + v))) := by
  refine h.bounded_mismatch hp hf (hq.interior.mono fun _ hn => hn.2) (K := 1) ?_
  filter_upwards [(hq.ratio_top hp h.pooled hz).eventually (eventually_ge_atTop 1),
    hq.interior] with n hn he
  rw [one_mul]
  exact (one_le_div (atomOdds_pos he)).mp hn

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
