/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AlarmFrontier

/-! # A larger evaluation atom can amplify the false-alarm term

If a predictor's loss on the continuous population is below
the frontier for a prior, that prior charges at least a fixed
amount at zero. Increasing the odds on the log displacement
scale then forces divergent normalized risk.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.large_charge (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) r) (hr : r < windowPenalty (u + v)) :
    ∃ k > (0 : ℝ), ∀ᶠ n in atTop, k ≤ alarmWeight S P C n * lowProbability S f n 0 := by
  obtain ⟨a, ha, hb⟩ := exists_between hr
  obtain ⟨b, hx, hy⟩ := exists_between hb
  refine ⟨b - a, sub_pos.mpr hx, ?_⟩
  filter_upwards [hf a ha, h.floor hp f hy] with n hn he
  rw [alarmWeight_cost]
  linarith only [hn, he]

theorem AtOffset.amplification (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) r)
    (hr : r < windowPenalty (u + (z - s))) :
    Tendsto (fun n => exp (-s * √(log (S.exposure n))) *
      (atomOdds (Q n) * alarmCost S C f n)) atTop atTop := by
  obtain ⟨v, hv, he⟩ := penalty_below hr
  have hp := windowAtom_odds h.pooled v
  obtain ⟨k, hk, ht⟩ := h.large_charge hp hf he
  have hl := (h.weight hq).shift h.pooled.exposure (-s)
  have ha := hl.amplify h.pooled.exposure (h.weight hp) (by linarith : v < -s + z) hk ht
  refine ha.congr fun n => ?_
  rw [mul_assoc, alarmWeight_cost]

theorem AtOffset.slab_positive (h : AtOffset S C u) (f : Predictor S) :
    ∀ᶠ n in atTop, 1 / 2 < scaledPolicy S C f n 0 := by
  filter_upwards [(h.window.exact_slab h.bounded h.pooled).eventually_const_lt
    (by norm_num : (1 : ℝ) / 2 < 1), h.pooled.exposure.eventually (eventually_gt_atTop 0),
    h.price] with n he hn hc
  exact he.trans_le (scaledPolicy_lower (p := 0) zero_lt_one hn hc f)

theorem AtOffset.exp_lower (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) r)
    (hr : r < windowPenalty (u + (z - s))) :
    Tendsto (fun n => exp (-s * √(log (S.exposure n))) * scaledPolicy S C f n (Q n))
      atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (h.amplification hq hf hr)
  filter_upwards [h.slab_positive f, h.affine f, hq.interior] with n hn he hp
  rw [he _ hp.2]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by linarith)) (exp_pos _).le

theorem AtOffset.diverges (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) r)
    (hr : r < windowPenalty (u + z)) :
    Tendsto (fun n => scaledPolicy S C f n (Q n)) atTop atTop := by
  simpa only [neg_zero, zero_mul, exp_zero, one_mul] using
    h.exp_lower hq hf (s := 0) (by rwa [sub_zero])

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
