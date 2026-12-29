/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriorAmplification
import RatiSLT.LogSlope

/-! # A sharp mismatch rate on the confidence frontier

When an evaluation prior asks for more protection than
the training rule supplies, the positive difference in
the two log odds offsets is the log risk coefficient.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.exp_upper (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) r) (ha : AlarmConfidence S f v)
    (hs : max (z - v) 0 < s) :
    Tendsto (fun n => exp (-s * √(log (S.exposure n))) * scaledPolicy S C f n (Q n))
      atTop (𝓝 0) := by
  have ht := ((h.weight hq).shift h.pooled.exposure (-s))
  have hw := OffsetDecay.negligible ha h.pooled.exposure ht
    (show -s + z < v by linarith [(max_lt_iff.mp hs).1])
  have hb := exp_upper_budget h.pooled.exposure (max_lt_iff.mp hs).2
    ((h.slab_positive f).mono fun _ hn => (by linarith : (0 : ℝ) ≤ _)) hf
  have hh := hb.add hw
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [h.affine f, hq.interior] with n he hn
  rw [he _ hn.2, mul_add, mul_assoc, alarmWeight_cost]

theorem AtOffset.positive (h : AtOffset S C u) (hq : WindowOdds S Q z) (f : Predictor S) :
    ∀ᶠ n in atTop, 1 / 2 < scaledPolicy S C f n (Q n) := by
  filter_upwards [h.affine f, h.slab_positive f, hq.interior, h.price] with n ha hn he hc
  rw [ha _ he.2]
  exact lt_add_of_lt_of_nonneg hn (mul_nonneg (atomOdds_nonneg _) (alarmCost_nonneg hc f))

theorem AtOffset.exp_floor (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) (windowPenalty (u + v)))
    (hv : 0 ≤ u + v) (hs : s < max (z - v) 0) :
    Tendsto (fun n => exp (-s * √(log (S.exposure n))) * scaledPolicy S C f n (Q n))
      atTop atTop := by
  rcases lt_max_iff.mp hs with hs'|hs'
  · refine h.exp_lower hq hf ?_
    have he : u + v < u + (z - s) := by linarith
    rw [windowPenalty, windowPenalty, max_eq_left hv, max_eq_left (hv.trans he.le)]
    exact add_lt_add_right (pow_lt_pow_left₀ he hv (by decide : 2 ≠ 0)) _
  refine tendsto_atTop_mono' _ ?_
    ((exp_weight_top h.pooled.exposure hs').atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  exact (h.positive hq f).mono fun _ hn => mul_le_mul_of_nonneg_left hn.le (exp_pos _).le

theorem AtOffset.mismatch_limit (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) (windowPenalty (u + v)))
    (ha : AlarmConfidence S f v) (hv : 0 ≤ u + v) :
    Tendsto (fun n => log (scaledPolicy S C f n (Q n)) / √(log (S.exposure n)))
      atTop (𝓝 (max (z - v) 0)) :=
  offset_log_slope h.pooled.exposure (fun _ hs => h.exp_floor hq hf hv hs)
    (fun _ hs => h.exp_upper hq hf ha hs)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
