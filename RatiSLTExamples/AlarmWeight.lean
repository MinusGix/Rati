/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.WindowEfficiency
import RatiSLT.OffsetDecay

/-! # The statistical weight of an endpoint mistake

The information and price terms set the half power. The
prior determines the next order of confidence, measured
on the scale of square root log exposure.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def alarmWeight (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ) (n : ℕ) :=
  2 * ((P n).val / switchUnit (P n) (S.contaminationFisher n) (C n))

def AlarmConfidence (S : Schedule) (f : Predictor S) (v : ℝ) :=
  OffsetDecay S.exposure (fun n => lowProbability S f n 0) v

theorem alarmWeight_cost (S : Schedule) (P : ℕ → unitInterval)
    (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    alarmWeight S P C n * lowProbability S f n 0 = atomOdds (P n) * alarmCost S C f n := by
  simp only [alarmWeight, switchUnit, atomOdds, alarmCost, div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem AtOffset.weight (h : AtOffset S C u) (hp : WindowOdds S P v) :
    LogOffset S.exposure (alarmWeight S P C) v := by
  obtain ⟨a, ha, b, hb, he⟩ := h.window.factors h.bounded h.pooled
  have ht := window_root_log.comp h.pooled.exposure
  have hl := log_factor ht ha hb (x := fun n =>
    designFactor (S.exposure n) (S.contaminationFisher n) (C n)) (he.mono fun _ hn => hn.1)
  have hj := hp.interior.and
    ((h.pooled.exposure.eventually (eventually_gt_atTop 1)).and h.price)
  refine ⟨hj.mono fun _ hn => mul_pos zero_lt_two (stake_parts hn.1 hn.2.1 hn.2.2).1, ?_⟩
  have hx := ((tendsto_const_nhds (x := log 2)).div_atTop ht).add (hp.limit.add hl)
  rw [add_zero, zero_add] at hx
  refine hx.congr' ?_
  filter_upwards [hj] with n hn
  obtain ⟨h₁, _, h₂⟩ := stake_parts hn.1 hn.2.1 hn.2.2
  rw [sq_sqrt (log_pos hn.2.1).le] at h₂
  rw [alarmWeight, log_mul (by norm_num) h₁.ne', add_sub_assoc, h₂, add_div, add_div]
  rfl

theorem AtOffset.confidence (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v)))) :
    AlarmConfidence S f v := by
  refine (h.weight hp).force_decay h.pooled.exposure
    (.of_forall fun n => (lowProbability_mem f n 0).1) (k := 1) ?_
  simp_rw [alarmWeight_cost]
  exact (h.alarm_negligible hp hf).eventually (ge_mem_nhds zero_lt_one)

theorem AtOffset.light (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hf : AlarmConfidence S f z) (hv : v < z) :
    Tendsto (fun n => atomOdds (P n) * alarmCost S C f n) atTop (𝓝 0) := by
  simp_rw [← alarmWeight_cost S P]
  exact OffsetDecay.negligible hf h.pooled.exposure (h.weight hp) hv

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
