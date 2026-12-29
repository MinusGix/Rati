/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MismatchSlope

/-! # The exact false-alarm rate on the efficient frontier

At a binding tradeoff, any predictor meeting the two budgets
has the same log probability of choosing low at zero, up to
an error smaller than square root log exposure.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.alarm_lower (h : AtOffset S C u)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) (windowPenalty (u + v)))
    (hv : 0 ≤ u + v) (hs : v < s) :
    Tendsto (fun n => offsetWeight S.exposure s n * lowProbability S f n 0) atTop atTop := by
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  have hp := windowAtom_odds h.pooled r
  have he : u + v < u + r := by linarith
  have ht : windowPenalty (u + v) < windowPenalty (u + r) := by
    rw [windowPenalty, windowPenalty, max_eq_left hv, max_eq_left (hv.trans he.le)]
    exact add_lt_add_right (pow_lt_pow_left₀ he hv (by decide : 2 ≠ 0)) _
  obtain ⟨k, hk, hw⟩ := h.large_charge hp hf ht
  exact (LogOffset.standard h.pooled.exposure s).amplify h.pooled.exposure (h.weight hp) hr' hk hw

theorem AtOffset.alarm_slope (h : AtOffset S C u)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) (windowPenalty (u + v)))
    (ha : AlarmConfidence S f v) (hv : 0 ≤ u + v) :
    Tendsto (fun n => (log (lowProbability S f n 0) + log (S.exposure n) / 2) /
      √(log (S.exposure n))) atTop (𝓝 (-v)) := by
  have he (n : ℕ) (s : ℝ) : exp (-s * √(log (S.exposure n))) *
      (exp (log (S.exposure n) / 2) * lowProbability S f n 0) =
      offsetWeight S.exposure (-s) n * lowProbability S f n 0 := by
    rw [← mul_assoc, ← exp_add, add_comm, offsetWeight]
  have hh : Tendsto (fun n => log (exp (log (S.exposure n) / 2) * lowProbability S f n 0) /
      √(log (S.exposure n))) atTop (𝓝 (-v)) := by
    refine offset_log_slope h.pooled.exposure (fun s hs => ?_) (fun s hs => ?_)
    · simp_rw [he]
      exact h.alarm_lower hf hv (by linarith)
    simp_rw [he]
    exact ha _ (by linarith)
  refine hh.congr' ?_
  filter_upwards [(h.alarm_lower hf hv (lt_add_one v)).eventually (eventually_gt_atTop 0)]
    with n hn
  have hp := pos_of_mul_pos_right hn (show 0 ≤ offsetWeight S.exposure (v + 1) n from
    (exp_pos _).le)
  rw [log_mul (exp_pos _).ne' hp.ne', log_exp, add_comm]

theorem AtOffset.efficient_alarm (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v))))
    (hv : 0 ≤ u + v) :
    Tendsto (fun n => (log (lowProbability S f n 0) + log (S.exposure n) / 2) /
      √(log (S.exposure n))) atTop (𝓝 (-v)) :=
  h.alarm_slope (.of_limit (h.slab_limit hp hf)) (h.confidence hp hf) hv

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
