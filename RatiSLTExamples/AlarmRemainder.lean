/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PanelAlarm
import RatiSLT.OffsetRemainder
import RatiSLTExamples.TiltedCutoff

/-! # The moment error is smaller than the endpoint test

The squared Fisher distance is comparable to log exposure.
The moment remainder costs only its sixth power divided by
information, so it vanishes at all the confidence scales.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def oracleDistanceSq (S : Schedule) (n : ℕ) (c : ℝ) :=
  switchPoint c ^ 2 * S.contaminationFisher n

theorem oracleDistanceSq_eq (S : Schedule) (n : ℕ) (c : ℝ) :
    oracleDistanceSq S n c = (fisherScale S n * switchPoint c) ^ 2 := by
  rw [oracleDistanceSq, fisherScale, mul_pow, sq_sqrt (S.fisher_nonneg n), mul_comm]

theorem InWindow.distance_range (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    ∃ b : ℝ, ∀ᶠ n in atTop,
      oracleDistanceSq S n (C n) ∈ Icc (1 : ℝ) (b * log (S.exposure n)) := by
  obtain ⟨_, _, b, _, he⟩ := h.factors hi hs
  refine ⟨b ^ 2, ?_⟩
  filter_upwards [he, (h.oracle_range hi hs).grow.eventually (eventually_ge_atTop 1),
    hs.exposure.eventually (eventually_gt_atTop 1)] with n hn ht hb
  rw [oracleDistanceSq_eq]
  refine ⟨one_le_pow₀ ht, (pow_le_pow_left₀ (zero_le_one.trans ht) hn.2.2 2).trans_eq ?_⟩
  rw [mul_pow, sq_sqrt (log_pos hb).le]

theorem InWindow.moment_decay (h : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hk : 0 ≤ K) (s : ℝ) :
    Tendsto (fun n => offsetWeight S.exposure s n *
      ((switchPoint (C n) ^ 4 + (switchPoint (C n) * oracleDistanceSq S n (C n)) ^ 4) *
        (K * S.contaminationFisher n))) atTop (𝓝 0) := by
  obtain ⟨_, he⟩ := h.distance_range hi hs
  have hj (n : ℕ) : S.exposure n ≤ S.contaminationFisher n := by
    linarith only [S.exposure_nonneg n, S.fisher_lower n]
  refine (offset_moment_error hs.exposure hj he hk s).congr' ?_
  filter_upwards [hs.fisher.eventually (eventually_gt_atTop 0)] with n hn
  rw [oracleDistanceSq]
  field_simp

theorem AtOffset.distance_offset (h : AtOffset S C u) :
    LogOffset S.exposure (fun n => exp (oracleDistanceSq S n (C n) / 2)) (-u) := by
  simp_rw [oracleDistanceSq_eq]
  exact quadratic_offset h.pooled.exposure h.oracle (by simp)

theorem AtOffset.evidence_decay (h : AtOffset S C u) (hs : s < -u) (a : ℝ) :
    Tendsto (fun n => offsetWeight S.exposure s n * exp (a - oracleDistanceSq S n (C n) / 2))
      atTop (𝓝 0) := by
  have ht := ((LogOffset.standard h.pooled.exposure s).smaller h.distance_offset
    h.pooled.exposure hs).mul_const (exp a)
  rw [zero_mul] at ht
  exact ht.congr fun _ => by rw [exp_sub]; ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
