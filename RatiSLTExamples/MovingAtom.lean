/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchShift

/-! # Bayes regret for every atom mass and price

The multiplicative constants and the coefficient of squared
distance in the logarithmic correction depend only on the
schedule. The atom mass may even vary with the horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule}

theorem moving_atom_lower (hi : BoundedInfo S) :
    ∃ k > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n, 0 < S.exposure n →
      ∀ (p : unitInterval) (c : ℝ), 2 ≤ c →
        d * switchEnvelope p (S.exposure n) c k ≤ switchRisk S p n c := by
  obtain ⟨b, hb, hl⟩ := switch_scaled_lower hi
  obtain ⟨d, hd, hf⟩ := switch_scale_lower hi
  refine ⟨2 * b, by positivity, min d (2 * b + 9)⁻¹ / 2, by positivity, fun n hn p c hc => ?_⟩
  have hc' := zero_le_two.trans hc
  have hr : 0 ≤ switchRisk S p n c :=
    (S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _
  rcases p.property.2.lt_or_eq with hp|hp
  · rw [switchEnvelope, ← mul_assoc]
    refine Switch.lower_envelope hn.le (mul_nonneg hn.le (sq_nonneg _)) p.property.1
      (switchUnit_nonneg p hn.le hc') hb (switchLog_eq hp hn hc') hr ?_ (hl n hn p c hc)
    rw [mul_assoc, switchUnit_min p hn hc', ← mul_assoc]
    exact hf n hn p c hc
  simpa [switchEnvelope, switchUnit, hp] using hr

theorem moving_atom_upper (hi : BoundedInfo S) :
    ∃ k > (0 : ℝ), ∃ d > (0 : ℝ), ∀ n, 0 < S.exposure n →
      ∀ (p : unitInterval) (c : ℝ), 2 ≤ c →
        switchRisk S p n c ≤ d * switchEnvelope p (S.exposure n) c k := by
  obtain ⟨b, hb, hu⟩ := switch_scaled_upper hi
  refine ⟨b, hb, Switch.ceiling b, Switch.ceiling_pos hb, fun n hn p c hc => ?_⟩
  have hc' := zero_le_two.trans hc
  obtain ⟨hl, hr⟩ := switch_fixed p hn hc'
  rcases p.property.2.lt_or_eq with hp|hp
  · rw [switchEnvelope, ← mul_assoc]
    exact Switch.upper_envelope hn.le (mul_nonneg hn.le (sq_nonneg _))
      (switchLog_nonneg p hn.le hc') (switchUnit_nonneg p hn.le hc') hb
      (switchLog_eq hp hn hc') hl hr (hu n hn p c hc)
  simpa [switchEnvelope, switchUnit, hp] using hr

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
