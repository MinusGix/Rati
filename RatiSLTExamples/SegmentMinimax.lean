/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SegmentMaximum

/-! # The uniform prior achieves the minimax rate for every price

A single Bayes rule attains the order forced by testing
two nearby populations. The lower bound applies to every
deterministic prediction rule, including other Bayes rules.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}

theorem zero_radius (hi : BoundedInfo S) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    priceRadius S 0 n c = 0 := by
  obtain ⟨k, hk, _, _, h⟩ := contamination_geometry hi
  have hr := priceRadius_spec hi 0 n hc
  have hz : switchLog 0 (S.exposure n) c = 0 := by simp [switchLog]
  apply (h n).radius_unique hn hk hr
  exact ⟨by norm_num, (by rw [(h n).zero, hz]), Or.inl (by rw [(h n).zero, hz])⟩

theorem zero_effective (hi : BoundedInfo S) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    effectiveSwitch S 0 n c = switchPoint c := by
  rw [effectiveSwitch, zero_radius hi hn hc]
  exact max_eq_right (switch_mem hc).1

def segmentRate (B c : ℝ) := min 1 ((1 + c) / √B)

theorem segmentRate_eq (B : ℝ) (hc : 0 ≤ c) :
    segmentRate B c = (1 + c) * min (switchPoint c) (1 / √B) := by
  rw [mul_min_of_nonneg _ _ (by positivity), switchPoint, mul_inv_cancel₀ (by positivity),
    ← mul_div_assoc, mul_one, segmentRate]

theorem segment_lower (hi : BoundedInfo S) :
    ∃ a > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ c, 2 ≤ c → ∀ f,
      a * segmentRate (S.exposure n) c ≤ segmentMaximum S n c f := by
  obtain ⟨a, ha, hh⟩ := segment_max_lower hi
  refine ⟨4 * a, by positivity, fun n hn c hc f => ?_⟩
  have hc' := zero_le_two.trans hc
  have hw := hh n hn (switchPoint c)
    ⟨(switch_mem hc').1, (switch_third hc).trans (by norm_num)⟩ f
  rw [segmentRate_eq _ hc', segmentMaximum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (by positivity))
  ring

theorem segment_upper (hi : BoundedInfo S) :
    ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ c, 2 ≤ c →
      posteriorMaximum S 0 n c ≤ b * segmentRate (S.exposure n) c := by
  obtain ⟨b, hb, hh⟩ := actionError_upper hi
  obtain ⟨_, _, _, _, hg⟩ := contamination_geometry hi
  refine ⟨4 * b, by positivity, fun n hn c hc => ?_⟩
  have hc' := zero_le_two.trans hc
  have hp : (0 : unitInterval).val < 1 := zero_lt_one
  have he := (posterior_at_effective hi hp hn hc).trans (hh n hn 0 hp c hc (by
    rw [zero_radius hi hn hc', (hg n).zero]
    simp [switchLog]))
  rw [zero_effective hi hn hc'] at he
  rw [segmentRate_eq _ hc', posteriorMaximum, segmentMaximum]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4 * (1 + c))).trans_eq (by ring)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
