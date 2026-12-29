/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchBounds

/-! # Uniform contamination without an atom

A threshold test and a rule ignoring all the data give two
competing upper bounds. Their minimum agrees up to constants
with the cost of the local indistinguishable window.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {C : ℕ → ℝ}

theorem switch_slab_bounds (hi : BoundedInfo S) :
    ∃ d > (0 : ℝ), ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ c : ℝ, 2 ≤ c →
      d * switchScale (S.exposure n) c ≤ switchRisk S 0 n c ∧
        switchRisk S 0 n c ≤ b * switchScale (S.exposure n) c := by
  obtain ⟨d, hd, hl⟩ := switch_scale_lower hi
  obtain ⟨b, hb, hu⟩ := switch_exponential hi
  refine ⟨d, hd, max 2 (4 / b), by positivity, fun n hn c hc => ⟨?_, ?_⟩⟩
  · simpa using hl n hn 0 c hc
  have hc' : 0 ≤ c := by linarith
  rw [switchScale, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have he := switch_blind S n 0 hc'
    simp at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (switch_mem hc').1)
  have he := hu n hn 0 c hc'
  simp at he
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity : 0 ≤ (1 + c) / S.exposure n)))
  exact le_of_eq (by field_simp)

theorem switch_slab_rate (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    bestRisk S (equalMeanPrior 0 uniformWeight 0) C =Θ[atTop]
      fun n => switchScale (S.exposure n) (C n) := by
  obtain ⟨d, hd, b, _, hh⟩ := switch_slab_bounds hi
  have hp := hs.exposure.eventually (eventually_gt_atTop 0)
  refine Spike.order_of_bounds (b := b) hd ?_ ?_
  · filter_upwards [hp, hc] with n hn h
    exact switch_scale_pos hn (by linarith)
  filter_upwards [hp, hc] with n hn h using hh n hn _ h

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
