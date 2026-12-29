/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchBlind

/-! # Uniform finite bounds for the contamination model

A window of radius proportional to the smaller of the distance
from the endpoint and the statistical resolution fits inside the
slab. Its cost gives a lower bound uniform in price and atom mass.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {a c : ℝ}

def switchScale (B c : ℝ) := min (switchPoint c) ((1 + c) / B)

theorem switch_scale_pos (ha : 0 < a) (hc : 0 ≤ c) : 0 < switchScale a c := by
  unfold switchScale switchPoint
  positivity

theorem switch_window (ha : 0 < a) (hc : 0 ≤ c) :
    switchScale a c = (1 + c) * (min (switchPoint c) (√a)⁻¹) ^ 2 := by
  have he : (1 + c) * switchPoint c ^ 2 = switchPoint c := by
    unfold switchPoint
    field_simp
  have hf : (1 + c) * ((√a)⁻¹) ^ 2 = (1 + c) / a := by
    rw [inv_pow, sq_sqrt ha.le, div_eq_mul_inv]
  have h : 0 < 1 + c := by positivity
  unfold switchScale
  rcases le_total (switchPoint c) (√a)⁻¹ with hg|hg
  · rw [min_eq_left hg, he]
    exact min_eq_left (by
      rw [← he, ← hf]
      gcongr
      exact (switch_mem hc).1)
  rw [min_eq_right hg, hf]
  exact min_eq_right (by rw [← he, ← hf]; gcongr)

theorem switch_scale_lower (hi : BoundedInfo S) :
    ∃ d > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ), 2 ≤ c →
      d * (1 - p.val) * switchScale (S.exposure n) c ≤ switchRisk S p n c := by
  obtain ⟨L, hL, ht⟩ := hi.segment_tv
  let g := min (1 / 2) (1 / (8 * L))
  have hg : 0 < g := by unfold g; positivity
  refine ⟨g ^ 2, by positivity, fun n hn p c hc => ?_⟩
  have hc' : 0 ≤ c := by linarith
  let w := switchPoint c
  let a := g * min w (√(S.exposure n))⁻¹
  have hw : 0 < w := by unfold w switchPoint; positivity
  have ha : 0 < a := by unfold a; positivity
  have hl : 2 * a ≤ w := by
    have hh : a ≤ 1 / 2 * w :=
      mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) (by norm_num)
    linarith
  have hr : 2 * w + 2 * a ≤ 1 := by
    have hh : w ≤ 1 / 3 := by
      unfold w switchPoint
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hh : L * √(S.exposure n) * (2 * a) ≤ 1 / 4 := by
    have hr' : a ≤ 1 / (8 * L) * (√(S.exposure n))⁻¹ :=
      mul_le_mul (min_le_right _ _) (min_le_right _ _) (by positivity) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' zero_le_two)
      (by positivity : 0 ≤ L * √(S.exposure n))) ?_
    field_simp
    norm_num
  refine le_trans ?_ (switch_lower p hc' ha (by positivity) (ht n) hl hr hh)
  rw [switch_window hn hc']
  unfold a w
  exact le_of_eq (by ring)

theorem switch_exponential (hi : BoundedInfo S) :
    ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ), 0 ≤ c →
      switchRisk S p n c ≤ 4 * p.val * exp (-(b * S.exposure n) * switchPoint c ^ 2) +
        4 * (1 + c) * (1 - p.val) / (b * S.exposure n) := by
  obtain ⟨t, ht, hu⟩ := hi.segment_separation
  refine ⟨t / 4, by positivity, fun n hn p c hc => switch_upper p hc (by positivity) ?_⟩
  linarith only [hu n]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
