/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RareVariation
import RatiSLTExamples.PriceGain

/-! # Nearly maximal positive stakes against large negative stakes

One population puts the exceptional mass at a point just below
the upper endpoint. The other splits that mass across the two
endpoints with the same mean. This preserves the mean even as
the price grows without bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Real Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {T : ℝ}

theorem path_gap (c : ℝ) (μ ν : Population) (s : unitInterval) :
    gap c (path μ ν s) = (1 - s.val) * gap c μ + s.val * gap c ν := by
  rw [gap_eq, gap_eq, gap_eq, path_moment, path_moment]
  ring

private theorem high_gap (c : ℝ) : gap c (point high) = 4 := by
  rw [gap_point, atSignal, show high.val = 1 from rfl]
  ring

/-- Both exceptional populations have mean 1 - 1/T², while
their expected losses from predicting the upper endpoint
at unit price are 1/T⁴ and 2/T² respectively. -/
theorem matched_endpoints (hT : 4 ≤ T) :
    ∃ μ ν : Population, MatchBelow 2 μ ν ∧ ∀ c : ℝ,
      -c / T ^ 4 ≤ gap c μ ∧ gap c ν ≤ 4 - 2 * c / T ^ 2 := by
  have ht : 0 < T := by linarith
  have hv : 0 < T ^ 2 := by positivity
  have ha : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hb : 1 / T ^ 2 ≤ 1 := (div_le_one hv).mpr ha
  let x : Signal := ⟨1 - 1 / T ^ 2, by
    constructor <;> linarith only [hb, (by positivity : 0 ≤ 1 / T ^ 2)]⟩
  let s : unitInterval := ⟨1 / (2 * T ^ 2), by
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩
  refine ⟨point x, path (point high) (point low) s, ?_, fun c => ?_⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [moment_zero, moment_zero]
    rw [path_moment, point_moment, point_moment, point_moment]
    simp only [x, s, high, low]
    ring
  constructor
  · rw [gap_point, atSignal, show x.val = 1 - 1 / T ^ 2 from rfl]
    apply sub_nonneg.mp
    convert! sq_nonneg (2 - 1 / T ^ 2) using 1
    ring
  have he : gap c (point low) = -4 * c := by
    rw [gap_point, atSignal, show low.val = -1 from rfl]
    ring
  rw [path_gap, high_gap, he, show s.val = 1 / (2 * T ^ 2) from rfl]
  apply sub_nonneg.mp
  convert! (by positivity : 0 ≤ 2 / T ^ 2) using 1
  ring

/-- At each sufficiently high price the pair produces opposite
stakes of at least 4 - 2/T and T. -/
theorem rare_stakes (hT : 4 ≤ T) (hc : 4 * T ^ 4 ≤ c) :
    ∃ s : unitInterval, 1 / 4 ≤ s.val ∧ s.val < 1 ∧ 1 - s.val = T ^ 3 / c ∧
      ∀ μ ν : Population, -c / T ^ 4 ≤ gap c μ → gap c ν ≤ 4 - 2 * c / T ^ 2 →
        4 - 2 / T ≤ gap c (path μ (point high) s) ∧
        gap c (path ν (point high) s) ≤ -T := by
  have ht : 0 < T := by linarith
  have hp : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hv : 4 * T ^ 3 / c ≤ 1 / T := by
    rw [div_le_div_iff₀ hp ht]
    linarith only [hc]
  rw [mul_div_assoc] at hv
  have hn : 0 < T ^ 3 / c := by positivity
  have hh : 1 / 4 ≤ 1 - T ^ 3 / c := by
    linarith only [hv, (div_le_one ht).mpr (by linarith : 1 ≤ T)]
  let s : unitInterval := ⟨1 - T ^ 3 / c, by constructor <;> linarith⟩
  have hs : 1 - s.val = T ^ 3 / c := by simp [s]
  refine ⟨s, hh, by change 1 - T ^ 3 / c < 1; linarith, hs, fun μ ν ha hb => ?_⟩
  rw [path_gap, path_gap, high_gap, hs]
  have h₁ := mul_le_mul_of_nonneg_left ha hn.le
  have h₂ := mul_le_mul_of_nonneg_left hb hn.le
  rw [show T ^ 3 / c * (-c / T ^ 4) = -(1 / T) by field_simp] at h₁
  rw [show T ^ 3 / c * (4 - 2 * c / T ^ 2) = 4 * (T ^ 3 / c) - 2 * T by
    field_simp] at h₂
  rw [show 2 / T = 2 * (1 / T) by ring]
  constructor <;> linarith only [h₁, h₂, hT, hv, hs]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
