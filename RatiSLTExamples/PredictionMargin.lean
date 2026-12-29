/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledBalance
import RatiSLTExamples.PredictionBaseline

/-!
# Sign prediction at any sequence of prices

The ordinary gap modulus can overstate decision risk by an
arbitrarily large factor. The balanced margin remains accurate
within a universal factor, even for unbounded price ratios.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

namespace SignPrediction
open Panels Asymptotics TwoReports

variable {c : ℝ}

theorem all_costs (S : Schedule) (n : ℕ) (c : ℝ) :
    S.balancedMargin n (gap c) / 8 ≤ risk S n c ∧ risk S n c ≤ S.balancedMargin n (gap c) :=
  S.balanced_bounds (u := utility c) n (continuous_gap c) (affine_gap c)

theorem cost_sequence (S : Schedule) (C : ℕ → ℝ) :
    (fun n => risk S n (C n)) =Θ[atTop] fun n => S.balancedMargin n (gap (C n)) :=
  S.balanced_rate (v := fun n => utility (C n))
    (fun n => continuous_gap (C n)) (fun n => affine_gap (C n))

theorem balanced_empty (S : Schedule) (hc : 0 < c) :
    S.balancedMargin 0 (gap c) = 4 * min 1 c := by
  have hl : gap c (point low) = -(4 * c) := by rw [gap_point]; norm_num [atSignal, low]; ring
  have hu : gap c (point high) = 4 := by rw [gap_point]; norm_num [atSignal, high]; ring
  have hm : 0 ≤ min 1 c := le_min zero_le_one hc.le
  have h₁ := min_le_left (1 : ℝ) c
  have h₂ := min_le_right (1 : ℝ) c
  apply le_antisymm
  · refine (S.balanced_le_iff 0 (continuous_gap c)).mpr ⟨by positivity, fun μ ν _ he => ?_⟩
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact le_min (by linarith only [(gap_range hc μ).2])
      (by linarith only [he, (gap_range hc ν).1])
  have between (x : ℝ) (hx : x ∈ Icc (-(4 * c)) 4) : ∃ μ, gap c μ = x := by
    obtain ⟨t, _, he⟩ := gap_between (mixtures Signal) (continuous_gap c)
      (hl.le.trans hx.1) (hx.2.trans hu.ge)
    exact ⟨_, he⟩
  obtain ⟨μ, hμ⟩ := between (4 * min 1 c) (by constructor <;> linarith)
  obtain ⟨ν, hν⟩ := between (-(4 * min 1 c)) (by constructor <;> linarith)
  rw [← hμ]
  exact ((S.balanced_le_iff 0 (continuous_gap c)).mp le_rfl).2 μ ν
    (by rw [S.contrast_eq]; simp) (by rw [hν, neg_neg, hμ])

theorem modulus_empty (S : Schedule) (hc : 0 < c) :
    S.modulus 0 (gap c) = 4 * (1 + c) := by
  apply le_antisymm
  · refine (S.modulus_le_iff 0 (continuous_gap c)).mpr fun μ ν _ => ?_
    rw [abs_le]
    constructor <;> linarith only [(gap_range hc μ).1, (gap_range hc μ).2,
      (gap_range hc ν).1, (gap_range hc ν).2]
  have h := (S.modulus_le_iff 0 (continuous_gap c)).mp le_rfl (point high) (point low)
    (by rw [S.contrast_eq]; simp)
  refine le_trans ?_ ((le_abs_self _).trans h)
  rw [gap_point, gap_point]
  norm_num [atSignal, high, low]
  linarith

theorem modulus_overstates (S : Schedule) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ B * risk S 0 c < S.modulus 0 (gap c) := by
  have hc : 0 < B + 1 := by positivity
  refine ⟨B + 1, hc, ?_⟩
  have h := (all_costs S 0 (B + 1)).2
  rw [balanced_empty S hc, min_eq_left (by linarith : 1 ≤ B + 1)] at h
  rw [modulus_empty S hc]
  linarith only [mul_le_mul_of_nonneg_left h hB]

/-- No constant strictly below one bounds all Bayes risks by a
multiple of the balanced margin. -/
theorem upper_sharp (S : Schedule) {b : ℝ} (hb : b < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ b * S.balancedMargin 0 (gap c) < risk S 0 c := by
  let c := (1 - b)⁻¹ + 1
  have hp : 0 < 1 - b := by linarith
  have hc : 1 ≤ c := le_add_of_nonneg_left (by positivity)
  have hc' := zero_lt_one.trans_le hc
  refine ⟨c, hc, ?_⟩
  rw [balanced_empty S hc', baseline_zero S hc', baseline, min_eq_left hc,
    lt_div_iff₀ (by positivity)]
  have he : (1 - b) * (1 + c) = 1 + 2 * (1 - b) := by
    unfold c
    field_simp
    ring
  linarith only [he, hp]

end SignPrediction

end Rati.SLT.DiscountProbe.FreshPanel
