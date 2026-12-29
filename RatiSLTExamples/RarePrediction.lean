/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RareMargin
import RatiSLTExamples.HiddenSpread
import RatiSLTExamples.PredictionMargin
import RatiSLTExamples.PredictionImbalance

/-! # Population pairs for extreme prediction prices

At strongly unequal costs the common atom is bounded below.
Changing the distribution on its complement can reverse the
decision while preserving every odd moment.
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

theorem spread_witness : OrderWitness 2 3 extremes neutral := by
  constructor
  · rw [HiddenSpread.neutral_moment (by decide), extremes_second]
    exact zero_lt_one
  · intro j hj hn
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [moment_zero, moment_zero]
    rw [extremes_mean, HiddenSpread.neutral_moment one_pos]
  intro _ j hj
  have he := HiddenSpread.odd_moment hj 0
  rw [HiddenSpread.branch_moment hj.pos, HiddenSpread.branch_moment hj.pos] at he
  linarith only [he]

theorem spread_match : MatchBelow 2 extremes neutral :=
  fun j hj => spread_witness.apart j (by omega) hj.ne

theorem far_mass (hc : 0 < c) (hf : 1 / 3 ≤ imbalance c) :
    1 + c ≤ 3 * |c - 1| ∧ 1 / 4 ≤ mass c ∧
    baseline c ≤ 5 * (|c - 1| * (1 - mass c)) := by
  have h : 1 + c ≤ 3 * |c - 1| := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 1 + c)).mp hf]
  refine ⟨h, ?_, ?_⟩
  · rw [mass, le_div_iff₀ (denom_pos hc)]
    linarith only [h, abs_nonneg (c - 1)]
  have hn := imbalance_mem hc
  have hh : imbalance c / 6 ≤ residual c / baseline c := by
    rw [residual_imbalance hc]
    refine div_le_div_of_nonneg_left hn.1
      (mul_pos (by linarith only [hn.2]) (by linarith only [hn.1])) ?_
    nlinarith only [hn.2, sq_nonneg (imbalance c - 1)]
  have hl : 1 / 18 ≤ residual c / baseline c := by linarith only [hf, hh]
  rw [le_div_iff₀ (baseline_pos hc), residual] at hl
  linarith only [hl, baseline_pos hc]

theorem alternative_stakes (hc : 0 < c) :
    gap c (alternative hc true) = -gap c (alternative hc false) ∧
      |gap c (alternative hc true)| = |c - 1| / 2 * (1 - mass c) := by
  constructor
  · simp [opposite_gap, sign]
  simp only [opposite_gap, sign, ↓reduceIte, neg_one_mul, abs_neg, abs_div, abs_mul,
    abs_of_pos (sub_pos.mpr (mass_lt hc)), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem far_compare {t a : ℝ} (hc : 0 < c) (hf : 1 / 3 ≤ imbalance c)
    (ha : 0 < a) (ht : 0 ≤ t)
    (h : |c - 1| / 2 * (a * min (1 - mass c) t) ≤ S.balancedMargin n (gap c)) :
    min (baseline c) (|c - 1| * t) ≤ 80 / a * risk S n c := by
  have hb : min (baseline c) (|c - 1| * t) ≤ 5 * (|c - 1| * min (1 - mass c) t) := by
    rcases le_total (1 - mass c) t with hs | hs
    · rw [min_eq_left hs]
      exact (min_le_left _ _).trans (far_mass hc hf).2.2
    rw [min_eq_right hs]
    exact (min_le_right _ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_right hb ha.le, h, (all_costs S n c).1]

theorem rare_floor :
    ∃ K > (0 : ℝ), ∀ (S : Schedule) n c, 0 < c → 1 / 3 ≤ imbalance c →
      min (baseline c) (|c - 1| * noiseScale (S.rareBudget 2 (1 - mass c) n)) ≤
        K * risk S n c := by
  obtain ⟨a, ha, hu⟩ := spread_match.rare_margin (by decide)
  refine ⟨80 / a, by positivity, fun S n c hc hf => ?_⟩
  have hh := (alternative_stakes hc)
  exact far_compare hc hf ha (noiseScale_pos (S.rareBudget_nonneg _
    (sub_nonneg.mpr (mass_lt hc).le) _)).le
    (hu S (fun _ hi => spread_witness.hidden hi _) n (side c)
      ⟨mass c, mass_nonneg hc, (mass_lt hc).le⟩ (far_mass hc hf).2.1 (mass_lt hc)
      _ _ (continuous_gap c) (affine_gap c) hh.1 hh.2)

theorem far_floor (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n c, 0 < c → 1 / 3 ≤ imbalance c →
      min (baseline c) (|c - 1| * S.orderScale 2 n) ≤ K * risk S n c := by
  obtain ⟨a, ha, hu⟩ := spread_match.bounded_margin (by decide) hi
    (fun _ ht => spread_witness.hidden ht _)
  refine ⟨80 / a, by positivity, fun n c hc hf => ?_⟩
  have hh := alternative_stakes hc
  exact far_compare hc hf ha (S.orderScale_pos _ _).le
    (hu n (side c) ⟨mass c, mass_nonneg hc, (mass_lt hc).le⟩
      (far_mass hc hf).2.1 (mass_lt hc) _ _ (continuous_gap c) (affine_gap c) hh.1 hh.2)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
