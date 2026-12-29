/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EqualBudget
import RatiSLT.PairedPrecision

/-! # Arbitrarily different rates under matched headcounts

The two experiments agree on the number of people in every
panel and on the total quadratic budget at every block end.
Each block contains two consecutive panels. Both designs use
strictly decreasing mismatches, comparable at every single step.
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
open Asymptotics
variable {L D : ℕ → ℝ}

theorem equal_cost_bounds (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :
    signScale N d n / 16 ≤ risk (oneSign N d) n 1 ∧
      risk (oneSign N d) n 1 ≤ 4 * (oneSign N d).modulus n (moment 1) := by
  have hc : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by norm_num
  have h₁ := one_sign_lower N d n hc
  have h₂ := (single_bounds (S := oneSign N d) (fun _ => rfl) n hc).2
  rw [sub_self, abs_zero] at h₁ h₂
  exact ⟨by simpa only [zero_add] using h₁, by linarith only [h₂]⟩

theorem separated_cost (h : PairedPlan L N D) (n : ℕ) :
    risk (oneSign (pairCounts N) (twoScales D)) (2 * (n + 1)) 1 ≤ 28 * D n ^ 4 := by
  have hh := (equal_cost_bounds (pairCounts N) (twoScales D) (2 * (n + 1))).2
  linarith only [hh, two_scale_precision (h.positive n) (h.counts n).1]

theorem matched_cost (h : PairedPlan L N D) (n : ℕ) :
    |L n| * risk (oneSign (pairCounts N) (twoScales D)) (2 * (n + 1)) 1 <
      risk (oneSign (pairCounts N) (closeScales N D)) (2 * (n + 1)) 1 := by
  have ht := (h.mean_gap n).trans_le
    (mean_le_risk _ _ (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2))
  linarith only [ht, mul_le_mul_of_nonneg_left (separated_cost h n) (abs_nonneg (L n)),
    pow_pos (h.positive n) 4]

/-- The same decision, panel sizes, and block-end budgets,
with an arbitrary factor in the regret at every block end. -/
theorem matched_separation (L : ℕ → ℝ) :
    ∃ (N : ℕ → ℕ) (d e : ℕ → ℝ),
      (∀ i, 0 < N i) ∧ StrictAnti d ∧ StrictAnti e ∧
      Vanishing (oneSign N d) ∧ Vanishing (oneSign N e) ∧
      (∀ i, d i ∈ Icc (e i / 2) (2 * e i)) ∧
      (∀ n, signBudget N d (2 * n) = signBudget N e (2 * n)) ∧
      Tendsto (signBudget N d) atTop atTop ∧ Tendsto (signBudget N e) atTop atTop ∧
      Tendsto (fun n => risk (oneSign N d) n 1) atTop (𝓝 0) ∧
      Tendsto (fun n => risk (oneSign N e) n 1) atTop (𝓝 0) ∧
      ∀ n, (risk (oneSign N e) (2 * (n + 1)) 1 ∈
        Icc (signScale N e (2 * (n + 1)) / 16) (112 * signScale N e (2 * (n + 1)))) ∧
        |L n| * risk (oneSign N e) (2 * (n + 1)) 1 < risk (oneSign N d) (2 * (n + 1)) 1 := by
  obtain ⟨N, D, h⟩ := paired_plan_exists L
  refine ⟨pairCounts N, closeScales N D, twoScales D, pairCounts_pos h.people,
    h.close_regular.1, h.two_regular.1, h.close_regular.2, h.two_regular.2,
    h.comparable, paired_budgets h.people h.positive, h.diverges.2, h.diverges.1,
    single_consistency h.close_regular.2 h.diverges.2,
    single_consistency h.two_regular.2 h.diverges.1,
    fun n => ⟨⟨(equal_cost_bounds _ _ _).1, ?_⟩, matched_cost h n⟩⟩
  linarith only [separated_cost h n, h.full_scale n]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
