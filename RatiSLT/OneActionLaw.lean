/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalReflection

/-! # The law of a single action under population mixing

Only the first linked moment survives. The entire family of
one-action laws is unchanged by any alteration that preserves the
odd moments. In particular every symmetric population is equivalent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

theorem single_distance (d : ℝ) (μ ν : Population) :
    (fair 1).referenceDistance ((records 1 d).population μ) ((records 1 d).population ν) =
      (linkedMoment d 1 μ - linkedMoment d 1 ν)^2 := by
  have hz (ρ : Population) : linkedMoment d 0 ρ = 1 := by simp [linkedMoment]
  rw [reference_expansion]
  simp [Finset.sum_range_succ, hz]

theorem one_action_eq (h : ∀ j, Odd j → moment j μ = moment j ν) (hd : d ≠ 0) :
    (records 1 d).population μ = (records 1 d).population ν := by
  refine records_eq hd fun j hj => ?_
  interval_cases j
  · rw [scaled_zero, scaled_zero]
  have he := odd_link_eq h d
  rw [linked_scaled hd, linked_scaled hd] at he
  exact mul_right_cancel₀ (pow_ne_zero _ hd) he

theorem single_floor (hd : |d| ≤ 1 / 2) (μ : Population) (a : Row 1) :
    1 / 2 * fair 1 a ≤ (records 1 d).population μ a := by
  have hl (x : Signal) : 1 / 2 * fair 1 a ≤ (records 1 d).law x a := by
    have ht : |tanh (d * x.val)| ≤ 1 / 2 := by
      refine (tanh_abs_le _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg d) (signal_bound x)).trans hd
    change 1 / 2 * (choice 0).iid 1 a ≤ (choice (d*x.val)).iid 1 a
    rw [ProbDist.iid_apply, ProbDist.iid_apply, Fin.prod_univ_one, Fin.prod_univ_one]
    cases a 0
    · rw [(choice_split 0).2, (choice_split _).2, tanh_zero]
      linarith [(abs_le.mp ht).2]
    rw [(choice_split 0).1, (choice_split _).1, tanh_zero]
    linarith [(abs_le.mp ht).1]
  have hh := integral_mono (integrable_const _)
    ((records 1 d).integrable (μ : Measure Signal) a) hl
  rw [integral_const, probReal_univ, one_smul] at hh
  exact hh

theorem MatchOddBelow.single_bound (h : MatchOddBelow k μ ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      |linkedMoment d 1 μ - linkedMoment d 1 ν| ≤ c * d ^ k := by
  simpa only [oddMix_link] using h.mixed.linked 1

theorem first_odd_difference (h : ∃ j, Odd j ∧ moment j μ ≠ moment j ν) :
    ∃ k, Odd k ∧ MatchOddBelow k μ ν ∧ moment k μ ≠ moment k ν := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, fun j hj ho => ?_, (Nat.find_spec h).2⟩
  exact by_contra fun hn => Nat.find_min h hj ⟨ho, hn⟩

end Rati.SLT.DiscountProbe.FreshPanel
