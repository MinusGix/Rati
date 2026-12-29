/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionRelative
import RatiSLT.GrowingPanels
import RatiSLT.DilutedSigns

/-! # Arbitrary separation of regret with identical information budgets

Each observation is one sign from a new person. The mismatch
falls strictly to zero under both designs. Both learn the correct
action and both have the same quadratic budget at every horizon.
The ratio of their regrets can exceed any prescribed sequence.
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

theorem positive_risk (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) : 0 < risk (oneSign N d) n 1 := by
  have ht := one_sign_lower N d n (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)
  exact lt_of_lt_of_le (by have := signScale_pos N d n; unfold signScale at this; positivity) ht

theorem expanded_risk (hn : ∀ i, 0 < N i) (n : ℕ) :
    risk (oneSign (expandCount N) (thinMismatch N repeatedHalving)) n 1 ≤
      16 * signScale N repeatedHalving n := by
  have h := direct_upper (expandCount N) (thinMismatch N repeatedHalving) n one_pos
  rw [sub_self, abs_zero] at h
  linarith only [h, expanded_error hn n]

theorem single_consistency (hs : Vanishing (oneSign N d))
    (h : Tendsto (signBudget N d) atTop atTop) :
    Tendsto (fun n => risk (oneSign N d) n 1) atTop (𝓝 0) :=
  (moving_threshold hs tendsto_const_nhds one_pos).mpr ⟨(pooled_one_sign _ _).mpr h, .inl rfl⟩

theorem expanded_rate (hn : ∀ i, 0 < N i) :
    (fun n => risk (oneSign (expandCount N) (thinMismatch N repeatedHalving)) n 1)
      =Θ[atTop] signScale N repeatedHalving := by
  let M := expandCount N
  let e := thinMismatch N repeatedHalving
  constructor
  · refine isBigO_iff.mpr ⟨16, .of_forall fun n => ?_⟩
    rw [Real.norm_of_nonneg (positive_risk M e n).le, Real.norm_of_nonneg (signScale_pos _ _ _).le]
    exact expanded_risk hn n
  refine isBigO_iff.mpr ⟨16, .of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (positive_risk M e n).le, Real.norm_of_nonneg (signScale_pos _ _ _).le]
  have hh := one_sign_lower (expandCount N) (thinMismatch N repeatedHalving) n
    (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)
  rw [sub_self, abs_zero, expanded_budget hn] at hh
  unfold signScale
  linarith only [hh]

/-- The multiplier is chosen before constructing the two
infinite schedules. The comparison holds at every nonempty
horizon, always for the same decision at equal prices. -/
theorem equal_budget_separation (L : ℕ → ℝ) :
    ∃ (N M : ℕ → ℕ) (d e : ℕ → ℝ),
      (∀ i, 0 < N i ∧ 0 < M i) ∧ StrictAnti d ∧ StrictAnti e ∧
      Vanishing (oneSign N d) ∧ Vanishing (oneSign M e) ∧
      signBudget N d = signBudget M e ∧ Tendsto (signBudget N d) atTop atTop ∧
      Tendsto (fun n => risk (oneSign N d) n 1) atTop (𝓝 0) ∧
      Tendsto (fun n => risk (oneSign M e) n 1) atTop (𝓝 0) ∧
      ((fun n => risk (oneSign M e) n 1) =Θ[atTop] signScale N d) ∧
      ∀ n, |L n| * risk (oneSign M e) (n+1) 1 < risk (oneSign N d) (n+1) 1 := by
  obtain ⟨N, hn, hb, hh⟩ := exists_dominant_panels halving_pos L
  have hp := census_positive hn
  have hs : Vanishing (oneSign N repeatedHalving) :=
    ⟨.of_forall halving_pos, halving_limit⟩
  have ht := expanded_vanishing hp halving_pos halving_limit
  have he := funext (expanded_budget hp repeatedHalving)
  refine ⟨N, expandCount N, repeatedHalving, thinMismatch N repeatedHalving,
    fun i => ⟨hp i, pow_pos (hp i) _⟩, halving_decreases,
    thinning_decreases hp (census_increasing hn).monotone, hs, ht, he.symm, hb,
    single_consistency hs hb, single_consistency ht (by rw [he]; exact hb),
    expanded_rate hp, fun n => ?_⟩
  have hl := (collision_lower N (D := repeatedHalving) (halving_pos n)).trans
    (mean_le_risk _ _ (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2))
  have hu := mul_le_mul_of_nonneg_left (expanded_risk hp (n+1)) (abs_nonneg (L n))
  linarith only [hl, hu, hh n, signScale_pos N repeatedHalving (n+1)]

/-- Even the entire trajectory of cumulative budgets cannot
determine a rate up to schedule-dependent constants. -/
theorem no_budget_rate (f : (ℕ → ℝ) → ℕ → ℝ) :
    ¬ ∀ (N : ℕ → ℕ) (d : ℕ → ℝ), (∀ i, 0 < N i) → StrictAnti d → Vanishing (oneSign N d) →
      Tendsto (signBudget N d) atTop atTop →
        (fun n => risk (oneSign N d) n 1) =Θ[atTop] f (signBudget N d) := by
  intro h
  obtain ⟨N, M, d, e, hp, hd, he, hs, ht, hb, hn, _, _, _, hr⟩ :=
    equal_budget_separation (fun n => n)
  have h₁ := h N d (fun i => (hp i).1) hd hs hn
  have h₂ := h M e (fun i => (hp i).2) he ht (by rw [← hb]; exact hn)
  rw [hb] at h₁
  obtain ⟨K, hK⟩ := isBigO_iff.mp (h₁.trans h₂.symm).isBigO
  obtain ⟨k, hk⟩ := eventually_atTop.1 hK
  obtain ⟨j, hj⟩ := exists_nat_gt K
  let i := max k j
  have hz := hk (i+1) (le_trans (le_max_left _ _) (Nat.le_succ i))
  simp only [Real.norm_eq_abs, abs_of_pos (positive_risk _ _ _)] at hz
  have hi : K ≤ |(i : ℝ)| := hj.le.trans
    (le_trans (Nat.cast_le.mpr (le_max_right k j)) (le_abs_self _))
  exact (hr i).not_ge (hz.trans (mul_le_mul_of_nonneg_right hi (positive_risk _ _ _).le))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
