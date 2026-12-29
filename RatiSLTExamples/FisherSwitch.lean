/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ContaminationExpansion
import RatiSLT.CubicGap

/-! # Read the regret rate directly from the record design

The KL at the switch can be replaced by a closed form
whenever the log stake is O(sqrt B). This includes a
shrinking or fixed atom at any sequence of prices.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}

def fisherKL (S : Schedule) (n : ℕ) (c : ℝ) :=
  switchPoint c ^ 2 / 2 * S.contaminationFisher n

def fisherFormula (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  switchUnit p (S.exposure n) c * (min (switchDistance (S.exposure n) c) 1 +
    Switch.gap (S.exposure n) (switchLog p (S.exposure n) c) (fisherKL S n c))

theorem switch_comparison (hi : BoundedInfo S) (K : ℝ) :
    ∃ a > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ), 2 ≤ c →
      switchLog p (S.exposure n) c ≤ K * √(S.exposure n) →
      switchFormula S p n c ≤ a * fisherFormula S p n c ∧
        fisherFormula S p n c ≤ a * switchFormula S p n c := by
  obtain ⟨k, hk, L, _, hg⟩ := contamination_geometry hi
  obtain ⟨A, _, he⟩ := switch_cubic hi
  refine ⟨2 + 2 * (A ^ 2 * (1 + (K / min k 1) ^ 2)), by positivity,
    fun n hn p c hc hu => ?_⟩
  have hc' := zero_le_two.trans hc
  have hw : switchPoint c ∈ Ioc (0 : ℝ) 1 :=
    ⟨by unfold switchPoint; positivity, (switch_mem hc').2⟩
  have hd : min k 1 * S.exposure n * switchPoint c ^ 2 ≤ switchKL S n c := by
    rw [switchKL_eq _ _ hc']
    refine le_trans ?_ ((hg n).bounds ((switch_third hc).trans (by norm_num))).1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le) (sq_nonneg _)
  have hf : S.exposure n * switchPoint c ^ 2 ≤ fisherKL S n c := by
    unfold fisherKL
    linarith only [mul_le_mul_of_nonneg_left (S.fisher_lower n) (sq_nonneg (switchPoint c)),
      mul_nonneg hn.le (sq_nonneg (switchPoint c))]
  obtain ⟨h₁, h₂⟩ := cubic_gap_bounds hn hw (lt_min hk one_pos) (min_le_right _ _)
    hd hf (he n c hc) hu
  have hs := switchUnit_nonneg p hn.le hc'
  unfold switchFormula fisherFormula
  rw [mul_left_comm _ (switchUnit _ _ _), mul_left_comm _ (switchUnit _ _ _)]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₂ hs⟩

theorem fisher_switch (hi : BoundedInfo S) (P : ℕ → unitInterval)
    (hn : ∀ᶠ n in atTop, 0 < S.exposure n) (hc : ∀ᶠ n in atTop, 2 ≤ C n) {K : ℝ}
    (hu : ∀ᶠ n in atTop, switchLog (P n) (S.exposure n) (C n) ≤ K * √(S.exposure n)) :
    (fun n => switchRisk S (P n) n (C n)) =Θ[atTop]
      fun n => fisherFormula S (P n) n (C n) := by
  obtain ⟨a, _, he⟩ := switch_comparison hi K
  refine (switch_formula hi P hn hc).trans ?_
  have h (n : ℕ) (h₁ : 0 < S.exposure n) (h₂ : 2 ≤ C n) :
      0 ≤ switchFormula S (P n) n (C n) ∧ 0 ≤ fisherFormula S (P n) n (C n) := by
    have hs := switchUnit_nonneg (P n) h₁.le (zero_le_two.trans h₂)
    unfold switchFormula fisherFormula Switch.gap switchDistance
    constructor <;> positivity
  constructor
  · refine IsBigO.of_bound a ?_
    filter_upwards [hn, hc, hu] with n ha hb hd
    rw [Real.norm_of_nonneg (h n ha hb).1, Real.norm_of_nonneg (h n ha hb).2]
    exact (he n ha _ _ hb hd).1
  refine IsBigO.of_bound a ?_
  filter_upwards [hn, hc, hu] with n ha hb hd
  rw [Real.norm_of_nonneg (h n ha hb).1, Real.norm_of_nonneg (h n ha hb).2]
  exact (he n ha _ _ hb hd).2

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
