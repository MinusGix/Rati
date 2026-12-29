/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ExposureSwitch
import RatiSLT.AllocationEntropy

/-! # Comparing Bayes regret after regrouping signs

For this prediction problem the regret rate cannot worsen
when records become longer at the same sign count and
mismatch. The prior mass can change arbitrarily with time.
The conclusion compares rates, with design-dependent constants.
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

theorem longer_divergence (h : LongerRecords S V) (n : ℕ) (v : unitInterval) :
    Switch.divergence (contaminationLaw S n) v ≤ Switch.divergence (contaminationLaw V n) v := by
  simp only [Switch.divergence, contaminationLaw, equalMeanPath_zero]
  exact h.kl n _ _

theorem longer_formula (h : LongerRecords S V) (n : ℕ) (p : unitInterval) (hc : 0 ≤ c) :
    switchFormula V p n c ≤ switchFormula S p n c := by
  rw [switchFormula, switchFormula, h.exposure]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (switchUnit_nonneg _ (V.exposure_nonneg n) hc)
  unfold Switch.gap
  refine min_le_min_left _ (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (sqrt_le_sqrt ?_) _) le_rfl) 2)
  exact longer_divergence h n _

theorem switchFormula_nonneg (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    0 ≤ switchFormula S p n c := by
  have hb := S.exposure_nonneg n
  refine mul_nonneg (switchUnit_nonneg _ hb hc) ?_
  unfold switchDistance Switch.gap
  positivity

theorem longer_regret (h : LongerRecords S V) (hi : BoundedInfo V)
    (P : ℕ → unitInterval) (hn : ∀ᶠ n in atTop, 0 < S.exposure n)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    (fun n => switchRisk V (P n) n (C n)) =O[atTop]
      fun n => switchRisk S (P n) n (C n) := by
  have hv : ∀ᶠ n in atTop, 0 < V.exposure n := h.exposure ▸ hn
  refine (switch_formula hi P hv hc).1.trans
    (IsBigO.trans (IsBigO.of_bound' ?_) (switch_formula (h.bounded hi) P hn hc).2)
  filter_upwards [hc] with n h'
  have hp := zero_le_two.trans h'
  rw [Real.norm_of_nonneg (switchFormula_nonneg V _ _ hp),
    Real.norm_of_nonneg (switchFormula_nonneg S _ _ hp)]
  exact longer_formula h n (P n) hp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
