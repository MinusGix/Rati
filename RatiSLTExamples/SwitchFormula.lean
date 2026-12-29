/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SharpSwitch
import RatiSLT.EntropyGap

/-! # Read the regret from the divergence at the oracle switch

The formula uses the KL divergence of two specified laws.
It contains no optimization, inverse function, fitted policy
or unknown constant inside a positive part.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {c : ℝ} {C : ℕ → ℝ}

def switchKL (S : Schedule) (n : ℕ) (c : ℝ) :=
  Switch.divergence (contaminationLaw S n) (projIcc (0 : ℝ) 1 zero_le_one (switchPoint c))

def switchFormula (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  switchUnit p (S.exposure n) c * (min (switchDistance (S.exposure n) c) 1 +
    Switch.gap (S.exposure n) (switchLog p (S.exposure n) c) (switchKL S n c))

theorem switchKL_eq (S : Schedule) (n : ℕ) (hc : 0 ≤ c) :
    switchKL S n c = Switch.divergence (contaminationLaw S n) ⟨switchPoint c, switch_mem hc⟩ := by
  rw [switchKL, projIcc_of_mem _ (switch_mem hc)]

theorem formula_bounds (hi : BoundedInfo S) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ),
      2 ≤ c → a * priceProfile S p n c ≤ switchFormula S p n c ∧
        switchFormula S p n c ≤ b * priceProfile S p n c := by
  obtain ⟨k, hk, L, hL, hg⟩ := contamination_geometry hi
  refine ⟨gapLower k L, gapLower_pos hk hL, gapUpper k L, gapUpper_pos _ _,
    fun n hn p c hc => ?_⟩
  have hc' := zero_le_two.trans hc
  have hs := switchUnit_nonneg p hn.le hc'
  have hm : 0 ≤ min (switchDistance (S.exposure n) c) 1 :=
    le_min (mul_nonneg hn.le (sq_nonneg _)) zero_le_one
  obtain ⟨ha, hb⟩ := (hg n).gap_bounds (y := ⟨switchPoint c, switch_mem hc'⟩)
    hn hk hL (switchLog_nonneg p hn.le hc') (priceRadius_spec hi p n hc') (switch_third hc)
  unfold priceProfile Switch.profile switchFormula
  rw [switchKL_eq S n hc', mul_left_comm (gapLower k L), mul_left_comm (gapUpper k L),
    mul_add (gapLower k L), mul_add (gapUpper k L)]
  have h₁ : gapLower k L ≤ 1 := min_le_left _ _
  have h₂ : 1 ≤ gapUpper k L := le_max_of_le_left (by norm_num)
  exact ⟨mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hm h₁) ha) hs,
    mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hm h₂) hb) hs⟩

theorem switch_formula (hi : BoundedInfo S) (P : ℕ → unitInterval)
    (hn : ∀ᶠ n in atTop, 0 < S.exposure n) (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    (fun n => switchRisk S (P n) n (C n)) =Θ[atTop]
      fun n => switchFormula S (P n) n (C n) := by
  obtain ⟨a, ha, b, _, he⟩ := formula_bounds hi
  have hh (n) (h : 0 < S.exposure n) (h' : 2 ≤ C n) :
      0 ≤ switchFormula S (P n) n (C n) :=
    (mul_nonneg ha.le (priceProfile_nonneg _ h.le (zero_le_two.trans h'))).trans
      (he n h _ _ h').1
  refine (sharp_switch_rate hi P hn hc).trans (IsTheta.symm ?_)
  constructor
  · refine IsBigO.of_bound b ?_
    filter_upwards [hn, hc] with n h h'
    rw [Real.norm_of_nonneg (priceProfile_nonneg _ h.le (zero_le_two.trans h')),
      Real.norm_of_nonneg (hh n h h')]
    exact (he n h _ _ h').2
  refine IsBigO.of_bound a⁻¹ ?_
  filter_upwards [hn, hc] with n h h'
  rw [Real.norm_of_nonneg (priceProfile_nonneg _ h.le (zero_le_two.trans h')),
    Real.norm_of_nonneg (hh n h h'), le_inv_mul_iff₀ ha]
  exact (he n h _ _ h').1

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
