/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AllocationRegret
import RatiSLT.GapComparison

/-! # The price and prior limit the gain from reallocating signs

Only exposure must agree. Grouping need not be ordered, and
the mismatch, panel sizes and lengths may all differ.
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

def allocationLimit (p : unitInterval) (B c : ℝ) :=
  1 + min (switchDistance B c) (switchLog p B c)

theorem allocationLimit_pos (p : unitInterval) (hb : 0 ≤ B) (hc : 0 ≤ c) :
    0 < allocationLimit p B c :=
  add_pos_of_pos_of_nonneg one_pos (le_min (mul_nonneg hb (sq_nonneg _))
    (switchLog_nonneg _ hb hc))

theorem allocation_comparison (h : S.exposure = V.exposure) (hv : BoundedInfo V) :
    ∃ r > (0 : ℝ), ∀ n (p : unitInterval) (c : ℝ), 2 ≤ c →
      switchFormula S p n c ≤
        r * (allocationLimit p (S.exposure n) c * switchFormula V p n c) := by
  obtain ⟨k, hk, L, hL, hg⟩ := contamination_geometry hv
  refine ⟨2 + 2 * L, by positivity, fun n p c hc => ?_⟩
  have hc' := zero_le_two.trans hc
  have hb := V.exposure_nonneg n
  have he : switchKL V n c ∈ Icc (0 : ℝ) (L * switchDistance (V.exposure n) c) := by
    rw [switchKL_eq V n hc', switchDistance, ← mul_assoc]
    have hh := (hg n).bounds (x := ⟨switchPoint c, switch_mem hc'⟩)
      ((switch_third hc).trans (by norm_num))
    exact ⟨le_trans (by positivity) hh.1, hh.2⟩
  have hm : 0 ≤ switchDistance (V.exposure n) c := mul_nonneg hb (sq_nonneg _)
  have hh := gap_improvement (switchKL S n c) hb (switchLog_nonneg p hb hc') hm hL.le he
  unfold switchFormula
  rw [h, mul_left_comm (allocationLimit _ _ _) (switchUnit _ _ _),
    mul_left_comm (2 + _) (switchUnit _ _ _)]
  exact mul_le_mul_of_nonneg_left hh (switchUnit_nonneg p hb hc')

theorem allocation_bound (h : S.exposure = V.exposure)
    (hi : BoundedInfo S) (hv : BoundedInfo V)
    (P : ℕ → unitInterval) (hn : ∀ᶠ n in atTop, 0 < S.exposure n)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    (fun n => switchRisk S (P n) n (C n)) =O[atTop] fun n =>
      allocationLimit (P n) (S.exposure n) (C n) * switchRisk V (P n) n (C n) := by
  have he : ∀ᶠ n in atTop, 0 < V.exposure n := h ▸ hn
  have hl := isTheta_refl (fun n => allocationLimit (P n) (S.exposure n) (C n)) atTop
  obtain ⟨r, _, hr⟩ := allocation_comparison h hv
  refine (switch_formula hi P hn hc).1.trans (IsBigO.trans (IsBigO.of_bound r ?_)
    (hl.mul (switch_formula hv P he hc)).2)
  filter_upwards [hc] with n hc'
  have hh := zero_le_two.trans hc'
  rw [Real.norm_of_nonneg (switchFormula_nonneg S _ _ hh), Real.norm_of_nonneg
    (mul_nonneg (allocationLimit_pos _ (S.exposure_nonneg n) hh).le
      (switchFormula_nonneg V _ _ hh))]
  exact hr n _ _ hc'

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
