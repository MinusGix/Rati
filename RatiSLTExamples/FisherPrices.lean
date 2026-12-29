/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FisherSwitch
import RatiSLT.StrongRecord

/-! # Only the schedule is needed for a fixed prior

A common lower bound on the continuous mass controls
the log stake, even if the atom itself disappears.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}

theorem log_one_add_le_root {x : ℝ} (hx : 0 ≤ x) : log (1 + x) ≤ 2 * √x := by
  have hs : 1 + x ≤ (1 + √x) ^ 2 := by nlinarith only [sq_sqrt hx, sqrt_nonneg x]
  refine (log_le_log (by positivity) hs).trans ?_
  rw [log_pow, Nat.cast_ofNat]
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1 + √x)]

theorem switchLog_root {q : ℝ} (hq : q < 1) (hp : p.val ≤ q) (hb : 0 < B) (hc : 0 ≤ c) :
    switchLog p B c ≤ (2 / √(1 - q)) * √B := by
  have hv := p.property.1
  have hu : 0 < 1 - p.val := sub_pos.mpr (hp.trans_lt hq)
  have ha : 0 < 1 - q := sub_pos.mpr hq
  have hs : 0 < switchUnit p B c := by unfold switchUnit; positivity
  refine (log_one_add_le_root (div_nonneg hv hs.le)).trans ?_
  have he : p.val / switchUnit p B c ≤ B / (1 - q) := by
    rw [div_le_div_iff₀ hs ha, switchUnit, mul_div_cancel₀ _ hb.ne']
    exact (mul_le_of_le_one_left ha.le p.property.2).trans
      ((sub_le_sub_left hp 1).trans (le_mul_of_one_le_right hu.le (by linarith)))
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) zero_le_two).trans_eq ?_
  rw [sqrt_div hb.le]
  ring

theorem fisher_prices (hi : BoundedInfo S) (P : ℕ → unitInterval)
    (hn : ∀ᶠ n in atTop, 0 < S.exposure n) (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    {q : ℝ} (hq : q < 1) (hp : ∀ᶠ n in atTop, (P n).val ≤ q) :
    (fun n => switchRisk S (P n) n (C n)) =Θ[atTop]
      fun n => fisherFormula S (P n) n (C n) := by
  refine fisher_switch hi P hn hc (K := 2 / √(1 - q)) ?_
  filter_upwards [hn, hc, hp] with n h₁ h₂ h₃
  exact switchLog_root hq h₃ h₁ (zero_le_two.trans h₂)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
