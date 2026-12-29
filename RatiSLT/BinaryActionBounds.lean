/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixedActions
import RatiSLT.PosteriorRegret
import Rati.Learning.BalancedChoice
import Rati.Learning.BinaryDecision

/-! # A quarter of the remaining payoff uncertainty

If the payoff difference between two actions lies in a known
interval of width r, a suitable lottery has regret at most r/4.
The same bound holds asymptotically and uniformly over priors
when the interval is determined by estimable continuous features.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open BinaryDecision

theorem regret_interval {l h : ℝ} (hw : l ≤ h) :
    ∃ p ∈ Icc (0 : ℝ) 1, ∀ g ∈ Icc l h, regret g p ≤ (h - l) / 4 := by
  have hn : 0 ≤ (h - l) / 4 := div_nonneg (sub_nonneg.mpr hw) (by norm_num)
  by_cases hx : 0 ≤ l
  · refine ⟨1, right_mem_Icc.mpr zero_le_one, fun g hg => ?_⟩
    rw [regret_positive (hx.trans hg.1), sub_self, mul_zero]
    exact hn
  by_cases hy : h ≤ 0
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, fun g hg => ?_⟩
    rw [regret_negative (hg.2.trans hy), mul_zero]
    exact hn
  have ha := not_le.mp hx
  have hb := not_le.mp hy
  have hp := sub_pos.mpr (ha.trans hb)
  let p := Choice.share h (-l)
  have he : p = h / (h - l) := by rw [sub_eq_add_neg]; rfl
  have hm : p ∈ Icc (0 : ℝ) 1 := by
    rw [he]
    exact ⟨(div_pos hb hp).le, (div_le_one hp).mpr (by linarith)⟩
  refine ⟨p, hm, fun g hg => ?_⟩
  rcases le_total 0 g with h' | h'
  · rw [regret_positive h']
    refine (mul_le_mul_of_nonneg_right hg.2 (sub_nonneg.mpr hm.2)).trans ?_
    rw [he]
    field_simp
    nlinarith only [sq_nonneg (h + l)]
  rw [regret_negative h']
  refine (mul_le_mul_of_nonneg_right (neg_le_neg hg.1) hm.1).trans ?_
  rw [he]
  field_simp
  nlinarith only [sq_nonneg (h + l)]

variable {W I : Type*} {u : W → Bool → ℝ} {x : W}

theorem binary_mixed_loss {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (u : W → Bool → ℝ) (x : W) :
    mixedLoss (actionRegret u) x (Choice.draw false true p hp) =
      regret (u x true - u x false) p := by
  rw [mixedLoss, Choice.draw, ProbDist.expect_mix, ProbDist.expect_dirac,
    ProbDist.expect_dirac, actionRegret, actionRegret, finMax_bool, regret,
    ← sub_self (u x false), max_sub_sub_right]
  ring

variable [TopologicalSpace W] [CompactSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {Q : ∀ n, LawFamily W (A n)}
    {f : I → W → ℝ} {r : ℝ}

theorem quarter_width (hu : ∀ a, Continuous (fun x => u x a))
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable (fun n => (Q n).law) (f j))
    (hr : 0 ≤ r)
    (h : ∀ x, ∃ l, ∀ y, (∀ j, f j x = f j y) → u y true - u y false ∈ Icc l (l + r)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ π : Measure W, IsProbabilityMeasure π →
      (Q n).optimalRisk π (actionRegret u) ≤ r / 4 + ε := by
  refine uniform_bayes_upper (Q := Q) (bounded_regret hu) (continuous_actionRegret hu)
    hf he (by positivity) (fun x => ?_)
  obtain ⟨l, hl⟩ := h x
  obtain ⟨p, hp, hb⟩ := regret_interval (le_add_of_nonneg_right hr : l ≤ l + r)
  refine ⟨Choice.draw false true p hp, fun y hy => ?_⟩
  rw [binary_mixed_loss]
  simpa only [add_sub_cancel_left] using hb _ (hl y hy)

end Rati.SLT.LawFamily
