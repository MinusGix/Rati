/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceLearning

/-! # Sharp costs of confidence above the learning threshold

The lower bound is simultaneous for all rules at a given
sample size. The upper bound is achieved by a deterministic
rule. When the priced volume diverges, so does regret for
every rule meeting the miss constraint.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W)
    {C : ℕ → ℝ} {r L s : ℝ}
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow div_rpow exp_le_one_iff)
variable {π : Measure W} [IsProbabilityMeasure π] {l m : ℝ}
    (h : ConfidenceScale P D.endpoint K U R)
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hc : Tendsto C atTop atTop)
include h hv hc

theorem confidence_lower :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop, ∀ q : Y n → ProbDist Bool ℝ,
      1 - (P n).uptake q D.endpoint ≤ exp (-U n) →
      b * (C n * laplaceScale l m (R n)) ≤
        D.ruleRisk (P n) π q (C n) + D.blindTail π (C n / 2) := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := π)
  obtain ⟨b, hb, hu⟩ := h.use_lower hv
  refine ⟨b / 2, half_pos hb, ?_⟩
  filter_upwards [hu, hc.eventually (eventually_ge_atTop 0)] with n hn hp q hq
  have hl : b * laplaceScale l m (R n) ≤ D.weightedUse (P n) π q := hn q hq
  linarith only [mul_le_mul_of_nonneg_left hl hp, D.weightedUse_bound (P n) π q (C n)]

theorem confidence_upper :
    ∃ (f : ∀ n, Y n → Bool) (b : ℝ), 0 < b ∧
      Confident P D.endpoint U (fun n y => ProbDist.dirac (f n y)) ∧
      ∀ᶠ n in atTop,
        D.ruleRisk (P n) π (fun y => ProbDist.dirac (f n y)) (C n) ≤
          π.real {D.endpoint} * D.safe D.endpoint * exp (-U n) +
          b * (C n * laplaceScale l m (R n)) + D.blindTail π (C n) := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := π)
  obtain ⟨f, hf, h'⟩ := h.use_upper
  obtain ⟨b, hb, hu⟩ := h' _ _ _ hv
  refine ⟨f, b, hb, hf, ?_⟩
  filter_upwards [hu, hf, hc.eventually (eventually_ge_atTop 0)] with n hn he hp
  refine (D.rule_upper _ _ _ _).trans (add_le_add (add_le_add ?_ ?_) le_rfl)
  · exact mul_le_mul_of_nonneg_left he (mul_nonneg measureReal_nonneg D.safe_pos.le)
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left hn hp

theorem confidence_diverges (hd : Confident P D.endpoint U d)
    (ht : Tendsto (fun n => C n * laplaceScale l m (R n)) atTop atTop) :
    Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop atTop := by
  obtain ⟨b, hb, hu⟩ := D.confidence_lower h hv hc
  have hl := D.blindTail_limit π (hc.atTop_div_const zero_lt_two)
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hu, hd, hl.eventually (gt_mem_nhds zero_lt_one),
    (ht.const_mul_atTop hb).eventually (eventually_ge_atTop (a + 1))] with n hn he h₁ h₂
  linarith only [h₁, h₂, hn (d n) he]

end PricedChoice

end Rati.SLT.LawFamily
