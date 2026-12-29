/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.StrictError
import RatiSLT.PosteriorConflict

/-! # Agreement under new data laws

Learning under two different priors forces agreement of the
corresponding deterministic decisions in probability under
any prior absolutely continuous with respect to both.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W]
    (D : PricedChoice W) {C : ℕ → ℝ} {c : ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
variable {f g : ∀ n, Y n → Bool}

omit [MeasurableSpace W] in
theorem distinct_error (w : W) (b a : Bool) (h : b ≠ a) :
    1 ≤ D.strictError c w b + D.strictError c w a := by
  cases b <;> cases a <;> try contradiction
  all_goals
    unfold strictError
    simp only [Bool.not_false, Bool.not_true]
    split_ifs with h₁ h₂ <;> linarith

theorem disagreement_le [OpensMeasurableSpace W] [CompactSpace W]
    {A : Type*} [Fintype A] (Q : LawFamily W A) (π : Measure W) [IsProbabilityMeasure π]
    (d e : A → Bool) (c : ℝ) :
    (Q.average π).chance (fun y => d y ≠ e y) ≤
      D.errorProb Q π (fun y => ProbDist.dirac (d y)) c +
      D.errorProb Q π (fun y => ProbDist.dirac (e y)) c := by
  have h (a : A → Bool) := Q.actionLoss_integrable (π := π)
    (D.strictError_bounded c).mixed (fun y => ProbDist.dirac (a y))
  rw [ProbDist.chance, average_expect, errorProb, errorProb, policyRisk, policyRisk,
    ← integral_add (h d) (h e)]
  have hi (a : A → ℝ) : Integrable (fun w => (Q.law w).expect a) π :=
    integrable_finsetSum _ fun y _ => (Q.integrable π y).mul_const (a y)
  refine integral_mono (hi _) ((h d).add (h e)) fun w => ?_
  rw [← ProbDist.expect_add]
  refine (Q.law w).expect_mono fun y => ?_
  simp only [mixedLoss, ProbDist.expect_dirac]
  split
  · exact D.distinct_error _ _ _ (by assumption)
  exact add_nonneg (D.strictError_mem _ _).1 (D.strictError_mem _ _).1

theorem transfer_agreement [OpensMeasurableSpace W] [CompactSpace W]
    {μ : Measure W} [IsProbabilityMeasure μ]
    (hπ : μ ≪ π) (hν : μ ≪ ν) (hc : Tendsto C atTop atTop)
    (hf : Tendsto (fun n => D.ruleRisk (P n) π
      (fun y => ProbDist.dirac (f n y)) (C n)) atTop (𝓝 0))
    (hg : Tendsto (fun n => D.ruleRisk (P n) ν
      (fun y => ProbDist.dirac (g n y)) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((P n).average μ).chance (fun y => f n y ≠ g n y)) atTop (𝓝 0) := by
  have ht := (D.transfer_error hπ hc hf).add (D.transfer_error hν hc hg)
  rw [add_zero] at ht
  exact squeeze_zero (fun n => ProbDist.chance_nonneg _ _)
    (fun n => D.disagreement_le (P n) μ (f n) (g n) (C n)) ht

theorem both_uptake (hu : Tendsto (fun n =>
    (P n).uptake (fun y => ProbDist.dirac (f n y)) D.endpoint) atTop (𝓝 1))
    (hv : Tendsto (fun n =>
    (P n).uptake (fun y => ProbDist.dirac (g n y)) D.endpoint) atTop (𝓝 1)) :
    Tendsto (fun n => ((P n).law D.endpoint).chance (fun y => f n y = true ∧ g n y = true))
      atTop (𝓝 1) := by
  have ht := (hu.add hv).sub_const 1
  rw [add_sub_cancel_right] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    simp only [uptake, ← ProbDist.expect_add]
    rw [← ((P n).law D.endpoint).expect_const 1,
      ← ProbDist.expect_sub, ProbDist.chance]
    apply ProbDist.expect_mono
    intro y
    rcases Bool.eq_false_or_eq_true (f n y) with hf|hf <;>
      rcases Bool.eq_false_or_eq_true (g n y) with hg|hg <;>
      norm_num [ProbDist.dirac_apply, hf, hg]
  intro n
  refine ((P n).law D.endpoint).expect_mono (g := fun _ => 1) ?_ |>.trans_eq
    (((P n).law D.endpoint).expect_const 1)
  intro y
  split <;> norm_num

end PricedChoice

end Rati.SLT.LawFamily
