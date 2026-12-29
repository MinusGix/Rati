/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BoundedTransfer
import RatiSLT.RuleLearning

/-! # The frequency of mistakes under a different prior

If regret goes to zero at a growing price, the decision is
strictly optimal with probability approaching one under any
absolutely continuous prior. Even ties count as failures.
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

/-- Failure to beat the opposite action at the true state. -/
def strictError (c : ℝ) (w : W) (b : Bool) : ℝ :=
  if D.regret c w (!b) ≤ D.regret c w b then 1 else 0

omit [MeasurableSpace W] in
theorem strictError_mem (w : W) (b : Bool) : D.strictError c w b ∈ Icc (0 : ℝ) 1 := by
  unfold strictError
  split <;> simp

omit [MeasurableSpace W] in
theorem strictError_price (hc : Tendsto C atTop atTop) (w : W) :
    ∀ᶠ n in atTop, ∀ b, D.strictError (C n) w b ≤
      (D.safe D.endpoint)⁻¹ * D.regret (C n) w b := by
  have hp := D.safe_pos
  by_cases hw : w = D.endpoint
  · subst w
    refine .of_forall fun n b => ?_
    cases b <;> simp [strictError, hp.le, hp.ne', not_le.mpr hp]
  have h := (D.costly_nonneg w).lt_of_ne (Ne.symm (mt (D.zero_iff w).mp hw))
  filter_upwards [(hc.atTop_mul_const h).eventually
    (eventually_ge_atTop (D.safe w + D.safe D.endpoint))] with n hn b
  have hg : D.safe D.endpoint ≤ C n * D.costly w - D.safe w := by linarith
  have h₀ : D.regret (C n) w false = 0 := by
    rw [safe_regret, max_eq_right (show D.safe w - C n * D.costly w ≤ 0 by linarith)]
  have h₁ : D.safe D.endpoint ≤ D.regret (C n) w true := by
    rw [D.costly_regret]
    exact hg.trans (le_max_right _ _)
  cases b
  · simp [strictError, h₀, not_le.mpr (hp.trans_le h₁)]
  exact (D.strictError_mem w true).2.trans ((le_inv_mul_iff₀ hp).mpr (by rwa [mul_one]))

variable [OpensMeasurableSpace W] [CompactSpace W]

theorem strictError_bounded (c : ℝ) : BoundedLoss (D.strictError c) := by
  refine ⟨Measurable.of_eval fun b => ?_, fun w b => (D.strictError_mem w b).1,
    1, zero_le_one, fun w b => (D.strictError_mem w b).2⟩
  exact Measurable.ite (measurableSet_le ((D.bounded c).report (!b)).measurable
    ((D.bounded c).report b).measurable) measurable_const measurable_const

/-- Joint probability of failing to take the unique optimum, including randomization. -/
def errorProb {A : Type*} [Fintype A] (Q : LawFamily W A) (μ : Measure W)
    (d : A → ProbDist Bool ℝ) (c : ℝ) :=
  Q.policyRisk μ (mixedLoss (D.strictError c)) d

theorem transfer_error (hac : ν ≪ π) (hc : Tendsto C atTop atTop)
    {d : ∀ n, Y n → ProbDist Bool ℝ}
    (hr : Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => D.errorProb (P n) ν (d n) (C n)) atTop (𝓝 0) := by
  refine bounded_test_of_loss hac
    (fun n => (P n).actionLoss_integrable ((D.bounded (C n)).mixed) (d n)) ?_ hr
    (fun n => ((P n).actionLoss_integrable
      (π := ν) (D.strictError_bounded (C n)).mixed (d n)).aestronglyMeasurable) ?_ ?_
  · exact fun n w => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((P n).law w |>.nonneg _) ((D.bounded (C n)).mixed.nonneg _ _)
  · intro n w
    have h := mixed_bounds (L := D.strictError (C n))
      (fun w b => (D.strictError_mem w b).1) (fun w b => (D.strictError_mem w b).2) w
    exact ⟨Finset.sum_nonneg fun y _ => mul_nonneg (((P n).law w).nonneg _) (h _).1,
      (((P n).law w).expect_mono (g := fun _ => 1) fun y => (h (d n y)).2).trans_eq
        (((P n).law w).expect_const 1)⟩
  refine .of_forall fun w => ⟨(D.safe D.endpoint)⁻¹, ?_⟩
  filter_upwards [D.strictError_price hc w] with n hn
  rw [← ProbDist.expect_const_mul]
  exact ((P n).law w).expect_mono fun y => by
    rw [mixedLoss, mixedLoss, ← ProbDist.expect_const_mul]
    exact (d n y).expect_mono hn

end PricedChoice

end Rati.SLT.LawFamily
