/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PosteriorDecision

/-! # Regret of the best decision after observing a channel

The value gap to observing the state itself is the expected value
of perfect information under the posterior. These are equalities
for finite experiments with arbitrary real payoffs.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Filter Set
open scoped Topology

variable {Θ Y A : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [Nonempty A]
  {π : ProbDist Θ ℝ} {K : Channel Θ Y ℝ} {u : Θ → A → ℝ}
  {p : Θ → ℝ} {a : A}

theorem decisionLoss_le_spread (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :
    decisionLoss π.prob u ≤ spread u := by
  rw [decisionLoss_eq (bayesAction_optimal π.prob u), spread]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (le_finMax _ _)) (π.le_one _)).trans
    (sub_le_sub_left (finMin_le (u i) _) _)

theorem reversal_expect (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (f : Θ → ℝ) :
    (K.marginal π).expect (fun y => (K.reversal π y).expect f) = π.expect f := by
  simp only [ProbDist.expect, Finset.mul_sum, ← mul_assoc, reversal_bayes]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]

theorem marginal_expect_rows (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (f : Y → ℝ) :
    (K.marginal π).expect f = ∑ i, π i * (K i).expect f := by
  simp only [ProbDist.expect, marginal_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem bayesValue_posterior (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :
    K.bayesValue π u =
      (K.marginal π).expect (fun y => posteriorValue (K.reversal π y).prob u) := by
  rw [bayesValue, optimum_sum, ProbDist.expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [posteriorValue, ← finMax_mul_nonneg ((K.marginal π).nonneg _)]
  congr 1
  funext a
  simp only [posteriorScore, weighted, Finset.mul_sum, ← mul_assoc, reversal_bayes,
    mul_comm (K _ y)]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem bayes_loss (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :
    informedValue π.prob u - K.bayesValue π u =
      ∑ i, π i * (K i).expect (fun y => decisionLoss (K.reversal π y).prob u) := by
  rw [bayesValue_posterior, ← marginal_expect_rows]
  simp only [decisionLoss, ProbDist.expect_sub]
  exact congrArg (fun x => x - _) (reversal_expect K π (fun i => finMax (u i))).symm

theorem bayesValue_le_informed (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :
    K.bayesValue π u ≤ informedValue π.prob u := by
  rw [← sub_nonneg, bayes_loss]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (π.nonneg _) ?_
  exact Finset.sum_nonneg fun y _ => mul_nonneg ((K i).nonneg y)
    (decisionLoss_nonneg ((K.reversal π y).nonneg) u)

theorem bayesValue_id [DecidableEq Θ] (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :
    Channel.id.bayesValue π u = informedValue π.prob u := by
  rw [bayesValue, optimum_sum, informedValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Channel.id, ite_mul, weighted, finMax_mul_nonneg (π.nonneg i)]

/-- Posterior maximizers give globally optimal decision rules. -/
theorem payoff_of_posteriorOptimal {d : Y → A}
    (h : ∀ y, posteriorOptimal (K.reversal π y).prob u (d y)) :
    K.payoff (weighted π u) d = K.bayesValue π u := by
  rw [bayesValue_posterior, payoff, score]
  simp only [ProbDist.expect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (h y).eq_value]
  simp only [posteriorScore, weighted, Finset.mul_sum, ← mul_assoc, reversal_bayes,
    mul_comm (K _ y)]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Rati.Learning.Channel
