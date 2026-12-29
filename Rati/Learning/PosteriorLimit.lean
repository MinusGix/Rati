/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BayesLoss
import Rati.Learning.InformationLimits

/-! # A posterior test for convergence of experiments

If finite experiments refine and their posterior distributions
converge weakly to those of a given finite experiment under one
full-support prior, they converge in Le Cam distance. The prior
serves only as a reference for the test.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Filter Set
open scoped Topology

variable {Θ Y A : Type*} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
  [Fintype A] [Nonempty A] {π : ProbDist Θ ℝ} {K : Channel Θ Y ℝ}
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {F : ∀ n, Channel Θ (I n) ℝ}

/-- Test a posterior distribution under the prior predictive law. -/
def posteriorMean (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (g : (Θ → ℝ) → ℝ) :=
  (K.marginal π).expect fun y => g (K.reversal π y).prob

omit [Nonempty Θ] [Nonempty Y] in
theorem posteriorMean_loss (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (u : Θ → A → ℝ) :
    posteriorMean π K (fun p => decisionLoss p u) =
      informedValue π.prob u - K.bayesValue π u := by
  rw [posteriorMean, marginal_expect_rows, bayes_loss]

def entropyTest (p : Θ → ℝ) := ∑ i, Real.negMulLog (p i)

omit [Nonempty Θ] [Nonempty Y] in
theorem posteriorMean_entropy (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    posteriorMean π K entropyTest = condEntropy π K := by
  rw [posteriorMean, ProbDist.expect, condEntropy_eq_sum_posterior_entropy]
  refine Finset.sum_congr rfl fun y _ => ?_
  split
  · next hy =>
    rw [reversal_of_pos hy]
    rfl
  next hy => rw [(not_lt.mp hy).antisymm ((K.marginal π).nonneg _), zero_mul]

omit [Nonempty Θ] in
theorem entropyTest_continuous : Continuous (entropyTest (Θ := Θ)) := by
  unfold entropyTest
  fun_prop

theorem entropyTest_bound (p : ProbDist Θ ℝ) :
    ‖entropyTest p.prob‖ ≤ Real.log (Fintype.card Θ) := by
  change ‖entropy p‖ ≤ _
  rw [Real.norm_of_nonneg (entropy_nonneg _)]
  exact entropy_le_log_card _

/-- Continuity is on the ambient finite-dimensional space.
Only boundedness on the simplex is needed. -/
def PosteriorLimit (π : ProbDist Θ ℝ) (F : ∀ n, Channel Θ (I n) ℝ)
    (K : Channel Θ Y ℝ) :=
  ∀ (g : (Θ → ℝ) → ℝ) (B : ℝ), Continuous g → (∀ p : ProbDist Θ ℝ, ‖g p.prob‖ ≤ B) →
    Tendsto (fun n => posteriorMean π (F n) g) atTop (𝓝 (posteriorMean π K g))

omit [Nonempty Θ] [Nonempty Y] [∀ n, Nonempty (I n)] in
theorem PosteriorLimit.bayes (h : PosteriorLimit π F K) (u : Θ → A → ℝ) :
    Tendsto (fun n => (F n).bayesValue π u) atTop (𝓝 (K.bayesValue π u)) := by
  have ht := h _ (spread u) (decisionLoss_continuous u)
    (fun p => by rw [Real.norm_of_nonneg (decisionLoss_nonneg p.nonneg u)]
                 exact decisionLoss_le_spread _ _)
  simp only [posteriorMean_loss] at ht
  simpa only [sub_sub_cancel] using ht.const_sub (informedValue π.prob u)

omit [Nonempty Y] [∀ n, Nonempty (I n)] in
theorem PosteriorLimit.info (h : PosteriorLimit π F K) :
    Tendsto (fun n => mutualInfo π (F n)) atTop (𝓝 (mutualInfo π K)) := by
  have ht := h _ _ entropyTest_continuous entropyTest_bound
  simp only [posteriorMean_entropy] at ht
  exact ht.const_sub _

omit [Nonempty Θ] [Nonempty Y] in
theorem PosteriorLimit.dominates (h : PosteriorLimit π F K) (hr : Refining F)
    (hp : ∀ θ, 0 < π θ) (n : ℕ) : K.BlackwellDominates (F n) := by
  apply blackwell_optimum_iff.mpr
  intro u
  have ht := h.bayes (fun θ a => u θ a / π θ)
  have he : weighted π (fun θ a => u θ a / π θ) = u :=
    funext fun θ => funext fun _ => mul_div_cancel₀ _ (hp θ).ne'
  simp only [bayesValue, he] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  exact blackwell_optimum_iff.mp (hr hm) u

theorem PosteriorLimit.limit (h : PosteriorLimit π F K) (hr : Refining F)
    (hp : ∀ θ, 0 < π θ) : LimitExperiment F K :=
  (limit_iff_info (h.dominates hr hp) hp).mpr h.info

end Rati.Learning.Channel
