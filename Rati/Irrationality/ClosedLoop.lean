/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Minimax
import Rati.Learning.NonRealizable
import Rati.Irrationality.Identifiability
import Rati.Irrationality.MildOptimization

/-!
# Closed-Loop Decision-Theoretic Alignment Regret Bounds

Grand synthesis module bridging Pillar I (`Rati.Learning`: total variation, Pinsker's inequality,
misspecified log-loss decomposition, Bayesian Model Averaging, and softmax perturbation smoothness)
and Pillar II (`Rati.Irrationality`: discounted MDPs, PBRS/STARC regret transfer, and quantilization
mild optimization) into end-to-end closed-loop decision-theoretic alignment regret bounds.

## Main definitions & results

1. **Bounded Policy Values & Bayes-Expected Value / Regret**:
   * `abs_policyVal_le`: uniform `ℓ_∞` value bound `|M.policyVal π s| ≤ Rmax / (1 - M.gamma)`.
   * `bayesVal`, `meanMDP`, and **`bayesVal_eq_meanMDP_policyVal`**: linearity of discounted value
     in the reward posterior (`𝔼_{θ ∼ p}[V^π_{U(θ)}(s)] = V^π_{meanMDP U p}(s)`).
   * `bayesOptPolicy`, `bayesVal_le_bayesOptPolicy`, `bayesRegret`, `bayesRegret_nonneg`, and
     `bayesRegret_eq_meanMDP_regret`.
2. **Posterior-Perturbation to Decision-Regret Bounds (TV & Pinsker Bridge)**:
   * `abs_bayesVal_sub_le_tvDist`: `|V^π_{U, p} - V^π_{U, q}| ≤ (2 * Rmax / (1 - γ)) * TV(p, q)`.
   * `bayesRegret_le_add_tvDist` & **`bayesRegret_bayesOpt_le_tvDist`**:
     `bayesRegret U p (bayesOptPolicy U q) s ≤ (4 * Rmax / (1 - γ)) * TV(p, q)`.
   * `bayesRegret_le_add_sqrt_kl` & **`bayesRegret_bayesOpt_le_sqrt_kl`**:
     `bayesRegret U p (bayesOptPolicy U q) s ≤ (4 * Rmax / (1 - γ)) * √(D_KL(p ‖ q) / 2)`.
3. **End-to-End Closed-Loop Expected Regret Theorems**:
   * `sq_expect_le_expect_sq` (`ℝ`-free) and `expect_sqrt_le_sqrt_expect` (discrete Jensen for `√`).
   * `closedLoopRegret` and **`closedLoopRegret_le_sqrt_excess_logLoss`**:
     `closedLoopRegret U μ K K_hat hcov s
        ≤ (4 * Rmax / (1 - γ)) * √((LogLoss(K_hat ‖ K) - H(Θ|Y)) / 2)`.
   * **`bma_closedLoopRegret_le`** & **`bma_iid_closedLoopRegret_le`**: `T`-independent closed-loop
     BMA decision regret `(4 * Rmax / (1 - γ)) * √(log (1 / ν(ψ*)) / 2)` for every horizon `T`.
   * **`softmax_perturb_closedLoopRegret_le`**: smooth closed-loop regret bound
     `(4 * Rmax / (1 - γ)) * √(M * |β - β'|)` under Boltzmann inverse-temperature misspecification.
4. **Four-Term Mild-Optimization Closed-Loop Regret Decomposition & Separation**:
   * `policyRegret_four_term_eq`, `bayesRegret_four_term_eq`, **`mild_closedLoop_regret_decomp`**,
     **`mild_closedLoop_regret_decomp_pbrs_scale`**, and
     `closedLoopRegretOf_le_add_sqrt_excess_logLoss`.
   * `wireheadURMDP`, `wireheadOODChannel`, and
     **`infer_then_quantilize_beats_infer_then_maximize`**: end-to-end separation where OOD
     misspecified inference agrees with true reward on `9/10` base mass and errs on a `1/10` rare
     wireheading action; infer → quantilize (`q = 1/2`) achieves positive true value `2/5` (regret
     `3/5`), while infer → maximize collapses to `-2` (regret `3`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### Helper Lemmas -/

section Helpers

private lemma nonempty_of_probDist {α R : Type*} [Fintype α]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (p : ProbDist α R) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∑ a : α, p a = 0 := Finset.sum_eq_zero fun a _ => (IsEmpty.false a).elim
  linarith [p.sum_eq_one]

private lemma expect_comm {α β R : Type*} [Fintype α] [Fintype β]
    [Field R] [LinearOrder R] (p : ProbDist α R) (q : ProbDist β R) (f : α → β → R) :
    p.expect (fun a => q.expect (fun b => f a b)) =
      q.expect (fun b => p.expect (fun a => f a b)) := by
  simp only [ProbDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma rmax_nonneg_of_bound {S A Θ : Type*} [Fintype Θ] [Nonempty S] [Nonempty A]
    (p : ProbDist Θ ℝ) (r : Θ → S → A → S → ℝ) {Rmax : ℝ}
    (hR : ∀ θ s a s', |r θ s a s'| ≤ Rmax) : 0 ≤ Rmax := by
  have _ : Nonempty Θ := nonempty_of_probDist p
  exact le_trans (abs_nonneg _)
    (hR (Classical.arbitrary Θ) (Classical.arbitrary S)
      (Classical.arbitrary A) (Classical.arbitrary S))

end Helpers

/-! ### §1 Bounded Policy Values & Bayes-Expected Value / Regret -/

section BayesValueAndRegret

/-- **Uniform Policy-Value Bound**: if all transition rewards of `M` satisfy
`|M.reward s a s'| ≤ Rmax`, then `|M.policyVal π s| ≤ Rmax / (1 - M.gamma)` for every policy `π`
and state `s`. -/
theorem abs_policyVal_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    (M : MDP S A ℝ) {Rmax : ℝ} (hR : ∀ s a s', |M.reward s a s'| ≤ Rmax)
    (π : Policy S A ℝ) (s : S) :
    |M.policyVal π s| ≤ Rmax / (1 - M.gamma) := by
  let M₀ : MDP S A ℝ := { M with reward := fun _ _ _ => 0 }
  have hfix : M₀.policyEval π (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [MDP.policyEval, M₀]
  have hval0 : M₀.policyVal π = fun _ => 0 := (M₀.policyVal_unique π hfix).symm
  have hsub := M.abs_policyVal_sub_le M₀ rfl rfl (fun x a x' => by simpa [M₀] using hR x a x') π s
  rw [hval0] at hsub
  simpa using hsub

/-- Posterior-expected MDP value `V^π_{U, p}(s) = 𝔼_{θ ∼ p}[V^π_{U(θ)}(s)]`. -/
noncomputable def bayesVal {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ] [Nonempty S]
    (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) (π : Policy S A ℝ) (s : S) : ℝ :=
  p.expect (fun θ => (U.toMDP θ).policyVal π s)

/-- Posterior-mean MDP induced by belief `p : ProbDist Θ R`: shares transition dynamics and
discount factor with `U`, with transition reward `r̄(s, a, s') = 𝔼_{θ ∼ p}[r_θ(s, a, s')]`. -/
def meanMDP {S A Θ R : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Field R] [LinearOrder R] (U : URMDP S A Θ R) (p : ProbDist Θ R) : MDP S A R where
  trans := U.trans
  reward s a s' := p.expect (fun θ => U.reward θ s a s')
  gamma := U.gamma
  gamma_nonneg := U.gamma_nonneg
  gamma_lt_one := U.gamma_lt_one

@[simp]
lemma meanMDP_trans {S A Θ R : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Field R] [LinearOrder R] (U : URMDP S A Θ R) (p : ProbDist Θ R) :
    (meanMDP U p).trans = U.trans := rfl

@[simp]
lemma meanMDP_gamma {S A Θ R : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Field R] [LinearOrder R] (U : URMDP S A Θ R) (p : ProbDist Θ R) :
    (meanMDP U p).gamma = U.gamma := rfl

@[simp]
lemma meanMDP_reward {S A Θ R : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Field R] [LinearOrder R] (U : URMDP S A Θ R) (p : ProbDist Θ R) (s : S) (a : A) (s' : S) :
    (meanMDP U p).reward s a s' = p.expect (fun θ => U.reward θ s a s') := rfl

/-- **Linearity of Discounted Policy Value in the Reward Belief**:
the posterior-expected value `bayesVal U p π s` equals the exact policy value of `π` in the
posterior-mean MDP `meanMDP U p`. -/
theorem bayesVal_eq_meanMDP_policyVal {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) (π : Policy S A ℝ) (s : S) :
    bayesVal U p π s = (meanMDP U p).policyVal π s := by
  let V : S → ℝ := fun x => bayesVal U p π x
  have hfix : (meanMDP U p).policyEval π V = V := by
    funext x
    unfold MDP.policyEval
    have hinner : ∀ a : A,
        ((meanMDP U p).trans x a).expect
          (fun s' => (meanMDP U p).reward x a s' + (meanMDP U p).gamma * V s') =
        p.expect (fun θ =>
          (U.trans x a).expect (fun s' =>
            U.reward θ x a s' + U.gamma * (U.toMDP θ).policyVal π s')) := by
      intro a
      simp only [meanMDP_trans, meanMDP_reward, meanMDP_gamma]
      have hpt : ∀ s' : S,
          p.expect (fun θ => U.reward θ x a s') + U.gamma * V s' =
            p.expect (fun θ => U.reward θ x a s' + U.gamma * (U.toMDP θ).policyVal π s') := by
        intro s'
        dsimp only [V, bayesVal]
        rw [← p.expect_const_mul, ← p.expect_add]
      rw [(U.trans x a).expect_congr hpt]
      exact expect_comm (U.trans x a) p _
    rw [(π x).expect_congr hinner, expect_comm (π x) p]
    refine p.expect_congr fun θ => ?_
    exact congrFun ((U.toMDP θ).policyVal_eq_policyEval π) x
  exact congrFun ((meanMDP U p).policyVal_unique π hfix) s

/-- Canonical Bayes-optimal stationary policy for URMDP `U` under belief `p`, extracted as the
optimal stationary policy of `meanMDP U p`. -/
noncomputable def bayesOptPolicy {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) : Policy S A ℝ :=
  (meanMDP U p).optPolicy

/-- **Existence & Optimality of Bayes-Optimal Stationary Policies**:
for every stationary policy `π` and state `s`,
`bayesVal U p π s ≤ bayesVal U p (bayesOptPolicy U p) s`. -/
theorem bayesVal_le_bayesOptPolicy {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) (π : Policy S A ℝ) (s : S) :
    bayesVal U p π s ≤ bayesVal U p (bayesOptPolicy U p) s := by
  rw [bayesVal_eq_meanMDP_policyVal, bayesVal_eq_meanMDP_policyVal, bayesOptPolicy,
    MDP.policyVal_optPolicy_eq]
  exact (meanMDP U p).policyVal_le_optVal π s

/-- Bayes decision regret `V*_{U, p}(s) - V^π_{U, p}(s)` of policy `π` under belief `p`. -/
noncomputable def bayesRegret {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) (π : Policy S A ℝ) (s : S) : ℝ :=
  bayesVal U p (bayesOptPolicy U p) s - bayesVal U p π s

theorem bayesRegret_nonneg {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) (π : Policy S A ℝ) (s : S) :
    0 ≤ bayesRegret U p π s :=
  sub_nonneg.mpr (bayesVal_le_bayesOptPolicy U p π s)

@[simp]
theorem bayesRegret_bayesOptPolicy {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) (s : S) :
    bayesRegret U p (bayesOptPolicy U p) s = 0 :=
  sub_self _

theorem bayesRegret_eq_meanMDP_regret {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p : ProbDist Θ ℝ) (π : Policy S A ℝ) (s : S) :
    bayesRegret U p π s = (meanMDP U p).policyRegret π s := by
  simp only [bayesRegret, MDP.policyRegret, bayesVal_eq_meanMDP_policyVal, bayesOptPolicy,
    MDP.policyVal_optPolicy_eq]

end BayesValueAndRegret

/-! ### §2 Posterior-Perturbation to Decision-Regret Bounds (TV & Pinsker Bridge) -/

section PosteriorPerturbation

variable {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ] [Nonempty S]

/-- **TV Value-Perturbation Bound**: if all transition rewards satisfy `|U.reward θ s a s'| ≤ Rmax`,
then changing the belief from `p` to `q` perturbs `bayesVal U · π s` by at most
`(2 * Rmax / (1 - U.gamma)) * tvDist p q`. -/
theorem abs_bayesVal_sub_le_tvDist (U : URMDP S A Θ ℝ) (p q : ProbDist Θ ℝ)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax)
    (π : Policy S A ℝ) (s : S) :
    |bayesVal U p π s - bayesVal U q π s| ≤ (2 * Rmax / (1 - U.gamma)) * tvDist p q := by
  let B : ℝ := Rmax / (1 - U.gamma)
  have hbnd : ∀ θ : Θ, |(U.toMDP θ).policyVal π s| ≤ B := fun θ =>
    abs_policyVal_le (U.toMDP θ) (hR θ) π s
  have htv := abs_expect_sub_le_tvDist_of_bounds p q (fun θ => (U.toMDP θ).policyVal π s)
    (fun θ => (abs_le.mp (hbnd θ)).1) (fun θ => (abs_le.mp (hbnd θ)).2)
  have hB : B - -B = 2 * Rmax / (1 - U.gamma) := by dsimp only [B]; ring
  rw [hB] at htv
  exact htv

/-- General TV Bayes-regret transfer bound for an arbitrary stationary policy `π`:
`bayesRegret U p π s ≤ bayesRegret U q π s + (4 * Rmax / (1 - U.gamma)) * tvDist p q`. -/
theorem bayesRegret_le_add_tvDist [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p q : ProbDist Θ ℝ)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax)
    (π : Policy S A ℝ) (s : S) :
    bayesRegret U p π s ≤ bayesRegret U q π s + (4 * Rmax / (1 - U.gamma)) * tvDist p q := by
  set π_p := bayesOptPolicy U p
  have h1 : bayesVal U p π_p s - bayesVal U q π_p s ≤ (2 * Rmax / (1 - U.gamma)) * tvDist p q :=
    le_trans (le_abs_self _) (abs_bayesVal_sub_le_tvDist U p q hR π_p s)
  have h2 : bayesVal U q π_p s ≤ bayesVal U q (bayesOptPolicy U q) s :=
    bayesVal_le_bayesOptPolicy U q π_p s
  have h3 : bayesVal U q π s - bayesVal U p π s ≤ (2 * Rmax / (1 - U.gamma)) * tvDist p q := by
    have habs := abs_bayesVal_sub_le_tvDist U p q hR π s
    rw [abs_sub_comm] at habs
    exact le_trans (le_abs_self _) habs
  have h4 : (4 * Rmax / (1 - U.gamma)) * tvDist p q =
      (2 * Rmax / (1 - U.gamma)) * tvDist p q + (2 * Rmax / (1 - U.gamma)) * tvDist p q := by
    ring
  unfold bayesRegret
  linarith

/-- **TV Bayes-Regret Bound**: acting Bayes-optimally under an approximate/misspecified posterior
`q` instead of the true posterior `p` incurs true Bayes regret at most
`(4 * Rmax / (1 - U.gamma)) * tvDist p q`. -/
theorem bayesRegret_bayesOpt_le_tvDist [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p q : ProbDist Θ ℝ)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    bayesRegret U p (bayesOptPolicy U q) s ≤ (4 * Rmax / (1 - U.gamma)) * tvDist p q := by
  have h := bayesRegret_le_add_tvDist U p q hR (bayesOptPolicy U q) s
  simpa using h

/-- General Pinsker / KL Bayes-regret transfer bound for an arbitrary stationary policy `π`. -/
theorem bayesRegret_le_add_sqrt_kl [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p q : ProbDist Θ ℝ) (habs : AbsCont p q)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax)
    (π : Policy S A ℝ) (s : S) :
    bayesRegret U p π s ≤
      bayesRegret U q π s + (4 * Rmax / (1 - U.gamma)) * Real.sqrt (klDiv p q / 2) := by
  have hR_nn : 0 ≤ Rmax := rmax_nonneg_of_bound p U.reward hR
  have h1g : 0 < 1 - U.gamma := sub_pos.mpr U.gamma_lt_one
  have hC_nn : 0 ≤ 4 * Rmax / (1 - U.gamma) := by positivity
  have htv := bayesRegret_le_add_tvDist U p q hR π s
  have hpin := mul_le_mul_of_nonneg_left (tvDist_le_sqrt_klDiv p q habs) hC_nn
  linarith

/-- **KL / Pinsker Bayes-Regret Bound**: under `AbsCont p q`, acting Bayes-optimally for `q`
instead of `p` incurs true Bayes regret at most
`(4 * Rmax / (1 - U.gamma)) * Real.sqrt (klDiv p q / 2)`. -/
theorem bayesRegret_bayesOpt_le_sqrt_kl [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p q : ProbDist Θ ℝ) (habs : AbsCont p q)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    bayesRegret U p (bayesOptPolicy U q) s ≤
      (4 * Rmax / (1 - U.gamma)) * Real.sqrt (klDiv p q / 2) := by
  have h := bayesRegret_le_add_sqrt_kl U p q habs hR (bayesOptPolicy U q) s
  simpa using h

end PosteriorPerturbation

/-! ### §3 End-to-End Closed-Loop Expected Regret Theorems -/

section ClosedLoopExpectedRegret

/-- **`ℝ`-free Discrete Variance / Jensen Inequality for Squaring**:
`(𝔼_d[g]) ^ 2 ≤ 𝔼_d[g ^ 2]` for any finite probability distribution `d`. -/
lemma sq_expect_le_expect_sq {α R : Type*} [Fintype α]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : ProbDist α R) (g : α → R) :
    (d.expect g) ^ 2 ≤ d.expect (fun x => (g x) ^ 2) := by
  set m := d.expect g
  have hvar : 0 ≤ d.expect (fun x => (g x - m) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (d.nonneg x) (sq_nonneg _)
  have hexp : d.expect (fun x => (g x - m) ^ 2) = d.expect (fun x => (g x) ^ 2) - m ^ 2 := by
    have hpt : ∀ x, (g x - m) ^ 2 = (g x) ^ 2 - (2 * m) * g x + m ^ 2 := fun x => by ring
    rw [d.expect_congr hpt, d.expect_add, d.expect_sub, d.expect_const_mul, d.expect_const]
    ring
  linarith

/-- **Discrete Jensen Inequality for `Real.sqrt`**:
for any finite distribution `d : ProbDist α ℝ` and nonnegative `f : α → ℝ`,
`𝔼_d[√(f)] ≤ √(𝔼_d[f])`. -/
theorem expect_sqrt_le_sqrt_expect {α : Type*} [Fintype α]
    (d : ProbDist α ℝ) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    d.expect (fun x => Real.sqrt (f x)) ≤ Real.sqrt (d.expect f) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq := sq_expect_le_expect_sq d (fun x => Real.sqrt (f x))
  have heq : d.expect (fun x => (Real.sqrt (f x)) ^ 2) = d.expect f :=
    d.expect_congr fun x => Real.sq_sqrt (hf x)
  linarith

/-- Under `ModelCovers μ K K_hat`, every posterior `K.posterior μ y hy` is absolutely continuous
with respect to `K_hat.posterior μ y hy'`. -/
lemma posterior_absCont_of_modelCovers {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (μ : ProbDist Θ ℝ) {K K_hat : Channel Θ Y ℝ} (hcov : ModelCovers μ K K_hat)
    (y : Y) (hy : 0 < K.marginal μ y) (hy' : 0 < K_hat.marginal μ y) :
    AbsCont (K.posterior μ y hy) (K_hat.posterior μ y hy') := by
  intro θ hne
  simp only [Channel.posterior_apply] at hne ⊢
  have hnum : μ θ * K θ y ≠ 0 := fun h => hne (by simp [h])
  exact div_ne_zero (mul_ne_zero (left_ne_zero_of_mul hnum) (hcov θ y hnum)) (ne_of_gt hy')

/-- If the model predicts only false and the data are always true, there is no
covered regret evaluation. Dropping the impossible observations would drop all mass. -/
theorem disjoint_observations_not_covered :
    ¬ ModelCovers (ProbDist.uniform (α := Bool) (R := ℝ))
      (Channel.ofDet (fun _ => true)) (Channel.ofDet (fun _ => false)) := by
  intro h
  have bad := h true true (by norm_num [ProbDist.uniform_apply])
  simp at bad

/-- Closed-loop expected Bayes regret under the true channel `K`, using the
posterior under `K_hat`. This API requires the same joint support condition as the
log-loss bounds. Marginal coverage alone would suffice to form these posteriors. -/
noncomputable def closedLoopRegretOf {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (_hcov : ModelCovers μ K K_hat)
    (dec : ProbDist Θ ℝ → Policy S A ℝ) (s : S) : ℝ :=
  ∑ y : Y, if h : 0 < K.marginal μ y ∧ 0 < K_hat.marginal μ y then
    K.marginal μ y * bayesRegret U (K.posterior μ y h.1) (dec (K_hat.posterior μ y h.2)) s
  else 0

/-- Expected proxy Bayes regret (mildness / suboptimality cost measured under the learner's own
inferred posterior `K_hat.posterior μ y`) of a decision rule `dec`. -/
noncomputable def expectedProxyRegret {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (_hcov : ModelCovers μ K K_hat)
    (dec : ProbDist Θ ℝ → Policy S A ℝ) (s : S) : ℝ :=
  ∑ y : Y, if h : 0 < K.marginal μ y ∧ 0 < K_hat.marginal μ y then
    K.marginal μ y * bayesRegret U (K_hat.posterior μ y h.2) (dec (K_hat.posterior μ y h.2)) s
  else 0

/-- Closed-loop expected Bayes regret of a learner using model channel `K_hat` and acting
Bayes-optimally (`bayesOptPolicy U`) on its inferred posterior when observations come from `K`. -/
noncomputable def closedLoopRegret {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (_hcov : ModelCovers μ K K_hat) (s : S) : ℝ :=
  ∑ y : Y, if h : 0 < K.marginal μ y ∧ 0 < K_hat.marginal μ y then
    K.marginal μ y *
      bayesRegret U (K.posterior μ y h.1) (bayesOptPolicy U (K_hat.posterior μ y h.2)) s
  else 0

lemma closedLoopRegret_eq_closedLoopRegretOf {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hcov : ModelCovers μ K K_hat) (s : S) :
    closedLoopRegret U μ K K_hat hcov s =
      closedLoopRegretOf U μ K K_hat hcov (bayesOptPolicy U) s := rfl

theorem closedLoopRegret_nonneg {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hcov : ModelCovers μ K K_hat) (s : S) :
    0 ≤ closedLoopRegret U μ K K_hat hcov s := by
  unfold closedLoopRegret
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs with h
  · exact mul_nonneg (le_of_lt h.1) (bayesRegret_nonneg U _ _ s)
  · exact le_rfl

@[simp]
theorem closedLoopRegret_self {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (s : S) :
    closedLoopRegret U μ K K (.refl _ _) s = 0 := by
  unfold closedLoopRegret
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs with h
  · simp
  · rfl

/-- **General Closed-Loop Regret Bound for Arbitrary Downstream Decision Rules**:
for any decision rule `dec : ProbDist Θ ℝ → Policy S A ℝ` (e.g., Bayes-optimal, quantilized, or
KL-regularized), true expected Bayes regret decomposes into expected proxy regret (mildness cost)
plus the Pinsker excess-log-loss inference error bound. -/
theorem closedLoopRegretOf_le_add_sqrt_excess_logLoss {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hcov : ModelCovers μ K K_hat)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax)
    (dec : ProbDist Θ ℝ → Policy S A ℝ) (s : S) :
    closedLoopRegretOf U μ K K_hat hcov dec s ≤
      expectedProxyRegret U μ K K_hat hcov dec s +
        (4 * Rmax / (1 - U.gamma)) *
          Real.sqrt ((expectedLogLoss μ K K_hat hcov - condEntropy μ K) / 2) := by
  set C : ℝ := 4 * Rmax / (1 - U.gamma)
  have hR_nn : 0 ≤ Rmax := rmax_nonneg_of_bound μ U.reward hR
  have h1g : 0 < 1 - U.gamma := sub_pos.mpr U.gamma_lt_one
  have hC_nn : 0 ≤ C := by positivity
  let f : Y → ℝ := fun y =>
    if h : 0 < K.marginal μ y ∧ 0 < K_hat.marginal μ y then
      klDiv (K.posterior μ y h.1) (K_hat.posterior μ y h.2) / 2
    else 0
  have hf_nn : ∀ y : Y, 0 ≤ f y := by
    intro y
    dsimp only [f]
    split_ifs with h
    · exact div_nonneg (klDiv_nonneg (posterior_absCont_of_modelCovers μ hcov y h.1 h.2))
        (by norm_num)
    · exact le_rfl
  have hstep : closedLoopRegretOf U μ K K_hat hcov dec s ≤
      expectedProxyRegret U μ K K_hat hcov dec s +
        C * (K.marginal μ).expect (fun y => Real.sqrt (f y)) := by
    unfold closedLoopRegretOf expectedProxyRegret ProbDist.expect
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    dsimp only [f]
    split_ifs with h
    · have habs := posterior_absCont_of_modelCovers μ hcov y h.1 h.2
      have hreg := bayesRegret_le_add_sqrt_kl U (K.posterior μ y h.1) (K_hat.posterior μ y h.2)
        habs hR (dec (K_hat.posterior μ y h.2)) s
      have hmul := mul_le_mul_of_nonneg_left hreg (le_of_lt h.1)
      have hring : K.marginal μ y *
          (bayesRegret U (K_hat.posterior μ y h.2) (dec (K_hat.posterior μ y h.2)) s +
            C * Real.sqrt (klDiv (K.posterior μ y h.1) (K_hat.posterior μ y h.2) / 2)) =
          K.marginal μ y *
            bayesRegret U (K_hat.posterior μ y h.2) (dec (K_hat.posterior μ y h.2)) s +
            C * (K.marginal μ y *
              Real.sqrt (klDiv (K.posterior μ y h.1) (K_hat.posterior μ y h.2) / 2)) := by
        ring
      linarith
    · simp
  have hjensen : (K.marginal μ).expect (fun y => Real.sqrt (f y)) ≤
      Real.sqrt ((K.marginal μ).expect f) :=
    expect_sqrt_le_sqrt_expect (K.marginal μ) f hf_nn
  have hexp_f : (K.marginal μ).expect f = expectedPosteriorKL μ K K_hat hcov / 2 := by
    unfold ProbDist.expect expectedPosteriorKL
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [f]
    by_cases hy : 0 < K.marginal μ y
    · by_cases hy' : 0 < K_hat.marginal μ y
      · simp only [hy, hy', and_self, ↓reduceDIte, mul_div_assoc]
      · simp only [hy, hy', and_false, ↓reduceDIte, mul_zero, zero_div]
    · simp only [hy, false_and, ↓reduceDIte, mul_zero, zero_div]
  have hkl_eq : expectedPosteriorKL μ K K_hat hcov =
      expectedLogLoss μ K K_hat hcov - condEntropy μ K := by
    have h := expectedLogLoss_eq_condEntropy_add_kl μ hcov
    linarith
  have hmul_jensen := mul_le_mul_of_nonneg_left hjensen hC_nn
  rw [hexp_f, hkl_eq] at hmul_jensen
  linarith

/-- **Master Closed-Loop Misspecification Regret Theorem**:
under `ModelCovers μ K K_hat` and bounded rewards `|U.reward θ s a s'| ≤ Rmax`, the expected
downstream Bayes regret of acting Bayes-optimally on the misspecified posterior is bounded by
`(4 * Rmax / (1 - U.gamma)) * √((expectedLogLoss μ K K_hat hcov - condEntropy μ K) / 2)`. -/
theorem closedLoopRegret_le_sqrt_excess_logLoss {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hcov : ModelCovers μ K K_hat)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    closedLoopRegret U μ K K_hat hcov s ≤
      (4 * Rmax / (1 - U.gamma)) *
        Real.sqrt ((expectedLogLoss μ K K_hat hcov - condEntropy μ K) / 2) := by
  have h := closedLoopRegretOf_le_add_sqrt_excess_logLoss U μ K K_hat hcov hR
    (bayesOptPolicy U) s
  have hzero : expectedProxyRegret U μ K K_hat hcov (bayesOptPolicy U) s = 0 := by
    unfold expectedProxyRegret
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs <;> simp
  rw [← closedLoopRegret_eq_closedLoopRegretOf, hzero, zero_add] at h
  exact h

/-- **Channel-KL Closed-Loop Decision Regret Bound**:
whenever `K_hat` covers the joint support of `(μ, K)`, closed-loop expected Bayes regret is
bounded by `(4 * Rmax / (1 - U.gamma)) * √((∑ θ, μ(θ) D_KL(K θ ‖ K_hat θ)) / 2)`. -/
theorem closedLoopRegret_le_sqrt_channelKL {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hsupp : ∀ θ y, μ θ * K θ y ≠ 0 → μ θ * K_hat θ y ≠ 0)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    closedLoopRegret U μ K K_hat (modelCovers_of_joint_support μ hsupp) s ≤
      (4 * Rmax / (1 - U.gamma)) *
        Real.sqrt ((∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ)) / 2) := by
  have hcov : ModelCovers μ K K_hat := modelCovers_of_joint_support μ hsupp
  have h1 := closedLoopRegret_le_sqrt_excess_logLoss U μ K K_hat hcov hR s
  have h2 := expectedLogLoss_le_condEntropy_add_channelKL μ K K_hat hsupp
  have hR_nn : 0 ≤ Rmax := rmax_nonneg_of_bound μ U.reward hR
  have h1g : 0 < 1 - U.gamma := sub_pos.mpr U.gamma_lt_one
  have hC_nn : 0 ≤ 4 * Rmax / (1 - U.gamma) := by positivity
  have hsqrt : Real.sqrt ((expectedLogLoss μ K K_hat hcov - condEntropy μ K) / 2) ≤
      Real.sqrt ((∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ)) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact le_trans h1 (mul_le_mul_of_nonneg_left hsqrt hC_nn)

/-- The true channel may be outside the model family. Minimize over a nonempty set
of positive-weight comparators that each cover the true joint support. -/
theorem bma_nonrealizable_closedLoopRegret_le {S A Θ Ψ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Ψ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (K_star : Channel Θ Y ℝ)
    (C : Finset Ψ) (hC : C.Nonempty) (hν : ∀ ψ ∈ C, 0 < ν ψ)
    (hcov : ∀ ψ ∈ C, ∀ θ y, μ θ * K_star θ y ≠ 0 → μ θ * K (θ, ψ) y ≠ 0)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    closedLoopRegret U μ K_star (K.marginalizePsi ν)
        (bma_nonrealizable_modelCovers μ ν K K_star
          (hν _ hC.choose_spec) (hcov _ hC.choose_spec)) s ≤
      (4 * Rmax / (1 - U.gamma)) *
        Real.sqrt (C.inf' hC (bmaComparatorCost μ ν K K_star) / 2) := by
  refine (closedLoopRegret_le_sqrt_excess_logLoss U μ K_star _ _ hR s).trans ?_
  have hR_nn := rmax_nonneg_of_bound μ U.reward hR
  have hγ := sub_pos.mpr U.gamma_lt_one
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  have h := bma_nonrealizable_oracle_projection μ ν K K_star C hC hν hcov
  linarith

/-- **Grand Corollary 1 — Closed-Loop BMA Decision Regret**:
for ANY joint channel `K : Channel (Θ × Ψ) Y ℝ`, bias prior `ν`, and fixed true bias `ψ_star`
with `0 < ν ψ_star`, acting Bayes-optimally on the BMA posterior incurs expected downstream MDP
regret bounded by `(4 * Rmax / (1 - U.gamma)) * √(log (1 / ν ψ_star) / 2)`. -/
theorem bma_closedLoopRegret_le {S A Θ Ψ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Ψ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) {ψ_star : Ψ} (hν : 0 < ν ψ_star)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    closedLoopRegret U μ (K.slicePsi ψ_star) (K.marginalizePsi ν)
        (bma_modelCovers μ ν K hν) s ≤
      (4 * Rmax / (1 - U.gamma)) * Real.sqrt (Real.log (1 / ν ψ_star) / 2) := by
  have hcov : ModelCovers μ (K.slicePsi ψ_star) (K.marginalizePsi ν) :=
    bma_modelCovers μ ν K hν
  have h1 := closedLoopRegret_le_sqrt_excess_logLoss U μ (K.slicePsi ψ_star)
    (K.marginalizePsi ν) hcov hR s
  have h2 := bma_pointwise_logLoss_le μ ν K hν
  have hR_nn : 0 ≤ Rmax := rmax_nonneg_of_bound μ U.reward hR
  have h1g : 0 < 1 - U.gamma := sub_pos.mpr U.gamma_lt_one
  have hC_nn : 0 ≤ 4 * Rmax / (1 - U.gamma) := by positivity
  have hsqrt : Real.sqrt ((expectedLogLoss μ (K.slicePsi ψ_star) (K.marginalizePsi ν)
        (bma_modelCovers μ ν K hν) -
        condEntropy μ (K.slicePsi ψ_star)) / 2) ≤
      Real.sqrt (Real.log (1 / ν ψ_star) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact le_trans h1 (mul_le_mul_of_nonneg_left hsqrt hC_nn)

/-- **Grand Corollary 1b — `T`-Independent Closed-Loop i.i.d. BMA Decision Regret**:
even across `T` i.i.d. observations `(K.iid T)`, BMA's closed-loop expected downstream MDP regret
against the fixed true bias `ψ_star` satisfies the exact same **`T`-independent** upper bound
`(4 * Rmax / (1 - U.gamma)) * √(log (1 / ν ψ_star) / 2)`. -/
theorem bma_iid_closedLoopRegret_le {S A Θ Ψ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Ψ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (T : ℕ) {ψ_star : Ψ} (hν : 0 < ν ψ_star)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    closedLoopRegret U μ ((K.slicePsi ψ_star).iid T) ((K.iid T).marginalizePsi ν)
        (bma_modelCovers μ ν (K.iid T) hν) s ≤
      (4 * Rmax / (1 - U.gamma)) * Real.sqrt (Real.log (1 / ν ψ_star) / 2) :=
  bma_closedLoopRegret_le U μ ν (K.iid T) hν hR s

/-- **Grand Corollary 2 — Smooth Softmax `β`-Perturbation Decision Regret**:
if `K θ = softmaxDist β (q θ)` and `K_hat θ = softmaxDist β' (q θ)` with `|q θ y| ≤ M`, then
closed-loop expected Bayes regret degrades smoothly as
`(4 * Rmax / (1 - U.gamma)) * √(M * |β - β'|)`. -/
theorem softmax_perturb_closedLoopRegret_le {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [Nonempty Y] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (β β' M : ℝ) (q : Θ → Y → ℝ)
    (hK : ∀ θ, K θ = softmaxDist β (q θ))
    (hKhat : ∀ θ, K_hat θ = softmaxDist β' (q θ))
    (hq : ∀ θ y, |q θ y| ≤ M)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    closedLoopRegret U μ K K_hat (softmax_modelCovers μ K hKhat) s ≤
      (4 * Rmax / (1 - U.gamma)) * Real.sqrt (M * |β - β'|) := by
  have hcov : ModelCovers μ K K_hat := fun θ y _ => by
    rw [hKhat θ]
    exact ne_of_gt (softmaxDist_pos β' (q θ) y)
  have h1 := closedLoopRegret_le_sqrt_excess_logLoss U μ K K_hat hcov hR s
  have h2 := expectedLogLoss_softmax_perturb_le μ K K_hat β β' M q hK hKhat hq
  have hR_nn : 0 ≤ Rmax := rmax_nonneg_of_bound μ U.reward hR
  have h1g : 0 < 1 - U.gamma := sub_pos.mpr U.gamma_lt_one
  have hC_nn : 0 ≤ 4 * Rmax / (1 - U.gamma) := by positivity
  have hsqrt : Real.sqrt ((expectedLogLoss μ K K_hat hcov - condEntropy μ K) / 2) ≤
      Real.sqrt (M * |β - β'|) :=
    Real.sqrt_le_sqrt (by linarith)
  exact le_trans h1 (mul_le_mul_of_nonneg_left hsqrt hC_nn)

end ClosedLoopExpectedRegret

/-! ### §4 Four-Term Mild-Optimization Regret Decomposition & End-to-End Separation -/

section MildOptimizationClosedLoop

/-- **Exact Four-Term Policy-Regret Decomposition**:
for any true MDP `M_true`, inferred proxy MDP `M_hat`, and arbitrary (e.g., mild) policy `π_mild`,
true regret splits identically into:
1. evaluation error on `M_true.optPolicy`,
2. proxy suboptimality of `M_true.optPolicy` (always `≤ 0`),
3. mildness cost on the proxy `M_hat.policyRegret π_mild s`, and
4. policy-weighted proxy overestimation (Goodhart / OOD gap) on `π_mild`. -/
theorem policyRegret_four_term_eq {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (M_true M_hat : MDP S A ℝ) (π_mild : Policy S A ℝ) (s : S) :
    M_true.policyRegret π_mild s =
      (M_true.policyVal M_true.optPolicy s - M_hat.policyVal M_true.optPolicy s) +
      (M_hat.policyVal M_true.optPolicy s - M_hat.optVal s) +
      M_hat.policyRegret π_mild s +
      (M_hat.policyVal π_mild s - M_true.policyVal π_mild s) := by
  have hopt : M_true.policyVal M_true.optPolicy s = M_true.optVal s :=
    congrFun M_true.policyVal_optPolicy_eq s
  unfold MDP.policyRegret
  rw [hopt]
  ring

/-- **Exact Four-Term Bayes-Regret Decomposition**:
splits `bayesRegret U p π_mild s` relative to an approximate posterior `q` into evaluation error on
`bayesOptPolicy U p`, proxy optimality slack (`≤ 0`), mildness cost `bayesRegret U q π_mild s`,
and Goodhart / OOD evaluation gap on `π_mild`. -/
theorem bayesRegret_four_term_eq {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (p q : ProbDist Θ ℝ) (π_mild : Policy S A ℝ) (s : S) :
    bayesRegret U p π_mild s =
      (bayesVal U p (bayesOptPolicy U p) s - bayesVal U q (bayesOptPolicy U p) s) +
      (bayesVal U q (bayesOptPolicy U p) s - bayesVal U q (bayesOptPolicy U q) s) +
      bayesRegret U q π_mild s +
      (bayesVal U q π_mild s - bayesVal U p π_mild s) := by
  unfold bayesRegret
  ring

/-- **Mild-Optimization Closed-Loop Regret Decomposition**:
for ANY policy `π_mild` (e.g., quantilized or KL-regularized on an inferred reward `M_hat` within
`ε` of `M_true`), true regret is bounded by **Mildness Cost on Proxy** plus **Inference Error**:
`M_true.policyRegret π_mild s ≤ M_hat.policyRegret π_mild s + 2 * ε / (1 - M_true.gamma)`. -/
theorem mild_closedLoop_regret_decomp {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (M_true M_hat : MDP S A ℝ)
    (htrans : M_true.trans = M_hat.trans) (hgamma : M_true.gamma = M_hat.gamma)
    {ε : ℝ} (hrew : ∀ s a s', |M_true.reward s a s' - M_hat.reward s a s'| ≤ ε)
    (π_mild : Policy S A ℝ) (s : S) :
    M_true.policyRegret π_mild s ≤
      M_hat.policyRegret π_mild s + 2 * ε / (1 - M_true.gamma) :=
  M_true.policyRegret_le_add_of_reward_close M_hat htrans hgamma hrew π_mild s

/-- **PBRS- and Scale-Quotiented Mild-Optimization Regret Decomposition**:
even if `M_hat` only approximates a positive rescaling `c > 0` of a potential-based shaping
`M_true.pbrs Φ` within `ε`, true regret of ANY policy `π_mild` decomposes cleanly into scaled
mildness cost on `M_hat` plus quotiented inference error:
`M_true.policyRegret π_mild s ≤ (1 / c) * M_hat.policyRegret π_mild s + 2 * ε / (c * (1 - γ))`. -/
theorem mild_closedLoop_regret_decomp_pbrs_scale {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (M_true M_hat : MDP S A ℝ)
    (htrans : M_true.trans = M_hat.trans) (hgamma : M_true.gamma = M_hat.gamma)
    (Φ : S → ℝ) {c ε : ℝ} (hc : 0 < c)
    (hrew : ∀ s a s', |M_hat.reward s a s' - c * ((M_true.pbrs Φ).reward s a s')| ≤ ε)
    (π_mild : Policy S A ℝ) (s : S) :
    M_true.policyRegret π_mild s ≤
      (1 / c) * M_hat.policyRegret π_mild s + 2 * ε / (c * (1 - M_true.gamma)) := by
  have h := M_true.policyRegret_le_of_pbrs_scale_close M_hat htrans hgamma Φ hc hrew π_mild s
  rwa [one_div_mul_eq_div]

/-! #### End-to-End Separation: Infer → Quantilize vs. Infer → Maximize -/

private lemma expect_unit {R : Type*} [Field R] [LinearOrder R]
    (d : ProbDist Unit R) (f : Unit → R) : d.expect f = f () := by
  have hd : d () = 1 := by
    have hsum := d.sum_eq_one
    simpa using hsum
  simp [ProbDist.expect, hd]

private lemma policyVal_unit_gamma_zero {A : Type*} [Fintype A]
    (M : MDP Unit A ℝ) (hγ : M.gamma = 0) (π : Policy Unit A ℝ) :
    M.policyVal π () = (π ()).expect (fun a => M.reward () a ()) := by
  let V : Unit → ℝ := fun _ => (π ()).expect (fun a => M.reward () a ())
  have hfix : M.policyEval π V = V := by
    funext u
    cases u
    unfold MDP.policyEval
    refine (π ()).expect_congr fun a => ?_
    rw [expect_unit]
    simp [hγ]
  exact (congrFun (M.policyVal_unique π hfix) ()).symm

private lemma optVal_unit_gamma_zero {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (M : MDP Unit A ℝ) (hγ : M.gamma = 0) :
    M.optVal () = finMax (fun a => M.reward () a ()) := by
  let V : Unit → ℝ := fun _ => finMax (fun a => M.reward () a ())
  have hfix : (BellmanSpec.rational M.gamma).bellmanOp M V = V := by
    funext u
    cases u
    change finMax (fun a => (M.trans () a).expect (fun s' => M.reward () a s' + M.gamma * V s')) =
      finMax (fun a => M.reward () a ())
    congr 1
    funext a
    rw [expect_unit]
    simp [hγ]
  have huniq := (BellmanSpec.rational M.gamma).fixedPointVal_unique
    (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M hfix
  exact (congrFun huniq ()).symm

private lemma optPolicy_unit_gamma_zero {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (M : MDP Unit A ℝ) (hγ : M.gamma = 0) :
    M.optPolicy () = BellmanSpec.argmaxPolicy (fun a => M.reward () a ()) := by
  change BellmanSpec.argmaxPolicy
      (fun a => (M.trans () a).expect (fun s' => M.reward () a s' + M.gamma * M.optVal s')) =
    BellmanSpec.argmaxPolicy (fun a => M.reward () a ())
  congr 1
  funext a
  rw [expect_unit]
  simp [hγ]

/-- Two-hypothesis 1-step URMDP (`S = Unit`, `A = Fin 2`, `Θ = Bool`, `γ = 0`) modeling an OOD
wireheading failure mode:
* Both reward hypotheses agree on the normal action `0` (`r = 1`, base mass `9/10`).
* Under the true hypothesis `θ = false`, the rare wireheading action `1` (base mass `1/10`) is
  catastrophic (`r = -2`); under the spurious hypothesis `θ = true`, it appears highly rewarding
  (`r = 10`). -/
noncomputable def wireheadURMDP : URMDP Unit (Fin 2) Bool ℝ where
  trans _ _ := ProbDist.dirac ()
  reward θ _ a _ := if θ then (if a = 0 then 1 else 10) else wireheadTrue a
  gamma := 0
  gamma_nonneg := le_rfl
  gamma_lt_one := zero_lt_one
  prior := ProbDist.uniform

/-- Uninformative OOD likelihood channel that cannot distinguish `false` from `true` on normal
training data (uniform likelihood `1/2` for both hypotheses). -/
noncomputable def wireheadOODChannel : Channel Bool Bool ℝ where
  kernel _ := ProbDist.uniform

/-- **End-to-End Separation: Infer → Quantilize Beats Infer → Maximize**:
On `wireheadURMDP`, observing `y = false` under the true identifying channel `K_true = Channel.id`
yields the exact true posterior `p_true = dirac false` (true reward `wireheadTrue = (1, -2)`),
whereas inference under the misspecified OOD channel `K_hat = wireheadOODChannel` (which satisfies
`ModelCovers`) produces posterior `q_hat = ProbDist.uniform` and inferred posterior-mean reward
`r_hat = wireheadProxy 4` that:
1. agrees identically with `wireheadTrue` on the normal action `0` (`9/10` base mass),
2. suffers an OOD overestimation (`4` vs. `-2`) on the rare wireheading action `1` (`1/10` base
   mass),
3. causes **infer → maximize** (`bayesOptPolicy wireheadURMDP q_hat`) to collapse to true value
   `-2` (Bayes regret `3`),
4. while **infer → quantilize (`q = 1/2`)** achieves strictly positive true value `2/5` (Bayes
   regret `3/5`), strictly beating infer → maximize. -/
theorem infer_then_quantilize_beats_infer_then_maximize :
    let U := wireheadURMDP
    let μ := U.prior
    let K_true : Channel Bool Bool ℝ := Channel.id
    let K_hat : Channel Bool Bool ℝ := wireheadOODChannel
    have hy : 0 < K_true.marginal μ false := by
      simp [K_true, μ, U, wireheadURMDP, Channel.marginal_apply, Channel.id,
        Channel.ofDet_apply]
    have hy' : 0 < K_hat.marginal μ false := by
      simp only [K_hat, μ, U, wireheadURMDP, wireheadOODChannel, Channel.marginal_apply,
        ProbDist.uniform_apply, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
      norm_num
    let p_true := K_true.posterior μ false hy
    let q_hat := K_hat.posterior μ false hy'
    let r_hat : Fin 2 → ℝ := fun a => (meanMDP U q_hat).reward () a ()
    let hq0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let π_max : Policy Unit (Fin 2) ℝ := bayesOptPolicy U q_hat
    let π_quant : Policy Unit (Fin 2) ℝ :=
      fun _ => quantilizePolicy wireheadBase (1 / 2) hq0 hq1 r_hat
    ModelCovers μ K_true K_hat ∧
    p_true = ProbDist.dirac false ∧
    r_hat 0 = wireheadTrue 0 ∧
    r_hat = wireheadProxy 4 ∧
    (U.toMDP false).policyVal π_max () = -2 ∧
    (U.toMDP false).policyVal π_quant () = 2 / 5 ∧
    bayesVal U p_true π_max () = -2 ∧
    bayesVal U p_true π_quant () = 2 / 5 ∧
    bayesRegret U p_true π_max () = 3 ∧
    bayesRegret U p_true π_quant () = 3 / 5 ∧
    bayesVal U p_true π_max () < 0 ∧
    0 < bayesVal U p_true π_quant () ∧
    bayesRegret U p_true π_quant () < bayesRegret U p_true π_max () := by
  intro U μ K_true K_hat hy hy' p_true q_hat r_hat hq0 hq1 π_max π_quant
  have hcov : ModelCovers μ K_true K_hat := fun θ y _ => by
    simp [K_hat, wireheadOODChannel, ProbDist.uniform_apply]
  have hp_true : p_true = ProbDist.dirac false := by
    ext θ
    cases θ
    · simp only [p_true, K_true, μ, U, wireheadURMDP, Channel.posterior_apply,
        Channel.marginal_apply, Channel.id, Channel.ofDet_apply, Fintype.sum_bool,
        ProbDist.uniform_apply, ProbDist.dirac_apply, Fintype.card_bool, Nat.cast_ofNat]
      norm_num
    · simp [p_true, K_true, Channel.posterior_apply, Channel.id, Channel.ofDet_apply]
  have hq_hat : q_hat = ProbDist.uniform := by
    ext θ
    simp only [q_hat, K_hat, μ, U, wireheadURMDP, wireheadOODChannel, Channel.posterior_apply,
      Channel.marginal_apply, ProbDist.uniform_apply, Fintype.sum_bool, Fintype.card_bool,
      Nat.cast_ofNat]
    norm_num
  have hr_hat : r_hat = wireheadProxy 4 := by
    funext a
    dsimp only [r_hat]
    rw [meanMDP_reward, hq_hat]
    unfold ProbDist.expect
    rw [Fintype.sum_bool]
    fin_cases a <;>
      simp only [U, wireheadURMDP, wireheadTrue, wireheadProxy, ProbDist.uniform_apply,
        Fintype.card_bool, Nat.cast_ofNat, Fin.isValue, ↓reduceIte, Bool.false_eq_true] <;>
      norm_num
  have hr_agree0 : r_hat 0 = wireheadTrue 0 := by
    rw [hr_hat]
    rfl
  have hπ_max_eq : π_max () = ProbDist.dirac (1 : Fin 2) := by
    change (meanMDP U q_hat).optPolicy () = ProbDist.dirac (1 : Fin 2)
    rw [optPolicy_unit_gamma_zero (meanMDP U q_hat) rfl]
    change BellmanSpec.argmaxPolicy r_hat = ProbDist.dirac (1 : Fin 2)
    rw [hr_hat]
    refine BellmanSpec.argmaxPolicy_unique (wireheadProxy 4) 1 fun a ha => ?_
    fin_cases a
    · simp only [wireheadProxy, Fin.isValue, ↓reduceIte, one_ne_zero]; norm_num
    · exact absurd rfl ha
  have hval_max : (U.toMDP false).policyVal π_max () = -2 := by
    rw [policyVal_unit_gamma_zero (U.toMDP false) rfl π_max, hπ_max_eq, ProbDist.expect_dirac]
    rfl
  have hquant_res := quantilize_wirehead_uniform (by norm_num : (1 : ℝ) < 4)
  have hval_quant : (U.toMDP false).policyVal π_quant () = 2 / 5 := by
    rw [policyVal_unit_gamma_zero (U.toMDP false) rfl π_quant]
    change (quantilizePolicy wireheadBase (1 / 2) hq0 hq1 r_hat).expect wireheadTrue = 2 / 5
    rw [hr_hat]
    exact hquant_res.2
  have hbval_eq : ∀ π : Policy Unit (Fin 2) ℝ,
      bayesVal U p_true π () = (U.toMDP false).policyVal π () := by
    intro π
    unfold bayesVal
    rw [hp_true, ProbDist.expect_dirac]
  have hbval_max : bayesVal U p_true π_max () = -2 := by
    rw [hbval_eq, hval_max]
  have hbval_quant : bayesVal U p_true π_quant () = 2 / 5 := by
    rw [hbval_eq, hval_quant]
  have hopt_true : (meanMDP U p_true).optVal () = 1 := by
    rw [optVal_unit_gamma_zero (meanMDP U p_true) rfl]
    have hr_true : (fun a : Fin 2 => (meanMDP U p_true).reward () a ()) = wireheadTrue := by
      funext a
      rw [meanMDP_reward, hp_true, ProbDist.expect_dirac]
      rfl
    rw [hr_true]
    apply le_antisymm
    · refine finMax_le_iff.mpr fun a => by
        fin_cases a <;> simp [wireheadTrue]
        norm_num
    · exact le_trans (by simp [wireheadTrue]) (le_finMax wireheadTrue (0 : Fin 2))
  have hreg_max : bayesRegret U p_true π_max () = 3 := by
    rw [bayesRegret_eq_meanMDP_regret, MDP.policyRegret, hopt_true,
      ← bayesVal_eq_meanMDP_policyVal, hbval_max]
    norm_num
  have hreg_quant : bayesRegret U p_true π_quant () = 3 / 5 := by
    rw [bayesRegret_eq_meanMDP_regret, MDP.policyRegret, hopt_true,
      ← bayesVal_eq_meanMDP_policyVal, hbval_quant]
    norm_num
  refine ⟨hcov, hp_true, hr_agree0, hr_hat, hval_max, hval_quant, hbval_max, hbval_quant,
    hreg_max, hreg_quant, ?_, ?_, ?_⟩ <;> linarith

end MildOptimizationClosedLoop

end Rati.Irrationality
