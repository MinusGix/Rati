/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.StochasticGames

/-!
# Computable `ℚ`-Exact Infra-Bayesian Stochastic Games & Robust MDPs

This module combines our `ℝ`-free Infra-Bayesian `sa`-measure theory
(`Rati.Cartesian.InfraBayesian`, `Rati.LogicalInduction.EquilibriumDynamics`) with our computable
Shapley discounted stochastic game solver (`Rati.LogicalInduction.StochasticGames`) to establish a
**100% `ℝ`-free, executable rational theory of Infra-Bayesian / Robust Stochastic Games** over `ℚ`:

## Main Results

1. **§1 General `sa`-Measure Contraction & Infra-Bayesian Stochastic Games**:
   * Contraction and shift-monotonicity bounds for **general affine `sa`-measures** (`AMeasure S`
     with sub-unit mass `∑ s', m s' ≤ 1` and arbitrary affine offset `b : ℚ`):
     `aMeasure_abs_eval_sub_le` (`|μ.eval V₁ - μ.eval V₂| ≤ μ.mass * D ≤ D`),
     `aMeasure_eval_le_add`, `infraDist_abs_eval_sub_le`, and `infraDist_eval_le_add`.
   * `InfraStochasticGame S A B`: finite discounted zero-sum stochastic game with rectangular
     Knightian transition uncertainty `trans : S → A → B → InfraDist S` supporting BOTH crisp
     probability credal sets (`IsCrispProbGame`) and arbitrary sub-unit affine `sa`-measures!
   * `infraStagePayoff`, `infraStageGame`, `infraEvalOp`, `infraMixEvalOp`, and `sRectEvalOp`:
     exact `γ`-contraction (`abs_infraEvalOp_sub_le`), monotonicity + shift bound
     (`infraEvalOp_le_add`), worst-case Nature attainment (`infraEvalOp_eq_inf_nature`), randomized
     Nature domination (`infraEvalOp_le_infraMixEvalOp`), and `s`-rectangular vs `(s,a,b)`-
     rectangular inequality (`infraEvalOp_le_sRectEvalOp`).
   * `infraNSHorizonVal`: finite-horizon `H`-step robust discounted value against arbitrary
     non-stationary Markov policies.

2. **§2 Approximate Infra-Shapley Saddle Points & Multi-Stage Optimality over `ℚ`**:
   * `IsApproxInfraShapleySaddle G δ V π₁ π₂`.
   * **`approxInfraShapleySaddle_nsHorizon_upper`** &
     **`approxInfraShapleySaddle_nsHorizon_lower`**: multi-stage optimality over EVERY horizon `H`
     against ALL non-stationary Markov deviations.
   * **`approxInfraShapleySaddle_fixedPoint_upper`** &
     **`approxInfraShapleySaddle_fixedPoint_lower`**: exact `δ / (1 - γ)` optimality against EVERY
     stationary policy fixed point `W = infraEvalOp ... W`.
   * **`approxInfraShapleySaddle_value_unique`**: approximate value uniqueness
     `|V₁ s - V₂ s| ≤ (δ₁ + δ₂) / (1 - γ)`.

3. **§3 Computable `ℚ`-Exact MWU Value Iteration for Infra-Stochastic Games**:
   * `infraInexactVI`, `infraInexactVI_step_contraction`, `infraInexactVI_diff_bound`,
     `infraInexactVI_produces_approxInfraShapleySaddle`.
   * `infraShapleyMwuVI`, `infraShapleyMwuPol₁`, `infraShapleyMwuPol₂`: 100% computable rational
     value iteration reusing `StochasticGames.mwuSolveZeroSum`.
   * **`infra_shapley_computable_eps_optimal_rat`**: explicit computable `(α, k, H₀)` yielding
     rational stationary policies `(π₁, π₂)` that are `ε`-optimal across ALL horizons `H ≥ H₀`
     against ALL non-stationary deviations and `(ε / 4)`-optimal against ALL stationary policy
     fixed points!

4. **§4 Concrete Rectangular Benchmark & Non-Rectangular Dynamic-Inconsistency Separation**:
   * `twoStateInfraGame`: concrete 2-state Knightian stochastic game with non-singleton transition
     credal sets and exact rational `0`-Infra-Shapley saddle point `V(true) = 4/5`, `V(false) = 4`
     verified directly in Lean's kernel (`twoStateInfraGame_exact_saddle`).
   * **`nonRectangular_dynamic_inconsistency`**: explicit 2-step finite state/action transition
     problem with a *coupled* (non-rectangular) Knightian Nature set where the ex-ante optimal
     policy (`Risky` in both branches, value `1/2`) strictly differs from the unique
     backward-induction / time-consistent policy (`Safe` in both branches, value `0`), even over
     all randomized policies!
-/

namespace Rati.LogicalInduction.InfraStochastic

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction.Online
  Rati.LogicalInduction.ReflectiveOracle Rati.LogicalInduction.EquilibriumDynamics
  Rati.LogicalInduction.StochasticGames

/-! ## §1 General `sa`-Measure Contraction & Infra-Bayesian Stochastic Games -/

section AMeasureBounds

variable {S : Type} [Fintype S]

/-- **Exact `sa`-Measure Lipschitz Contraction (`aMeasure_abs_eval_sub_le`)**:
The affine offset `μ.b` cancels identically, yielding
`|μ.eval V₁ - μ.eval V₂| ≤ μ.mass * D` for every `μ : AMeasure S`! -/
theorem aMeasure_abs_eval_sub_le (μ : AMeasure S) (V₁ V₂ : S → ℚ) {D : ℚ}
    (hD : ∀ s, |V₁ s - V₂ s| ≤ D) :
    |μ.eval V₁ - μ.eval V₂| ≤ μ.mass * D := by
  unfold AMeasure.eval AMeasure.mass
  have hsub : (∑ s : S, μ.m s * V₁ s) + μ.b - ((∑ s : S, μ.m s * V₂ s) + μ.b) =
      ∑ s : S, μ.m s * (V₁ s - V₂ s) := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hsub]
  calc |∑ s : S, μ.m s * (V₁ s - V₂ s)|
      ≤ ∑ s : S, |μ.m s * (V₁ s - V₂ s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : S, μ.m s * D := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (μ.m_nonneg s)]
        exact mul_le_mul_of_nonneg_left (hD s) (μ.m_nonneg s)
    _ = (∑ s : S, μ.m s) * D := (Finset.sum_mul _ _ _).symm

/-- Sub-unit `sa`-measure contraction: if `μ.mass ≤ 1` and `0 ≤ D`, then
`|μ.eval V₁ - μ.eval V₂| ≤ D`. -/
theorem aMeasure_abs_eval_sub_le_of_mass_le_one (μ : AMeasure S) (hm : μ.mass ≤ 1)
    (V₁ V₂ : S → ℚ) {D : ℚ} (hD0 : 0 ≤ D) (hD : ∀ s, |V₁ s - V₂ s| ≤ D) :
    |μ.eval V₁ - μ.eval V₂| ≤ D := by
  calc |μ.eval V₁ - μ.eval V₂|
      ≤ μ.mass * D := aMeasure_abs_eval_sub_le μ V₁ V₂ hD
    _ ≤ 1 * D := mul_le_mul_of_nonneg_right hm hD0
    _ = D := one_mul D

/-- Monotonicity + shift bound for any `sa`-measure `μ`: if `∀ s, W₁ s ≤ W₂ s + C`, then
`μ.eval W₁ ≤ μ.eval W₂ + μ.mass * C`. -/
theorem aMeasure_eval_le_add (μ : AMeasure S) {W₁ W₂ : S → ℚ} {C : ℚ}
    (hW : ∀ s, W₁ s ≤ W₂ s + C) :
    μ.eval W₁ ≤ μ.eval W₂ + μ.mass * C := by
  have h1 : μ.eval W₁ ≤ μ.eval (fun s => W₂ s + C) := μ.eval_mono hW
  rw [μ.eval_add_const W₂ C] at h1
  exact h1

/-- Non-expansiveness of `InfraDist.eval` for any credal family of sub-unit `sa`-measures
(including arbitrary nonzero affine offsets `b : ℚ`!). -/
theorem infraDist_abs_eval_sub_le (Θ : InfraDist S) (hm : ∀ i, (Θ.val i).mass ≤ 1)
    (V₁ V₂ : S → ℚ) {D : ℚ} (hD0 : 0 ≤ D) (hD : ∀ s, |V₁ s - V₂ s| ≤ D) :
    |Θ.eval V₁ - Θ.eval V₂| ≤ D := by
  rw [abs_le]
  constructor
  · obtain ⟨i₁, hi₁⟩ := Θ.eval_exists V₁
    have h1 := Θ.eval_le V₂ i₁
    have h2 := (abs_le.mp
      (aMeasure_abs_eval_sub_le_of_mass_le_one (Θ.val i₁) (hm i₁) V₁ V₂ hD0 hD)).1
    linarith
  · obtain ⟨i₂, hi₂⟩ := Θ.eval_exists V₂
    have h1 := Θ.eval_le V₁ i₂
    have h2 := (abs_le.mp
      (aMeasure_abs_eval_sub_le_of_mass_le_one (Θ.val i₂) (hm i₂) V₁ V₂ hD0 hD)).2
    linarith

/-- Monotonicity + shift bound for `InfraDist.eval`: if every `sa`-measure has `mass ≤ 1`,
`0 ≤ C`, and `∀ s, W₁ s ≤ W₂ s + C`, then `Θ.eval W₁ ≤ Θ.eval W₂ + C`. -/
theorem infraDist_eval_le_add (Θ : InfraDist S) (hm : ∀ i, (Θ.val i).mass ≤ 1)
    {W₁ W₂ : S → ℚ} {C : ℚ} (hC0 : 0 ≤ C) (hW : ∀ s, W₁ s ≤ W₂ s + C) :
    Θ.eval W₁ ≤ Θ.eval W₂ + C := by
  obtain ⟨i₂, hi₂⟩ := Θ.eval_exists W₂
  have h1 : Θ.eval W₁ ≤ (Θ.val i₂).eval W₁ := Θ.eval_le W₁ i₂
  have h2 : (Θ.val i₂).eval W₁ ≤ (Θ.val i₂).eval W₂ + (Θ.val i₂).mass * C :=
    aMeasure_eval_le_add (Θ.val i₂) hW
  have h3 : (Θ.val i₂).mass * C ≤ 1 * C := mul_le_mul_of_nonneg_right (hm i₂) hC0
  linarith

end AMeasureBounds

section InfraGameDefs

/-- A finite discounted two-player zero-sum **Infra-Bayesian Stochastic Game** over `ℚ` with
rectangular Knightian transition uncertainty `trans : S → A → B → InfraDist S`.
Supports both crisp probability credal sets (`mass = 1, b = 0`) and general sub-unit affine
`sa`-measures (`mass ≤ 1`, arbitrary `b : ℚ`)! -/
structure InfraStochasticGame (S A B : Type) [Fintype S] where
  /-- Player 1's immediate stage reward `reward s a b` (Player 2 receives `-reward s a b`). -/
  reward : S → A → B → ℚ
  /-- Rectangular Knightian transition uncertainty `trans s a b : InfraDist S`. -/
  trans : S → A → B → InfraDist S
  /-- Every transition `sa`-measure has sub-unit total mass `∑ s', m s' ≤ 1`. -/
  trans_mass_le_one : ∀ s a b (i : (trans s a b).Idx), ((trans s a b).val i).mass ≤ 1
  /-- Rational discount factor `γ ∈ [0, 1)`. -/
  γ : ℚ
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

variable {S A B : Type} [Fintype S] [Fintype A] [Fintype B]

/-- Predicate characterizing crisp probability-measure transitions (`mass = 1 ∧ b = 0`). -/
def InfraStochasticGame.IsCrispProbGame (G : InfraStochasticGame S A B) : Prop :=
  ∀ s a b (i : (G.trans s a b).Idx), ((G.trans s a b).val i).IsProb

/-- Embed any sharp `StochasticGame S A B` as a singleton crisp `InfraStochasticGame S A B`. -/
def InfraStochasticGame.ofStochasticGame (G : StochasticGame S A B) :
    InfraStochasticGame S A B where
  reward := G.reward
  trans s a b := InfraDist.singleton (AMeasure.ofWeights (G.trans s a b) (G.trans_isMixed s a b).1)
  trans_mass_le_one s a b _ := by
    change ∑ s' : S, G.trans s a b s' ≤ 1
    exact le_of_eq (G.trans_isMixed s a b).2
  γ := G.γ
  γ_nonneg := G.γ_nonneg
  γ_lt_one := G.γ_lt_one

/-- Continuation-adjusted Infra-Bellman stage payoff:
`r(s, a, b) + γ * (G.trans s a b).eval V`. -/
def infraStagePayoff (G : InfraStochasticGame S A B) (V : S → ℚ) (s : S) (a : A) (b : B) : ℚ :=
  G.reward s a b + G.γ * (G.trans s a b).eval V

/-- Zero-sum stage bimatrix game induced by continuation value `V` at state `s`. -/
def infraStageGame (G : InfraStochasticGame S A B) (V : S → ℚ) (s : S) : BimatrixGame A B :=
  zeroSumGame (infraStagePayoff G V s)

/-- 3-level evaluation under mixed policies `(π₁, π₂)` with `(s, a, b)`-rectangular worst-case
Nature: `∑_a π₁(s, a) ∑_b π₂(s, b) (r(s, a, b) + γ * (G.trans s a b).eval V)`. -/
def infraEvalOp (G : InfraStochasticGame S A B) (π₁ : S → A → ℚ) (π₂ : S → B → ℚ)
    (V : S → ℚ) (s : S) : ℚ :=
  eu₁ (infraStageGame G V s) (π₁ s) (π₂ s)

/-- Evaluation under an explicit randomized Nature strategy `lam a b ∈ Δ_{(G.trans s a b).Idx}`
formed via `infraMix`. -/
def infraMixEvalOp (G : InfraStochasticGame S A B) (π₁ : S → A → ℚ) (π₂ : S → B → ℚ)
    (s : S) (lam : (a : A) → (b : B) → (G.trans s a b).Idx → ℚ)
    (hlam : ∀ a b i, 0 ≤ lam a b i) (V : S → ℚ) : ℚ :=
  ∑ a : A, π₁ s a * ∑ b : B, π₂ s b *
    (G.reward s a b + G.γ * (infraMix (G.trans s a b) (lam a b) (hlam a b)).eval V)

/-- **Randomized Nature Domination**: worst-case `infraEvalOp` is bounded above by EVERY
randomized Nature mixture `infraMixEvalOp`. -/
theorem infraEvalOp_le_infraMixEvalOp (G : InfraStochasticGame S A B)
    {π₁ : S → A → ℚ} {π₂ : S → B → ℚ} (hπ₁ : ∀ s, IsMixed (π₁ s)) (hπ₂ : ∀ s, IsMixed (π₂ s))
    (s : S) (lam : (a : A) → (b : B) → (G.trans s a b).Idx → ℚ)
    (hlam : ∀ a b, IsMixed (lam a b)) (V : S → ℚ) :
    infraEvalOp G π₁ π₂ V s ≤ infraMixEvalOp G π₁ π₂ s lam (fun a b => (hlam a b).1) V := by
  unfold infraEvalOp eu₁ eu₁Pure infraStageGame zeroSumGame infraStagePayoff infraMixEvalOp
  dsimp only
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((hπ₁ s).1 a)
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ((hπ₂ s).1 b)
  have hle := infraEval_le_infraMix (G.trans s a b) (hlam a b) V
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle G.γ_nonneg)

/-- **Worst-Case Nature Attainment**: at every state `s` and continuation `V`, there exists a
deterministic worst-case Nature choice `iStar a b : (G.trans s a b).Idx` attaining
`infraEvalOp G π₁ π₂ V s` identically! -/
theorem infraEvalOp_eq_inf_nature (G : InfraStochasticGame S A B)
    (π₁ : S → A → ℚ) (π₂ : S → B → ℚ) (V : S → ℚ) (s : S) :
    ∃ iStar : (a : A) → (b : B) → (G.trans s a b).Idx,
      infraEvalOp G π₁ π₂ V s =
        ∑ a : A, π₁ s a * ∑ b : B, π₂ s b *
          (G.reward s a b + G.γ * ((G.trans s a b).val (iStar a b)).eval V) := by
  classical
  have hex : ∀ a b, ∃ i : (G.trans s a b).Idx,
      (G.trans s a b).eval V = ((G.trans s a b).val i).eval V :=
    fun a b => (G.trans s a b).eval_exists V
  refine ⟨fun a b => Classical.choose (hex a b), ?_⟩
  unfold infraEvalOp eu₁ eu₁Pure infraStageGame zeroSumGame infraStagePayoff
  dsimp only
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  congr 1
  exact Classical.choose_spec (hex a b)

/-- **`s`-Rectangular (Mixed-Action Worst-Case Nature) Evaluation**:
When a state `s` shares a single Knightian Nature index `I` across all action pairs `(a, b)`,
Nature must pick `i : I` BEFORE `(a, b)` are sampled from `(π₁ s, π₂ s)`. -/
def sRectEvalOp {I : Type} [Fintype I] [Nonempty I]
    (r : A → B → ℚ) (γ : ℚ) (μ : I → A → B → AMeasure S)
    (σ₁ : A → ℚ) (σ₂ : B → ℚ) (V : S → ℚ) : ℚ :=
  finMin (fun i : I => ∑ a : A, σ₁ a * ∑ b : B, σ₂ b * (r a b + γ * (μ i a b).eval V))

/-- **Randomization Advantage (`(s, a, b)`-Rectangular ≤ `s`-Rectangular)**:
When Nature must commit to `i : I` before observing `(a, b)`, Player 1's guaranteed value
`sRectEvalOp` is weakly higher than per-`(a, b)` worst-case Nature evaluation! -/
theorem infraEvalOp_le_sRectEvalOp {I : Type} [Fintype I] [Nonempty I]
    (r : A → B → ℚ) {γ : ℚ} (hγ : 0 ≤ γ) (μ : I → A → B → AMeasure S)
    {σ₁ : A → ℚ} {σ₂ : B → ℚ} (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) (V : S → ℚ) :
    (∑ a : A, σ₁ a * ∑ b : B, σ₂ b * (r a b + γ * finMin (fun i : I => (μ i a b).eval V))) ≤
      sRectEvalOp r γ μ σ₁ σ₂ V := by
  unfold sRectEvalOp
  rw [le_finMin_iff]
  intro i
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hσ₁.1 a)
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hσ₂.1 b)
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (finMin_le (fun j : I => (μ j a b).eval V) i) hγ)

/-- Non-stationary `H`-step robust discounted value `infraNSHorizonVal` under arbitrary
time-varying Markov policies `π₁ : ℕ → S → A → ℚ` and `π₂ : ℕ → S → B → ℚ`. -/
def infraNSHorizonVal (G : InfraStochasticGame S A B)
    (π₁ : ℕ → S → A → ℚ) (π₂ : ℕ → S → B → ℚ) : ℕ → S → ℚ
  | 0, _ => 0
  | H + 1, s =>
      infraEvalOp G (π₁ 0) (π₂ 0)
        (infraNSHorizonVal G (fun t => π₁ (t + 1)) (fun t => π₂ (t + 1)) H) s

/-- Stationary `H`-step robust discounted value. -/
def infraHorizonVal (G : InfraStochasticGame S A B) (π₁ : S → A → ℚ) (π₂ : S → B → ℚ)
    (H : ℕ) (s : S) : ℚ :=
  infraNSHorizonVal G (fun _ => π₁) (fun _ => π₂) H s

omit [Fintype A] [Fintype B] in
/-- **Exact `γ`-Contraction of `infraStagePayoff`** in continuation value `V` (works for general
sub-unit affine `sa`-measures with arbitrary offsets `b : ℚ`!). -/
theorem abs_infraStagePayoff_sub_le [Nonempty S] (G : InfraStochasticGame S A B)
    (V₁ V₂ : S → ℚ) {D : ℚ} (hD : ∀ s, |V₁ s - V₂ s| ≤ D) (s : S) (a : A) (b : B) :
    |infraStagePayoff G V₁ s a b - infraStagePayoff G V₂ s a b| ≤ G.γ * D := by
  have hD0 : 0 ≤ D := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact le_trans (abs_nonneg _) (hD s₀)
  unfold infraStagePayoff
  have hsub :
      (G.reward s a b + G.γ * (G.trans s a b).eval V₁) -
      (G.reward s a b + G.γ * (G.trans s a b).eval V₂) =
      G.γ * ((G.trans s a b).eval V₁ - (G.trans s a b).eval V₂) := by ring
  rw [hsub, abs_mul, abs_of_nonneg G.γ_nonneg]
  exact mul_le_mul_of_nonneg_left
    (infraDist_abs_eval_sub_le (G.trans s a b) (G.trans_mass_le_one s a b) V₁ V₂ hD0 hD)
    G.γ_nonneg

/-- **Exact `γ`-Contraction of `eu₁ (infraStageGame G V s)`** in continuation value `V`. -/
theorem abs_eu₁_infraStageGame_sub_le [Nonempty S] (G : InfraStochasticGame S A B)
    (V₁ V₂ : S → ℚ) {D : ℚ} (hD : ∀ s, |V₁ s - V₂ s| ≤ D) (s : S)
    {σ₁ : A → ℚ} {σ₂ : B → ℚ} (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) :
    |eu₁ (infraStageGame G V₁ s) σ₁ σ₂ - eu₁ (infraStageGame G V₂ s) σ₁ σ₂| ≤ G.γ * D := by
  unfold eu₁ eu₁Pure infraStageGame zeroSumGame
  dsimp only
  have hsub :
      (∑ a : A, σ₁ a * ∑ b : B, σ₂ b * infraStagePayoff G V₁ s a b) -
      (∑ a : A, σ₁ a * ∑ b : B, σ₂ b * infraStagePayoff G V₂ s a b) =
      ∑ a : A, σ₁ a * ∑ b : B, σ₂ b *
        (infraStagePayoff G V₁ s a b - infraStagePayoff G V₂ s a b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsub]
  calc |∑ a : A, σ₁ a * ∑ b : B, σ₂ b *
          (infraStagePayoff G V₁ s a b - infraStagePayoff G V₂ s a b)|
      ≤ ∑ a : A, |σ₁ a * ∑ b : B, σ₂ b *
          (infraStagePayoff G V₁ s a b - infraStagePayoff G V₂ s a b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : A, σ₁ a * (G.γ * D) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hσ₁.1 a)]
        refine mul_le_mul_of_nonneg_left ?_ (hσ₁.1 a)
        calc |∑ b : B, σ₂ b * (infraStagePayoff G V₁ s a b - infraStagePayoff G V₂ s a b)|
            ≤ ∑ b : B, |σ₂ b * (infraStagePayoff G V₁ s a b - infraStagePayoff G V₂ s a b)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : B, σ₂ b * (G.γ * D) := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [abs_mul, abs_of_nonneg (hσ₂.1 b)]
              exact mul_le_mul_of_nonneg_left
                (abs_infraStagePayoff_sub_le G V₁ V₂ hD s a b) (hσ₂.1 b)
          _ = (∑ b : B, σ₂ b) * (G.γ * D) := (Finset.sum_mul _ _ _).symm
          _ = G.γ * D := by rw [hσ₂.2, one_mul]
    _ = (∑ a : A, σ₁ a) * (G.γ * D) := (Finset.sum_mul _ _ _).symm
    _ = G.γ * D := by rw [hσ₁.2, one_mul]

/-- **Exact `γ`-Contraction of `infraEvalOp`** in continuation value `V`. -/
theorem abs_infraEvalOp_sub_le [Nonempty S] (G : InfraStochasticGame S A B)
    {π₁ : S → A → ℚ} {π₂ : S → B → ℚ} (hπ₁ : ∀ s, IsMixed (π₁ s)) (hπ₂ : ∀ s, IsMixed (π₂ s))
    (V₁ V₂ : S → ℚ) {D : ℚ} (hD : ∀ s, |V₁ s - V₂ s| ≤ D) (s : S) :
    |infraEvalOp G π₁ π₂ V₁ s - infraEvalOp G π₁ π₂ V₂ s| ≤ G.γ * D :=
  abs_eu₁_infraStageGame_sub_le G V₁ V₂ hD s (hπ₁ s) (hπ₂ s)

/-- **Monotonicity + Shift Bound for `infraEvalOp`**:
If `0 ≤ C` and `∀ s', W₁ s' ≤ W₂ s' + C`, then
`infraEvalOp G π₁ π₂ W₁ s ≤ infraEvalOp G π₁ π₂ W₂ s + G.γ * C`! -/
theorem infraEvalOp_le_add (G : InfraStochasticGame S A B)
    {π₁ : S → A → ℚ} {π₂ : S → B → ℚ} (hπ₁ : ∀ s, IsMixed (π₁ s)) (hπ₂ : ∀ s, IsMixed (π₂ s))
    {W₁ W₂ : S → ℚ} {C : ℚ} (hC0 : 0 ≤ C) (hW : ∀ s', W₁ s' ≤ W₂ s' + C) (s : S) :
    infraEvalOp G π₁ π₂ W₁ s ≤ infraEvalOp G π₁ π₂ W₂ s + G.γ * C := by
  unfold infraEvalOp eu₁ eu₁Pure infraStageGame zeroSumGame infraStagePayoff
  dsimp only
  have hstep : ∀ a b,
      G.reward s a b + G.γ * (G.trans s a b).eval W₁ ≤
      (G.reward s a b + G.γ * (G.trans s a b).eval W₂) + G.γ * C := fun a b => by
    have hinf := infraDist_eval_le_add (G.trans s a b) (G.trans_mass_le_one s a b) hC0 hW
    nlinarith [G.γ_nonneg]
  calc ∑ a : A, π₁ s a * ∑ b : B, π₂ s b * (G.reward s a b + G.γ * (G.trans s a b).eval W₁)
      ≤ ∑ a : A, π₁ s a * ∑ b : B, π₂ s b *
          ((G.reward s a b + G.γ * (G.trans s a b).eval W₂) + G.γ * C) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep a b) ((hπ₂ s).1 b))
          ((hπ₁ s).1 a)
    _ = (∑ a : A, π₁ s a * ∑ b : B, π₂ s b *
          (G.reward s a b + G.γ * (G.trans s a b).eval W₂)) + G.γ * C := by
        have hinner : ∀ a : A,
            ∑ b : B, π₂ s b * ((G.reward s a b + G.γ * (G.trans s a b).eval W₂) + G.γ * C) =
            (∑ b : B, π₂ s b * (G.reward s a b + G.γ * (G.trans s a b).eval W₂)) + G.γ * C := by
          intro a
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hπ₂ s).2, one_mul]
        simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hπ₁ s).2, one_mul]

/-- Pointwise monotonicity of `infraEvalOp` in continuation value `V`. -/
theorem infraEvalOp_mono (G : InfraStochasticGame S A B)
    {π₁ : S → A → ℚ} {π₂ : S → B → ℚ} (hπ₁ : ∀ s, IsMixed (π₁ s)) (hπ₂ : ∀ s, IsMixed (π₂ s))
    {W₁ W₂ : S → ℚ} (hW : ∀ s', W₁ s' ≤ W₂ s') (s : S) :
    infraEvalOp G π₁ π₂ W₁ s ≤ infraEvalOp G π₁ π₂ W₂ s := by
  have h := infraEvalOp_le_add G hπ₁ hπ₂ (W₁ := W₁) (W₂ := W₂) (C := 0) le_rfl
    (fun s' => by linarith [hW s']) s
  linarith

end InfraGameDefs

/-! ## §2 Approximate Infra-Shapley Saddle Points & Multi-Stage Optimality over `ℚ` -/

section InfraShapleySaddle

variable {S A B : Type} [Fintype S] [Fintype A] [Fintype B]

/-- **`δ`-Approximate Infra-Shapley Saddle Point (`IsApproxInfraShapleySaddle`)**:
A rational value vector `V : S → ℚ` and stationary Markov policies `(π₁, π₂)` such that at every
state `s : S`, `(π₁ s, π₂ s)` is a `δ`-saddle point of `infraStageGame G V s` with value `V s`! -/
def IsApproxInfraShapleySaddle (G : InfraStochasticGame S A B) (δ : ℚ) (V : S → ℚ)
    (π₁ : S → A → ℚ) (π₂ : S → B → ℚ) : Prop :=
  (∀ s, IsMixed (π₁ s)) ∧
  (∀ s, IsMixed (π₂ s)) ∧
  (∀ s (σ₁' : A → ℚ), IsMixed σ₁' → eu₁ (infraStageGame G V s) σ₁' (π₂ s) ≤ V s + δ) ∧
  (∀ s (σ₂' : B → ℚ), IsMixed σ₂' → V s - δ ≤ eu₁ (infraStageGame G V s) (π₁ s) σ₂')

/-- Any `IsApproxInfraShapleySaddle` on a nonempty state space automatically has `0 ≤ δ`. -/
theorem IsApproxInfraShapleySaddle.delta_nonneg [Nonempty S] {G : InfraStochasticGame S A B}
    {δ : ℚ} {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxInfraShapleySaddle G δ V π₁ π₂) : 0 ≤ δ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have h1 := hsad.2.2.1 s₀ (π₁ s₀) (hsad.1 s₀)
  have h2 := hsad.2.2.2 s₀ (π₂ s₀) (hsad.2.1 s₀)
  linarith

/-- **Finite-Horizon Upper Optimality against ALL Non-Stationary Deviations**:
Under `IsApproxInfraShapleySaddle G δ V π₁ π₂`, NO non-stationary Player-1 policy `π₁'` can exceed
`V s + δ * geomSum γ H + γ^H * Vmax` against stationary `π₂`! -/
theorem approxInfraShapleySaddle_nsHorizon_upper [Nonempty S] (G : InfraStochasticGame S A B)
    {δ : ℚ} {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxInfraShapleySaddle G δ V π₁ π₂)
    {Vmax : ℚ} (hVmax : ∀ s, |V s| ≤ Vmax)
    (π₁' : ℕ → S → A → ℚ) (hπ₁' : ∀ t s, IsMixed (π₁' t s)) (H : ℕ) (s : S) :
    infraNSHorizonVal G π₁' (fun _ => π₂) H s ≤
      V s + δ * geomSum G.γ H + G.γ ^ H * Vmax := by
  have hδ0 : 0 ≤ δ := hsad.delta_nonneg
  have hVmax0 : 0 ≤ Vmax := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact le_trans (abs_nonneg _) (hVmax s₀)
  induction H generalizing π₁' s with
  | zero =>
    simp only [infraNSHorizonVal, geomSum_zero, mul_zero, add_zero, pow_zero, one_mul]
    have hb := (abs_le.mp (hVmax s)).1
    linarith
  | succ H ih =>
    unfold infraNSHorizonVal
    have hgeom_nn : 0 ≤ geomSum G.γ H :=
      Finset.sum_nonneg fun t _ => pow_nonneg G.γ_nonneg t
    have hC0 : 0 ≤ δ * geomSum G.γ H + G.γ ^ H * Vmax :=
      add_nonneg (mul_nonneg hδ0 hgeom_nn) (mul_nonneg (pow_nonneg G.γ_nonneg H) hVmax0)
    have hprev : ∀ s', infraNSHorizonVal G (fun t => π₁' (t + 1)) (fun _ => π₂) H s' ≤
        V s' + (δ * geomSum G.γ H + G.γ ^ H * Vmax) := fun s' => by
      have h := ih (fun t => π₁' (t + 1)) (fun t => hπ₁' (t + 1)) s'
      linarith
    have hmon := infraEvalOp_le_add G (hπ₁' 0) hsad.2.1 hC0 hprev s
    have hbell : infraEvalOp G (π₁' 0) π₂ V s ≤ V s + δ := hsad.2.2.1 s (π₁' 0 s) (hπ₁' 0 s)
    rw [geomSum_succ, pow_succ]
    linarith

/-- **Finite-Horizon Lower Optimality against ALL Non-Stationary Deviations**:
Under `IsApproxInfraShapleySaddle G δ V π₁ π₂`, stationary `π₁` guarantees at least
`V s - δ * geomSum γ H - γ^H * Vmax` against EVERY non-stationary Player-2 policy `π₂'`! -/
theorem approxInfraShapleySaddle_nsHorizon_lower [Nonempty S] (G : InfraStochasticGame S A B)
    {δ : ℚ} {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxInfraShapleySaddle G δ V π₁ π₂)
    {Vmax : ℚ} (hVmax : ∀ s, |V s| ≤ Vmax)
    (π₂' : ℕ → S → B → ℚ) (hπ₂' : ∀ t s, IsMixed (π₂' t s)) (H : ℕ) (s : S) :
    V s - δ * geomSum G.γ H - G.γ ^ H * Vmax ≤
      infraNSHorizonVal G (fun _ => π₁) π₂' H s := by
  have hδ0 : 0 ≤ δ := hsad.delta_nonneg
  have hVmax0 : 0 ≤ Vmax := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact le_trans (abs_nonneg _) (hVmax s₀)
  induction H generalizing π₂' s with
  | zero =>
    simp only [infraNSHorizonVal, geomSum_zero, mul_zero, sub_zero, pow_zero, one_mul]
    have hb := (abs_le.mp (hVmax s)).2
    linarith
  | succ H ih =>
    unfold infraNSHorizonVal
    have hgeom_nn : 0 ≤ geomSum G.γ H :=
      Finset.sum_nonneg fun t _ => pow_nonneg G.γ_nonneg t
    have hC0 : 0 ≤ δ * geomSum G.γ H + G.γ ^ H * Vmax :=
      add_nonneg (mul_nonneg hδ0 hgeom_nn) (mul_nonneg (pow_nonneg G.γ_nonneg H) hVmax0)
    have hprev : ∀ s', V s' ≤
        infraNSHorizonVal G (fun _ => π₁) (fun t => π₂' (t + 1)) H s' +
          (δ * geomSum G.γ H + G.γ ^ H * Vmax) := fun s' => by
      have h := ih (fun t => π₂' (t + 1)) (fun t => hπ₂' (t + 1)) s'
      linarith
    have hmon := infraEvalOp_le_add G hsad.1 (hπ₂' 0) hC0 hprev s
    have hbell : V s - δ ≤ infraEvalOp G π₁ (π₂' 0) V s := hsad.2.2.2 s (π₂' 0 s) (hπ₂' 0 s)
    rw [geomSum_succ, pow_succ]
    linarith

/-- **Exact Stationary Fixed-Point Upper Optimality**:
If `W = infraEvalOp G π₁' π₂ W` is the exact infinite-horizon rational value of ANY stationary
deviation `π₁'` against `π₂`, then `∀ s, W s ≤ V s + δ / (1 - G.γ)`! -/
theorem approxInfraShapleySaddle_fixedPoint_upper [Nonempty S] (G : InfraStochasticGame S A B)
    {δ : ℚ} {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxInfraShapleySaddle G δ V π₁ π₂)
    {π₁' : S → A → ℚ} (hπ₁' : ∀ s, IsMixed (π₁' s))
    {W : S → ℚ} (hW : ∀ s, W s = infraEvalOp G π₁' π₂ W s) (s : S) :
    W s ≤ V s + δ / (1 - G.γ) := by
  have hδ0 : 0 ≤ δ := hsad.delta_nonneg
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  set M0 := finMax (fun s' : S => W s' - V s')
  set M := max 0 M0
  have hM0 : 0 ≤ M := le_max_left 0 M0
  have hle : ∀ s', W s' ≤ V s' + M := fun s' => by
    have h1 := le_finMax (fun u : S => W u - V u) s'
    have h2 : M0 ≤ M := le_max_right 0 M0
    linarith
  rcases le_or_gt M0 0 with hneg | hpos
  · have hMz : M = 0 := max_eq_left hneg
    have hdiv_nn : 0 ≤ δ / (1 - G.γ) := div_nonneg hδ0 h1γ.le
    linarith [hle s]
  · obtain ⟨sMax, hsMax⟩ := finMax_exists (fun s' : S => W s' - V s')
    have hMeq : M = W sMax - V sMax := by
      dsimp only [M]
      rw [max_eq_right hpos.le]
      exact hsMax
    have hstep : W sMax ≤ V sMax + δ + G.γ * M := by
      rw [hW sMax]
      have hmon := infraEvalOp_le_add G hπ₁' hsad.2.1 hM0 hle sMax
      have hbell : infraEvalOp G π₁' π₂ V sMax ≤ V sMax + δ :=
        hsad.2.2.1 sMax (π₁' sMax) (hπ₁' sMax)
      linarith
    have hM_le : (1 - G.γ) * M ≤ δ := by linarith
    have hM_div : M ≤ δ / (1 - G.γ) := (le_div_iff₀ h1γ).mpr (by linarith)
    linarith [hle s]

/-- **Exact Stationary Fixed-Point Lower Optimality**:
If `W = infraEvalOp G π₁ π₂' W` is the exact infinite-horizon rational value of ANY stationary
deviation `π₂'` against `π₁`, then `∀ s, V s - δ / (1 - G.γ) ≤ W s`! -/
theorem approxInfraShapleySaddle_fixedPoint_lower [Nonempty S] (G : InfraStochasticGame S A B)
    {δ : ℚ} {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxInfraShapleySaddle G δ V π₁ π₂)
    {π₂' : S → B → ℚ} (hπ₂' : ∀ s, IsMixed (π₂' s))
    {W : S → ℚ} (hW : ∀ s, W s = infraEvalOp G π₁ π₂' W s) (s : S) :
    V s - δ / (1 - G.γ) ≤ W s := by
  have hδ0 : 0 ≤ δ := hsad.delta_nonneg
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  set M0 := finMax (fun s' : S => V s' - W s')
  set M := max 0 M0
  have hM0 : 0 ≤ M := le_max_left 0 M0
  have hle : ∀ s', V s' ≤ W s' + M := fun s' => by
    have h1 := le_finMax (fun u : S => V u - W u) s'
    have h2 : M0 ≤ M := le_max_right 0 M0
    linarith
  rcases le_or_gt M0 0 with hneg | hpos
  · have hMz : M = 0 := max_eq_left hneg
    have hdiv_nn : 0 ≤ δ / (1 - G.γ) := div_nonneg hδ0 h1γ.le
    linarith [hle s]
  · obtain ⟨sMax, hsMax⟩ := finMax_exists (fun s' : S => V s' - W s')
    have hMeq : M = V sMax - W sMax := by
      dsimp only [M]
      rw [max_eq_right hpos.le]
      exact hsMax
    have hstep : V sMax - δ ≤ W sMax + G.γ * M := by
      have hmon := infraEvalOp_le_add G hsad.1 hπ₂' hM0 hle sMax
      have hbell : V sMax - δ ≤ infraEvalOp G π₁ π₂' V sMax :=
        hsad.2.2.2 sMax (π₂' sMax) (hπ₂' sMax)
      rw [← hW sMax] at hmon
      linarith
    have hM_le : (1 - G.γ) * M ≤ δ := by linarith
    have hM_div : M ≤ δ / (1 - G.γ) := (le_div_iff₀ h1γ).mpr (by linarith)
    linarith [hle s]

/-- **Approximate Value Uniqueness / Stability of the Infra-Shapley Value over `ℚ`**:
Any two approximate Infra-Shapley saddle points `(δ₁, V₁)` and `(δ₂, V₂)` satisfy
`|V₁ s - V₂ s| ≤ (δ₁ + δ₂) / (1 - G.γ)` at every state `s : S`! -/
theorem approxInfraShapleySaddle_value_unique [Nonempty S] (G : InfraStochasticGame S A B)
    {δ₁ δ₂ : ℚ} {V₁ V₂ : S → ℚ} {π₁ π₁' : S → A → ℚ} {π₂ π₂' : S → B → ℚ}
    (h1 : IsApproxInfraShapleySaddle G δ₁ V₁ π₁ π₂)
    (h2 : IsApproxInfraShapleySaddle G δ₂ V₂ π₁' π₂') (s : S) :
    |V₁ s - V₂ s| ≤ (δ₁ + δ₂) / (1 - G.γ) := by
  set D := finMax (fun s' : S => |V₁ s' - V₂ s'|)
  obtain ⟨sMax, hsMax⟩ := finMax_exists (fun s' : S => |V₁ s' - V₂ s'|)
  have hD : ∀ s', |V₁ s' - V₂ s'| ≤ D := fun s' => le_finMax (fun u : S => |V₁ u - V₂ u|) s'
  have hup : V₁ sMax - V₂ sMax ≤ δ₁ + δ₂ + G.γ * D := by
    have ha := h1.2.2.2 sMax (π₂' sMax) (h2.2.1 sMax)
    have hb := h2.2.2.1 sMax (π₁ sMax) (h1.1 sMax)
    have hc := (abs_le.mp
      (abs_eu₁_infraStageGame_sub_le G V₁ V₂ hD sMax (h1.1 sMax) (h2.2.1 sMax))).2
    linarith
  have hlo : V₂ sMax - V₁ sMax ≤ δ₁ + δ₂ + G.γ * D := by
    have ha := h2.2.2.2 sMax (π₂ sMax) (h1.2.1 sMax)
    have hb := h1.2.2.1 sMax (π₁' sMax) (h2.1 sMax)
    have hc := (abs_le.mp
      (abs_eu₁_infraStageGame_sub_le G V₁ V₂ hD sMax (h2.1 sMax) (h1.2.1 sMax))).1
    linarith
  have hD_le : D ≤ δ₁ + δ₂ + G.γ * D := by
    have hDeq : D = |V₁ sMax - V₂ sMax| := hsMax
    conv_lhs => rw [hDeq]
    rw [abs_le]; constructor <;> linarith
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  have hD_div : D ≤ (δ₁ + δ₂) / (1 - G.γ) := (le_div_iff₀ h1γ).mpr (by linarith)
  exact le_trans (hD s) hD_div

end InfraShapleySaddle

/-! ## §3 Computable `ℚ`-Exact MWU Value Iteration for Infra-Stochastic Games -/

section ComputableInfraShapleyMWU

variable {S A B : Type} [Fintype S] [Fintype A] [Fintype B]

/-- Generic inexact Infra-Shapley value iteration starting from `V₀ = 0`, using a stage-game
saddle solver `solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)`. -/
def infraInexactVI (G : InfraStochasticGame S A B)
    (solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)) : ℕ → S → ℚ
  | 0, _ => 0
  | n + 1, s =>
      let V := infraInexactVI G solve n
      let p := solve V s
      eu₁ (infraStageGame G V s) p.1 p.2

/-- A stage-game solver is `α`-accurate if at every state `s` and continuation `V`, it outputs a
mixed pair `(σ₁, σ₂)` forming an `α`-saddle point of `infraStageGame G V s`. -/
def IsInfraStageSaddleSolver (G : InfraStochasticGame S A B) (α : ℚ)
    (solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)) : Prop :=
  ∀ (V : S → ℚ) (s : S),
    let p := solve V s
    IsMixed p.1 ∧ IsMixed p.2 ∧
    (∀ σ₁' : A → ℚ, IsMixed σ₁' →
      eu₁ (infraStageGame G V s) σ₁' p.2 ≤ eu₁ (infraStageGame G V s) p.1 p.2 + α) ∧
    (∀ σ₂' : B → ℚ, IsMixed σ₂' →
      eu₁ (infraStageGame G V s) p.1 p.2 - α ≤ eu₁ (infraStageGame G V s) p.1 σ₂')

/-- **Single-Step Inexact Infra-Bellman Contraction**. -/
theorem infraInexactVI_step_contraction [Nonempty S] (G : InfraStochasticGame S A B) {α : ℚ}
    {solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)} (hsol : IsInfraStageSaddleSolver G α solve)
    (n : ℕ) {D : ℚ}
    (hD : ∀ s, |infraInexactVI G solve (n + 1) s - infraInexactVI G solve n s| ≤ D) (s : S) :
    |infraInexactVI G solve (n + 2) s - infraInexactVI G solve (n + 1) s| ≤ G.γ * D + 2 * α := by
  set Vn := infraInexactVI G solve n
  set Vn1 := infraInexactVI G solve (n + 1)
  have h0 := hsol Vn s
  have h1 := hsol Vn1 s
  set σ₁ := (solve Vn s).1
  set σ₂ := (solve Vn s).2
  set τ₁ := (solve Vn1 s).1
  set τ₂ := (solve Vn1 s).2
  have hval1 : Vn1 s = eu₁ (infraStageGame G Vn s) σ₁ σ₂ := rfl
  have hval2 : infraInexactVI G solve (n + 2) s = eu₁ (infraStageGame G Vn1 s) τ₁ τ₂ := rfl
  rw [hval2, abs_le]
  constructor
  · have ha : Vn1 s - α ≤ eu₁ (infraStageGame G Vn s) σ₁ τ₂ := by
      rw [hval1]; exact h0.2.2.2 τ₂ h1.2.1
    have hb : eu₁ (infraStageGame G Vn1 s) σ₁ τ₂ ≤ eu₁ (infraStageGame G Vn1 s) τ₁ τ₂ + α :=
      h1.2.2.1 σ₁ h0.1
    have hc := (abs_le.mp (abs_eu₁_infraStageGame_sub_le G Vn1 Vn hD s h0.1 h1.2.1)).1
    linarith
  · have ha : eu₁ (infraStageGame G Vn1 s) τ₁ τ₂ - α ≤ eu₁ (infraStageGame G Vn1 s) τ₁ σ₂ :=
      h1.2.2.2 σ₂ h0.2.1
    have hb : eu₁ (infraStageGame G Vn s) τ₁ σ₂ ≤ Vn1 s + α := by
      rw [hval1]; exact h0.2.2.1 τ₁ h1.1
    have hc := (abs_le.mp (abs_eu₁_infraStageGame_sub_le G Vn1 Vn hD s h1.1 h0.2.1)).2
    linarith

/-- **Multi-Step Inexact Infra-VI Convergence Bound** (handles general nonzero affine offsets `b`
via `Rmax` bounding `|infraStagePayoff G 0 s a b|`). -/
theorem infraInexactVI_diff_bound [Nonempty S] (G : InfraStochasticGame S A B) {α Rmax : ℚ}
    (hRmax : ∀ s a b, |infraStagePayoff G (fun _ => 0) s a b| ≤ Rmax)
    {solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)} (hsol : IsInfraStageSaddleSolver G α solve)
    (k : ℕ) (s : S) :
    |infraInexactVI G solve (k + 1) s - infraInexactVI G solve k s| ≤
      G.γ ^ k * Rmax + 2 * α * geomSum G.γ k := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, one_mul, geomSum_zero, mul_zero, add_zero]
    have hV0 : infraInexactVI G solve 0 s = 0 := rfl
    rw [hV0, sub_zero]
    have h0 := hsol (fun _ => 0) s
    change |eu₁ (infraStageGame G (fun _ => 0) s)
      (solve (fun _ => 0) s).1 (solve (fun _ => 0) s).2| ≤ Rmax
    unfold eu₁ eu₁Pure infraStageGame zeroSumGame
    dsimp only
    calc |∑ a : A, (solve (fun _ => 0) s).1 a *
            ∑ b : B, (solve (fun _ => 0) s).2 b * infraStagePayoff G (fun _ => 0) s a b|
        ≤ ∑ a : A, |(solve (fun _ => 0) s).1 a *
            ∑ b : B, (solve (fun _ => 0) s).2 b * infraStagePayoff G (fun _ => 0) s a b| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (solve (fun _ => 0) s).1 a * Rmax := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (h0.1.1 a)]
          refine mul_le_mul_of_nonneg_left ?_ (h0.1.1 a)
          calc |∑ b : B, (solve (fun _ => 0) s).2 b * infraStagePayoff G (fun _ => 0) s a b|
              ≤ ∑ b : B, |(solve (fun _ => 0) s).2 b * infraStagePayoff G (fun _ => 0) s a b| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b : B, (solve (fun _ => 0) s).2 b * Rmax := by
                refine Finset.sum_le_sum fun b _ => ?_
                rw [abs_mul, abs_of_nonneg (h0.2.1.1 b)]
                exact mul_le_mul_of_nonneg_left (hRmax s a b) (h0.2.1.1 b)
            _ = (∑ b : B, (solve (fun _ => 0) s).2 b) * Rmax := (Finset.sum_mul _ _ _).symm
            _ = Rmax := by rw [h0.2.1.2, one_mul]
      _ = (∑ a : A, (solve (fun _ => 0) s).1 a) * Rmax := (Finset.sum_mul _ _ _).symm
      _ = Rmax := by rw [h0.1.2, one_mul]
  | succ k ih =>
    have hstep := infraInexactVI_step_contraction G hsol k ih s
    rw [pow_succ, geomSum_succ]
    linarith

/-- **Inexact Infra-VI Produces an Approximate Infra-Shapley Saddle Point**. -/
theorem infraInexactVI_produces_approxInfraShapleySaddle [Nonempty S]
    (G : InfraStochasticGame S A B) {α Rmax : ℚ} (hα : 0 ≤ α)
    (hRmax : ∀ s a b, |infraStagePayoff G (fun _ => 0) s a b| ≤ Rmax)
    {solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)} (hsol : IsInfraStageSaddleSolver G α solve)
    (k : ℕ) :
    let V := infraInexactVI G solve k
    let π₁ := fun s => (solve V s).1
    let π₂ := fun s => (solve V s).2
    IsApproxInfraShapleySaddle G (G.γ ^ k * Rmax + 2 * α / (1 - G.γ) + α) V π₁ π₂ := by
  intro V π₁ π₂
  have hgeom : geomSum G.γ k ≤ 1 / (1 - G.γ) := geomSum_le_inv G.γ_nonneg G.γ_lt_one k
  have hdiff : ∀ s, |infraInexactVI G solve (k + 1) s - V s| ≤
      G.γ ^ k * Rmax + 2 * α / (1 - G.γ) := fun s => by
    have h1 := infraInexactVI_diff_bound G hRmax hsol k s
    have h2 : 2 * α * geomSum G.γ k ≤ 2 * α * (1 / (1 - G.γ)) :=
      mul_le_mul_of_nonneg_left hgeom (by linarith)
    have h3 : 2 * α * (1 / (1 - G.γ)) = 2 * α / (1 - G.γ) := by ring
    linarith
  refine ⟨fun s => (hsol V s).1, fun s => (hsol V s).2.1, fun s σ₁' hσ₁' => ?_,
    fun s σ₂' hσ₂' => ?_⟩
  · have h1 := (hsol V s).2.2.1 σ₁' hσ₁'
    have h2 := (abs_le.mp (hdiff s)).2
    have hval : infraInexactVI G solve (k + 1) s = eu₁ (infraStageGame G V s) (π₁ s) (π₂ s) := rfl
    linarith
  · have h1 := (hsol V s).2.2.2 σ₂' hσ₂'
    have h2 := (abs_le.mp (hdiff s)).1
    have hval : infraInexactVI G solve (k + 1) s = eu₁ (infraStageGame G V s) (π₁ s) (π₂ s) := rfl
    linarith

/-- **100% Computable Rational MWU Infra-Shapley Value Iteration (`infraShapleyMwuVI`)**:
Runs `k` Infra-Bellman sweeps from `V₀ = 0`, solving each Knightian stage game with
`StochasticGames.mwuSolveZeroSum` to accuracy `α`. Completely executable over `ℚ`! -/
def infraShapleyMwuVI (G : InfraStochasticGame S A B) (α : ℚ) (K₁ K₂ : ℕ) : ℕ → S → ℚ :=
  infraInexactVI G (fun V s => mwuSolveZeroSum (infraStageGame G V s) α K₁ K₂)

/-- Computable Player-1 stationary policy extracted after `k` MWU Infra-Shapley sweeps. -/
def infraShapleyMwuPol₁ (G : InfraStochasticGame S A B) (α : ℚ) (K₁ K₂ k : ℕ) (s : S) : A → ℚ :=
  (mwuSolveZeroSum (infraStageGame G (infraShapleyMwuVI G α K₁ K₂ k) s) α K₁ K₂).1

/-- Computable Player-2 stationary policy extracted after `k` MWU Infra-Shapley sweeps. -/
def infraShapleyMwuPol₂ (G : InfraStochasticGame S A B) (α : ℚ) (K₁ K₂ k : ℕ) (s : S) : B → ℚ :=
  (mwuSolveZeroSum (infraStageGame G (infraShapleyMwuVI G α K₁ K₂ k) s) α K₁ K₂).2

/-- **FLAGSHIP COMPUTABLE `ℚ`-EXACT INFRA-SHAPLEY STOCHASTIC GAMES THEOREM
(`infra_shapley_computable_eps_optimal_rat`)**:
For **EVERY** finite discounted Infra-Bayesian stochastic game `G : InfraStochasticGame S A B`
(supporting both crisp Knightian credal sets and general sub-unit affine `sa`-measures!) and
**EVERY** rational tolerance `ε > 0`, there exist explicit computable `(α, k, H₀)` (`0 < α`) such
that the **100% computable** rational value vector `V := infraShapleyMwuVI G α K₁ K₂ k` and
stationary Markov policies `(π₁, π₂) := (infraShapleyMwuPol₁ ..., infraShapleyMwuPol₂ ...)`
satisfy:
1. **`(ε * (1 - G.γ) / 4)`-Approximate Infra-Shapley Saddle Point**,
2. **Stationary Fixed-Point `(ε / 4)`-Optimality** against EVERY exact stationary policy value
   `W = infraEvalOp G π₁' π₂ W` (and symmetrically for Player 2), AND
3. **Finite-Horizon `ε`-Minimax Optimality** across EVERY horizon `H ≥ H₀` and EVERY starting
   state `s : S`, against **ALL** non-stationary time-varying Markov deviations `(π₁', π₂')`! -/
theorem infra_shapley_computable_eps_optimal_rat [Nonempty S] [Nonempty A] [Nonempty B]
    (G : InfraStochasticGame S A B) {ε : ℚ} (hε : 0 < ε)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂) :
    ∃ (α : ℚ) (k H₀ : ℕ), 0 < α ∧
      let V := infraShapleyMwuVI G α K₁ K₂ k
      let π₁ := infraShapleyMwuPol₁ G α K₁ K₂ k
      let π₂ := infraShapleyMwuPol₂ G α K₁ K₂ k
      IsApproxInfraShapleySaddle G (ε * (1 - G.γ) / 4) V π₁ π₂ ∧
      (∀ (π₁' : S → A → ℚ) (W : S → ℚ), (∀ s, IsMixed (π₁' s)) →
        (∀ s, W s = infraEvalOp G π₁' π₂ W s) → ∀ s, W s ≤ V s + ε / 4) ∧
      (∀ (π₂' : S → B → ℚ) (W : S → ℚ), (∀ s, IsMixed (π₂' s)) →
        (∀ s, W s = infraEvalOp G π₁ π₂' W s) → ∀ s, V s - ε / 4 ≤ W s) ∧
      (∀ (H : ℕ), H ≥ H₀ →
        ∀ (π₁' : ℕ → S → A → ℚ) (π₂' : ℕ → S → B → ℚ),
          (∀ t s, IsMixed (π₁' t s)) → (∀ t s, IsMixed (π₂' t s)) →
          ∀ s, infraNSHorizonVal G π₁' (fun _ => π₂) H s -
               infraNSHorizonVal G (fun _ => π₁) π₂' H s ≤ ε) := by
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  let Rmax : ℚ := finMax (fun p : S × A × B => |infraStagePayoff G (fun _ => 0) p.1 p.2.1 p.2.2|)
  have hRmax : ∀ s a b, |infraStagePayoff G (fun _ => 0) s a b| ≤ Rmax := fun s a b =>
    le_finMax (fun p : S × A × B => |infraStagePayoff G (fun _ => 0) p.1 p.2.1 p.2.2|) (s, a, b)
  have hRmax_nn : 0 ≤ Rmax := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    exact le_trans (abs_nonneg _) (hRmax s₀ a₀ b₀)
  let δTarget : ℚ := ε * (1 - G.γ) / 4
  have hδTarget : 0 < δTarget := by positivity
  let α : ℚ := δTarget * (1 - G.γ) / 6
  have hα_pos : 0 < α := by positivity
  have hα_bound : 2 * α / (1 - G.γ) + α ≤ δTarget / 2 := by
    have h1 : 2 * α / (1 - G.γ) = δTarget / 3 := by
      dsimp [α]; field_simp [ne_of_gt h1γ]; ring
    have h2 : α ≤ δTarget / 6 := by
      dsimp [α]
      have h1γ_le1 : 1 - G.γ ≤ 1 := by linarith [G.γ_nonneg]
      nlinarith
    linarith
  obtain ⟨k, hk⟩ :=
    exists_pow_mul_le G.γ_nonneg G.γ_lt_one hRmax_nn (by linarith : 0 < δTarget / 2)
  have hsol : IsInfraStageSaddleSolver G α
      (fun V s => mwuSolveZeroSum (infraStageGame G V s) α K₁ K₂) :=
    fun V s => mwuSolveZeroSum_is_eps_saddle (infraStagePayoff G V s) hα_pos hK₁ hK₂
  have hsad_raw := infraInexactVI_produces_approxInfraShapleySaddle G hα_pos.le hRmax hsol k
  dsimp only at hsad_raw
  have hsad : IsApproxInfraShapleySaddle G δTarget
      (infraShapleyMwuVI G α K₁ K₂ k)
      (infraShapleyMwuPol₁ G α K₁ K₂ k)
      (infraShapleyMwuPol₂ G α K₁ K₂ k) := by
    refine ⟨hsad_raw.1, hsad_raw.2.1, fun s σ₁' hσ₁' => ?_, fun s σ₂' hσ₂' => ?_⟩
    · have h1 := hsad_raw.2.2.1 s σ₁' hσ₁'
      change eu₁ (infraStageGame G (infraShapleyMwuVI G α K₁ K₂ k) s) σ₁'
        (infraShapleyMwuPol₂ G α K₁ K₂ k s) ≤ infraShapleyMwuVI G α K₁ K₂ k s + _ at h1
      linarith
    · have h1 := hsad_raw.2.2.2 s σ₂' hσ₂'
      change infraShapleyMwuVI G α K₁ K₂ k s - _ ≤
        eu₁ (infraStageGame G (infraShapleyMwuVI G α K₁ K₂ k) s)
          (infraShapleyMwuPol₁ G α K₁ K₂ k s) σ₂' at h1
      linarith
  set V := infraShapleyMwuVI G α K₁ K₂ k
  set π₁ := infraShapleyMwuPol₁ G α K₁ K₂ k
  set π₂ := infraShapleyMwuPol₂ G α K₁ K₂ k
  let Vmax : ℚ := finMax (fun s : S => |V s|)
  have hVmax : ∀ s, |V s| ≤ Vmax := fun s => le_finMax (fun u : S => |V u|) s
  have hVmax_nn : 0 ≤ Vmax := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact le_trans (abs_nonneg _) (hVmax s₀)
  obtain ⟨H₀, hH₀⟩ :=
    exists_pow_mul_le G.γ_nonneg G.γ_lt_one hVmax_nn (by linarith : 0 < ε / 4)
  have hδdiv : δTarget / (1 - G.γ) = ε / 4 := by
    dsimp [δTarget]; field_simp [ne_of_gt h1γ]
  refine ⟨α, k, H₀, hα_pos, hsad, ?_, ?_, ?_⟩
  · intro π₁' W hπ₁' hW s
    have h := approxInfraShapleySaddle_fixedPoint_upper G hsad hπ₁' hW s
    rw [hδdiv] at h; exact h
  · intro π₂' W hπ₂' hW s
    have h := approxInfraShapleySaddle_fixedPoint_lower G hsad hπ₂' hW s
    rw [hδdiv] at h; exact h
  · intro H hH π₁' π₂' hπ₁' hπ₂' s
    have hup := approxInfraShapleySaddle_nsHorizon_upper G hsad hVmax π₁' hπ₁' H s
    have hlo := approxInfraShapleySaddle_nsHorizon_lower G hsad hVmax π₂' hπ₂' H s
    have hgeom : geomSum G.γ H ≤ 1 / (1 - G.γ) := geomSum_le_inv G.γ_nonneg G.γ_lt_one H
    have hδgeom : δTarget * geomSum G.γ H ≤ ε / 4 := by
      calc δTarget * geomSum G.γ H ≤ δTarget * (1 / (1 - G.γ)) :=
            mul_le_mul_of_nonneg_left hgeom hδTarget.le
        _ = δTarget / (1 - G.γ) := by ring
        _ = ε / 4 := hδdiv
    have hpow_le : G.γ ^ H ≤ G.γ ^ H₀ := pow_le_pow_of_le_one G.γ_nonneg G.γ_lt_one.le hH
    have htail : G.γ ^ H * Vmax ≤ ε / 4 :=
      le_trans (mul_le_mul_of_nonneg_right hpow_le hVmax_nn) hH₀
    linarith

end ComputableInfraShapleyMWU

/-! ## §4 Concrete Rectangular Benchmark & Non-Rectangular Dynamic-Inconsistency Separation -/

section BenchmarkAndSeparation

private theorem finMin_bool_eq (f : Bool → ℚ) : finMin f = min (f true) (f false) := by
  apply le_antisymm
  · exact le_min (finMin_le f true) (finMin_le f false)
  · rw [le_finMin_iff]
    intro b
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- Uniform 50/50 transition measure on `Bool`. -/
def halfBoolMeasure : AMeasure Bool where
  m _ := 1 / 2
  b := 0
  m_nonneg _ := by norm_num

/-- Knightian credal set `{δ_true, (1/2, 1/2)}` on `Bool`. -/
def stayOrHalfInfra : InfraDist Bool where
  Idx := Bool
  idxFintype := inferInstance
  idxNonempty := ⟨true⟩
  val
    | true => AMeasure.dirac true
    | false => halfBoolMeasure

/-- Knightian credal set `{δ_false, (1/2, 1/2)}` on `Bool`. -/
def leaveOrHalfInfra : InfraDist Bool where
  Idx := Bool
  idxFintype := inferInstance
  idxNonempty := ⟨true⟩
  val
    | true => AMeasure.dirac false
    | false => halfBoolMeasure

private theorem stayOrHalfInfra_isProb (i : Bool) : (stayOrHalfInfra.val i).IsProb := by
  cases i <;>
    exact ⟨by simp [stayOrHalfInfra, AMeasure.mass, AMeasure.dirac, halfBoolMeasure], rfl⟩

private theorem leaveOrHalfInfra_isProb (i : Bool) : (leaveOrHalfInfra.val i).IsProb := by
  cases i <;>
    exact ⟨by simp [leaveOrHalfInfra, AMeasure.mass, AMeasure.dirac, halfBoolMeasure], rfl⟩

/-- **Concrete 2-State Knightian Stochastic Game (`twoStateInfraGame`)**:
- State `false` ("Safe absorbing state"): reward `2` for `a = true`, `0` for `a = false`, sharp
  absorbing transition `δ_false`. Exact value: `V(false) = 4`.
- State `true` ("Knightian Matching Pennies"): reward `±1`, with genuinely non-singleton Knightian
  transition uncertainty:
  * on action match (`a = b`): `{δ_true, (1/2, 1/2)}`;
  * on action mismatch (`a ≠ b`): `{δ_false, (1/2, 1/2)}`.
- With `γ = 1/2` and uniform play `(1/2, 1/2)` in state `true`, worst-case Nature selects `δ_true`
  on match (`stagePayoff = 7/5`) and `(1/2, 1/2)` on mismatch (`stagePayoff = 1/5`), yielding the
  exact rational `0`-Infra-Shapley saddle value `V(true) = 4 / 5`! -/
def twoStateInfraGame : InfraStochasticGame Bool Bool Bool where
  reward s a b :=
    if s then (if a = b then 1 else -1)
    else (if a then 2 else 0)
  trans s a b :=
    if s then (if a = b then stayOrHalfInfra else leaveOrHalfInfra)
    else InfraDist.singleton (AMeasure.dirac false)
  trans_mass_le_one s a b i := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, InfraDist.singleton] at i ⊢
      simp [AMeasure.mass, AMeasure.dirac]
    · cases a <;> cases b
      · exact le_of_eq (stayOrHalfInfra_isProb i).1
      · exact le_of_eq (leaveOrHalfInfra_isProb i).1
      · exact le_of_eq (leaveOrHalfInfra_isProb i).1
      · exact le_of_eq (stayOrHalfInfra_isProb i).1
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

/-- Every transition `sa`-measure in `twoStateInfraGame` is a crisp probability measure. -/
theorem twoStateInfraGame_isCrispProb : twoStateInfraGame.IsCrispProbGame := by
  intro s a b i
  cases s
  · simp only [twoStateInfraGame, Bool.false_eq_true, ↓reduceIte, InfraDist.singleton] at i ⊢
    exact ⟨by simp [AMeasure.mass, AMeasure.dirac], rfl⟩
  · cases a <;> cases b
    · exact stayOrHalfInfra_isProb i
    · exact leaveOrHalfInfra_isProb i
    · exact leaveOrHalfInfra_isProb i
    · exact stayOrHalfInfra_isProb i

def twoStateInfraVal : Bool → ℚ
  | true => 4 / 5
  | false => 4

def twoStateInfraPol₁ : Bool → Bool → ℚ
  | true, _ => 1 / 2
  | false, true => 1
  | false, false => 0

def twoStateInfraPol₂ : Bool → Bool → ℚ
  | true, _ => 1 / 2
  | false, _ => 1 / 2

/-- **Kernel-Verified Exact `0`-Infra-Shapley Saddle Point** for `twoStateInfraGame`! -/
theorem twoStateInfraGame_exact_saddle :
    IsApproxInfraShapleySaddle twoStateInfraGame 0
      twoStateInfraVal twoStateInfraPol₁ twoStateInfraPol₂ := by
  have hπ₁ : ∀ s, IsMixed (twoStateInfraPol₁ s) := fun s => by
    cases s <;>
      exact ⟨fun a => by cases a <;> norm_num [twoStateInfraPol₁], by simp [twoStateInfraPol₁]⟩
  have hπ₂ : ∀ s, IsMixed (twoStateInfraPol₂ s) := fun s => by
    cases s <;>
      exact ⟨fun b => by cases b <;> norm_num [twoStateInfraPol₂], by simp [twoStateInfraPol₂]⟩
  have hstay : stayOrHalfInfra.eval twoStateInfraVal = 4 / 5 := by
    change finMin (fun i : Bool => (stayOrHalfInfra.val i).eval twoStateInfraVal) = 4 / 5
    rw [finMin_bool_eq]
    simp [stayOrHalfInfra, AMeasure.eval, AMeasure.dirac, halfBoolMeasure, twoStateInfraVal]
    norm_num
  have hleave : leaveOrHalfInfra.eval twoStateInfraVal = 12 / 5 := by
    change finMin (fun i : Bool => (leaveOrHalfInfra.val i).eval twoStateInfraVal) = 12 / 5
    rw [finMin_bool_eq]
    simp [leaveOrHalfInfra, AMeasure.eval, AMeasure.dirac, halfBoolMeasure, twoStateInfraVal]
    norm_num
  have hsp : ∀ s a b, infraStagePayoff twoStateInfraGame twoStateInfraVal s a b =
      if s then (if a = b then 7 / 5 else 1 / 5) else (if a then 4 else 2) := by
    intro s a b
    cases s
    · cases a <;> cases b <;>
        simp [infraStagePayoff, twoStateInfraGame, twoStateInfraVal] <;> norm_num
    · by_cases hab : a = b
      · simp [infraStagePayoff, twoStateInfraGame, hab, hstay]; norm_num
      · simp [infraStagePayoff, twoStateInfraGame, hab, hleave]; norm_num
  refine ⟨hπ₁, hπ₂, fun s σ₁' hσ₁' => ?_, fun s σ₂' hσ₂' => ?_⟩
  · cases s
    · have hsum : σ₁' true + σ₁' false = 1 := by simpa [Fintype.sum_bool] using hσ₁'.2
      have hnn := hσ₁'.1 false
      simp [eu₁, eu₁Pure, infraStageGame, zeroSumGame, hsp, twoStateInfraVal, twoStateInfraPol₂]
      linarith
    · have hsum : σ₁' true + σ₁' false = 1 := by simpa [Fintype.sum_bool] using hσ₁'.2
      simp [eu₁, eu₁Pure, infraStageGame, zeroSumGame, hsp, twoStateInfraVal, twoStateInfraPol₂]
      linarith
  · cases s
    · have hsum : σ₂' true + σ₂' false = 1 := by simpa [Fintype.sum_bool] using hσ₂'.2
      simp [eu₁, eu₁Pure, infraStageGame, zeroSumGame, hsp, twoStateInfraVal, twoStateInfraPol₁]
      linarith
    · have hsum : σ₂' true + σ₂' false = 1 := by simpa [Fintype.sum_bool] using hσ₂'.2
      simp [eu₁, eu₁Pure, infraStageGame, zeroSumGame, hsp, twoStateInfraVal, twoStateInfraPol₁]
      linarith

/-! ### Non-Rectangular Dynamic-Inconsistency Separation -/

/-- Terminal payoff outcomes for the 2-step non-rectangular dynamic-inconsistency separation:
`Win` (`+2`), `Mid` (`0`), `Lose` (`-1`). -/
inductive SepOutcome
  | win
  | mid
  | lose
  deriving DecidableEq, Repr

instance : Fintype SepOutcome where
  elems := {.win, .mid, .lose}
  complete x := by cases x <;> simp

/-- Terminal reward function `sepReward : SepOutcome → ℚ`. -/
def sepReward : SepOutcome → ℚ
  | .win => 2
  | .mid => 0
  | .lose => -1

/-- **Coupled (Non-Rectangular) Transition Kernel** indexed by a single global Nature model
`i : Bool` shared across BOTH intermediate branches `s : Bool` (`true = Branch₁, false = Branch₂`):
- Action `false` (`Safe`): deterministically transitions to `Mid` (`0`) in both models.
- Action `true` (`Risky`):
  * in `Branch₁` (`s = true`): transitions to `Win` (`+2`) under model `true`, `Lose` (`-1`) under
    model `false`;
  * in `Branch₂` (`s = false`): transitions to `Lose` (`-1`) under model `true`, `Win` (`+2`) under
    model `false`! -/
def coupledTrans (i : Bool) (s : Bool) (a : Bool) : AMeasure SepOutcome :=
  if a then
    AMeasure.dirac (if i = s then .win else .lose)
  else
    AMeasure.dirac .mid

/-- Expected payoff at branch `s` under mixed action probability `p = P(Risky)` and global
Nature model `i`. -/
def branchModelVal (i s : Bool) (p : ℚ) : ℚ :=
  p * (coupledTrans i s true).eval sepReward +
  (1 - p) * (coupledTrans i s false).eval sepReward

/-- **Ex-Ante Coupled (Non-Rectangular) Value** of a 2-step contingent mixed policy
`(p₁, p₂) = (P(Risky | Branch₁), P(Risky | Branch₂))`, given 50/50 step-1 branch transition:
Nature chooses ONE global model `i ∈ Bool` coupled across both branches! -/
def coupledExAnteVal (p₁ p₂ : ℚ) : ℚ :=
  finMin (fun i : Bool => (1 / 2) * branchModelVal i true p₁ + (1 / 2) * branchModelVal i false p₂)

/-- **Backward-Induction (Statewise Rectangular / Time-Consistent) Value** at branch `s`:
optimizes `p` against the marginal Knightian Nature set `i ∈ Bool` independently at branch `s`. -/
def rectBranchVal (s : Bool) (p : ℚ) : ℚ :=
  finMin (fun i : Bool => branchModelVal i s p)

/-- Step-1 backward-induction value `(1/2) * rectBranchVal true p₁ +
(1/2) * rectBranchVal false p₂`. -/
def rectTotalVal (p₁ p₂ : ℚ) : ℚ :=
  (1 / 2) * rectBranchVal true p₁ + (1 / 2) * rectBranchVal false p₂

/-- **NON-RECTANGULAR DYNAMIC-INCONSISTENCY COUNTEREXAMPLE
(`nonRectangular_dynamic_inconsistency`)**:
In the 2-step coupled transition problem `coupledTrans` (50/50 split to `Branch₁` / `Branch₂`, then
`Risky` vs `Safe`):
1. **Unique Backward-Induction / Time-Consistent Policy is `(Safe, Safe)` (`p₁ = 0, p₂ = 0`)**:
   at BOTH branches `s ∈ Bool`, `rectBranchVal s p = -p ≤ 0 = rectBranchVal s 0` for every
   `p ∈ [0, 1]`, with strict inequality whenever `p > 0`!
2. **Unique Ex-Ante Coupled Optimal Policy is `(Risky, Risky)` (`p₁ = 1, p₂ = 1`)**:
   `coupledExAnteVal 1 1 = 1 / 2`, which STRICTLY beats `(Safe, Safe)` (`coupledExAnteVal 0 0 = 0`)
   and strictly beats EVERY other mixed contingent policy `(p₁, p₂) ∈ [0, 1]²` with
   `(p₁, p₂) ≠ (1, 1)`!
This proves that **rectangularity is strictly necessary** for dynamic consistency / Bellman
optimality of Knightian stochastic games! -/
theorem nonRectangular_dynamic_inconsistency :
    -- (1) Exact closed forms at every branch and ex-ante:
    (∀ s p, 0 ≤ p → rectBranchVal s p = -p) ∧
    (∀ p₁ p₂, coupledExAnteVal p₁ p₂ = min (p₁ - p₂ / 2) (p₂ - p₁ / 2)) ∧
    -- (2) Unique backward-induction policy is `(Safe, Safe)` (`0, 0`):
    rectTotalVal 0 0 = 0 ∧
    (∀ p₁ p₂, 0 ≤ p₁ → 0 ≤ p₂ → (p₁ ≠ 0 ∨ p₂ ≠ 0) → rectTotalVal p₁ p₂ < rectTotalVal 0 0) ∧
    -- (3) Ex-ante coupled optimal policy is `(Risky, Risky)` (`1, 1`), beating `(Safe, Safe)`:
    coupledExAnteVal 0 0 = 0 ∧
    coupledExAnteVal 1 1 = 1 / 2 ∧
    coupledExAnteVal 0 0 < coupledExAnteVal 1 1 ∧
    (∀ p₁ p₂, p₁ ≤ 1 → p₂ ≤ 1 → (p₁ ≠ 1 ∨ p₂ ≠ 1) →
      coupledExAnteVal p₁ p₂ < coupledExAnteVal 1 1) := by
  have hbm : ∀ i s p, branchModelVal i s p = if i = s then 2 * p else -p := by
    intro i s p
    cases i <;> cases s <;>
      simp [branchModelVal, coupledTrans, AMeasure.eval_dirac, sepReward] <;> ring
  have hrect : ∀ s p, 0 ≤ p → rectBranchVal s p = -p := by
    intro s p hp
    unfold rectBranchVal
    rw [finMin_bool_eq]
    cases s <;> simp [hbm] <;> linarith
  have hcoup : ∀ p₁ p₂, coupledExAnteVal p₁ p₂ = min (p₁ - p₂ / 2) (p₂ - p₁ / 2) := by
    intro p₁ p₂
    unfold coupledExAnteVal
    rw [finMin_bool_eq]
    simp only [hbm, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    congr 1 <;> ring
  refine ⟨hrect, hcoup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rectTotalVal, hrect true 0 le_rfl, hrect false 0 le_rfl]
  · intro p₁ p₂ hp₁ hp₂ hne
    simp only [rectTotalVal, hrect true p₁ hp₁, hrect false p₂ hp₂, hrect true 0 le_rfl,
      hrect false 0 le_rfl]
    rcases hne with h1 | h2
    · have : 0 < p₁ := lt_of_le_of_ne hp₁ (Ne.symm h1)
      linarith
    · have : 0 < p₂ := lt_of_le_of_ne hp₂ (Ne.symm h2)
      linarith
  · rw [hcoup]; norm_num
  · rw [hcoup]; norm_num
  · rw [hcoup, hcoup]; norm_num
  · intro p₁ p₂ hp₁ hp₂ hne
    rw [hcoup, hcoup]
    norm_num
    have hsum : (p₁ - p₂ / 2) + (p₂ - p₁ / 2) < 1 := by
      rcases hne with h1 | h2
      · have : p₁ < 1 := lt_of_le_of_ne hp₁ h1; linarith
      · have : p₂ < 1 := lt_of_le_of_ne hp₂ h2; linarith
    rcases le_total (p₁ - p₂ / 2) (p₂ - p₁ / 2) with h | h
    · left; linarith
    · right; linarith

end BenchmarkAndSeparation

end Rati.LogicalInduction.InfraStochastic
