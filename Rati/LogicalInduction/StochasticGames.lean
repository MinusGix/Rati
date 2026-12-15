/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.EquilibriumDynamics

/-!
# Computable `ℚ`-Exact Shapley Discounted Stochastic Games

This module develops a **100% `ℝ`-free, executable rational theory of Shapley (1953) discounted
zero-sum stochastic games** over `ℚ`, built directly on top of our log-free MWU minimax solver
(`Rati.LogicalInduction.EquilibriumDynamics`):

## Architecture & Main Results

1. **§1 Discounted Stochastic Games & Approximate Shapley Saddle Points (`StochasticGame`)**:
   * `StochasticGame S A B`: finite state space `S`, action spaces `A, B`, rational immediate
     reward `reward : S → A → B → ℚ`, rational Markov transition kernel `trans : S → A → B → S → ℚ`
     (`IsMixed`), and discount factor `γ ∈ [0, 1)`.
   * `stageGame G V s`, `evalOp G π₁ π₂ V`, and non-stationary `H`-step discounted payoff
     `nsHorizonVal G π₁ π₂ H s` (purely rational — zero infinite series or `ℝ`!).
   * `IsApproxShapleySaddle G δ V π₁ π₂`: `δ`-approximate Bellman-Shapley saddle condition at
     every state `s : S`.
   * **`approxShapleySaddle_nsHorizon_upper`** & **`approxShapleySaddle_nsHorizon_lower`**:
     any `δ`-approximate Shapley saddle guarantees `δ / (1 - γ) + γ^H * Vmax` optimality over
     EVERY horizon `H` against ALL non-stationary time-varying Markov deviations!
   * **`approxShapleySaddle_fixedPoint_upper`** & **`approxShapleySaddle_fixedPoint_lower`**:
     exact `δ / (1 - γ)` optimality against EVERY stationary policy fixed point `W = evalOp ... W`.
   * **`approxShapleySaddle_value_unique`**: stability / approximate uniqueness
     `|V₁ s - V₂ s| ≤ (δ₁ + δ₂) / (1 - γ)`.

2. **§2 Inexact Bellman Value Iteration over `ℚ` (`inexactVI`)**:
   * Works even when the exact Shapley value of a rational stochastic game is **irrational**
     (e.g., `√2`) — zero Banach fixed-point theorem, zero `ℝ`!
   * **`inexactVI_step_contraction`** & **`inexactVI_diff_bound`**:
     `‖V_{k+1} - V_k‖_∞ ≤ γ^k * Rmax + 2 * α / (1 - γ)` whenever each stage game is solved to
     saddle accuracy `α`.
   * **`inexactVI_produces_approxShapleySaddle`**: after `k` iterations, `(V_k, π₁_k, π₂_k)` is a
     `(γ^k * Rmax + 2 * α / (1 - γ) + α)`-approximate Shapley saddle point!

3. **§3 Computable `ℚ`-Exact MWU Stage Solver & Shapley Value Iteration (`shapleyMwuVI`)**:
   * `mwuStageEta`, `mwuStageRounds`, `mwuSolveZeroSum`: 100% computable (zero `Classical.choose`)
     explicit-horizon rational MWU minimax solver with **`mwuSolveZeroSum_is_eps_saddle`**.
   * `shapleyMwuVI`, `shapleyMwuPol₁`, `shapleyMwuPol₂`: 100% executable rational Shapley value
     iteration!
   * **`shapley_computable_eps_optimal_rat`**: for EVERY finite discounted stochastic game `G` and
     EVERY `ε > 0`, explicit computable `(α, k)` yields rational stationary policies `(π₁, π₂)`
     that are `ε`-minimax optimal across ALL sufficiently long horizons `H ≥ H₀` against ALL
     non-stationary Markov deviations, and `(ε / 2)`-optimal against ALL stationary policy fixed
     points!

4. **§4 Concrete 2-State Discounted Stochastic Game Benchmark (`twoStateGame`)**:
   * Exact analytical `0`-Shapley saddle point on a 2-state (`Bool`), 2-action (`Bool`)
     discounted stochastic game (`γ = 1 / 2`) verified directly by Lean's kernel.
-/

namespace Rati.LogicalInduction.StochasticGames

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.Online Rati.LogicalInduction.ReflectiveOracle
  Rati.LogicalInduction.EquilibriumDynamics

/-! ## §1 Discounted Stochastic Games & Approximate Shapley Saddle Points -/

section Definitions

/-- A finite discounted two-player zero-sum **Shapley Stochastic Game** over `ℚ`. -/
structure StochasticGame (S A B : Type*) [Fintype S] where
  /-- Player 1's immediate stage reward `reward s a b` (Player 2 receives `-reward s a b`). -/
  reward : S → A → B → ℚ
  /-- Markov transition distribution `trans s a b s'` over next states `s' : S`. -/
  trans : S → A → B → S → ℚ
  /-- Every transition vector `trans s a b` is a valid rational probability distribution. -/
  trans_isMixed : ∀ s a b, IsMixed (trans s a b)
  /-- Rational discount factor `γ ∈ [0, 1)`. -/
  γ : ℚ
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]

/-- Continuation-adjusted stage payoff `r(s, a, b) + γ * ∑_{s'} P(s' | s, a, b) * V(s')`. -/
def stagePayoff (G : StochasticGame S A B) (V : S → ℚ) (s : S) (a : A) (b : B) : ℚ :=
  G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * V s'

/-- Zero-sum stage bimatrix game induced by continuation value vector `V : S → ℚ` at state `s`. -/
def stageGame (G : StochasticGame S A B) (V : S → ℚ) (s : S) : BimatrixGame A B :=
  zeroSumGame (stagePayoff G V s)

/-- Single-step Markov policy evaluation operator `T_{π₁, π₂}(V)`. -/
def evalOp (G : StochasticGame S A B) (π₁ : S → A → ℚ) (π₂ : S → B → ℚ)
    (V : S → ℚ) (s : S) : ℚ :=
  eu₁ (stageGame G V s) (π₁ s) (π₂ s)

/-- Finite-horizon (`H`-step) discounted expected payoff under arbitrary **non-stationary**
Markov policies `π₁ : ℕ → S → A → ℚ` and `π₂ : ℕ → S → B → ℚ`. -/
def nsHorizonVal (G : StochasticGame S A B)
    (π₁ : ℕ → S → A → ℚ) (π₂ : ℕ → S → B → ℚ) : ℕ → S → ℚ
  | 0, _ => 0
  | H + 1, s =>
      evalOp G (π₁ 0) (π₂ 0) (nsHorizonVal G (fun t => π₁ (t + 1)) (fun t => π₂ (t + 1)) H) s

/-- Finite-horizon (`H`-step) discounted expected payoff under stationary policies `(π₁, π₂)`. -/
def horizonVal (G : StochasticGame S A B) (π₁ : S → A → ℚ) (π₂ : S → B → ℚ)
    (H : ℕ) (s : S) : ℚ :=
  nsHorizonVal G (fun _ => π₁) (fun _ => π₂) H s

/-- Finite geometric sum `∑_{t < H} γ^t` over `ℚ`. -/
def geomSum (γ : ℚ) (H : ℕ) : ℚ :=
  ∑ t ∈ Finset.range H, γ ^ t

theorem geomSum_zero (γ : ℚ) : geomSum γ 0 = 0 := by simp [geomSum]

theorem geomSum_succ (γ : ℚ) (H : ℕ) : geomSum γ (H + 1) = 1 + γ * geomSum γ H := by
  induction H with
  | zero => simp [geomSum]
  | succ H ih =>
    unfold geomSum at ih ⊢
    conv_lhs => rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [pow_succ]
    ring

theorem geomSum_le_inv {γ : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (H : ℕ) :
    geomSum γ H ≤ 1 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hmul : (1 - γ) * geomSum γ H = 1 - γ ^ H := by
    induction H with
    | zero => simp [geomSum]
    | succ H ih =>
      rw [geomSum_succ]
      have : (1 - γ) * (1 + γ * geomSum γ H) = (1 - γ) + γ * ((1 - γ) * geomSum γ H) := by ring
      rw [this, ih, pow_succ]
      ring
  rw [le_div_iff₀ h1γ, mul_comm]
  have hpow : 0 ≤ γ ^ H := pow_nonneg hγ0 H
  linarith

omit [Fintype A] [Fintype B] in
/-- Exact `γ`-contraction of `stagePayoff` in continuation value `V`. -/
theorem abs_stagePayoff_sub_le (G : StochasticGame S A B) (V₁ V₂ : S → ℚ) {D : ℚ}
    (hD : ∀ s, |V₁ s - V₂ s| ≤ D) (s : S) (a : A) (b : B) :
    |stagePayoff G V₁ s a b - stagePayoff G V₂ s a b| ≤ G.γ * D := by
  unfold stagePayoff
  have hsub :
      (G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * V₁ s') -
      (G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * V₂ s') =
      G.γ * ∑ s' : S, G.trans s a b s' * (V₁ s' - V₂ s') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s' _ => by ring
  rw [hsub, abs_mul, abs_of_nonneg G.γ_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ G.γ_nonneg
  have hmix := G.trans_isMixed s a b
  calc |∑ s' : S, G.trans s a b s' * (V₁ s' - V₂ s')|
      ≤ ∑ s' : S, |G.trans s a b s' * (V₁ s' - V₂ s')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s' : S, G.trans s a b s' * D := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (hmix.1 s')]
        exact mul_le_mul_of_nonneg_left (hD s') (hmix.1 s')
    _ = (∑ s' : S, G.trans s a b s') * D := (Finset.sum_mul _ _ _).symm
    _ = D := by rw [hmix.2, one_mul]

/-- Exact `γ`-contraction of `eu₁ (stageGame G V s)` in continuation value `V`. -/
theorem abs_eu₁_stageGame_sub_le (G : StochasticGame S A B) (V₁ V₂ : S → ℚ) {D : ℚ}
    (hD : ∀ s, |V₁ s - V₂ s| ≤ D) (s : S) {σ₁ : A → ℚ} {σ₂ : B → ℚ}
    (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) :
    |eu₁ (stageGame G V₁ s) σ₁ σ₂ - eu₁ (stageGame G V₂ s) σ₁ σ₂| ≤ G.γ * D := by
  unfold eu₁ eu₁Pure stageGame zeroSumGame
  dsimp only
  have hsub :
      (∑ a : A, σ₁ a * ∑ b : B, σ₂ b * stagePayoff G V₁ s a b) -
      (∑ a : A, σ₁ a * ∑ b : B, σ₂ b * stagePayoff G V₂ s a b) =
      ∑ a : A, σ₁ a * ∑ b : B, σ₂ b * (stagePayoff G V₁ s a b - stagePayoff G V₂ s a b) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsub]
  calc |∑ a : A, σ₁ a * ∑ b : B, σ₂ b * (stagePayoff G V₁ s a b - stagePayoff G V₂ s a b)|
      ≤ ∑ a : A, |σ₁ a * ∑ b : B, σ₂ b * (stagePayoff G V₁ s a b - stagePayoff G V₂ s a b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : A, σ₁ a * (G.γ * D) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hσ₁.1 a)]
        refine mul_le_mul_of_nonneg_left ?_ (hσ₁.1 a)
        calc |∑ b : B, σ₂ b * (stagePayoff G V₁ s a b - stagePayoff G V₂ s a b)|
            ≤ ∑ b : B, |σ₂ b * (stagePayoff G V₁ s a b - stagePayoff G V₂ s a b)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : B, σ₂ b * (G.γ * D) := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [abs_mul, abs_of_nonneg (hσ₂.1 b)]
              exact mul_le_mul_of_nonneg_left (abs_stagePayoff_sub_le G V₁ V₂ hD s a b) (hσ₂.1 b)
          _ = (∑ b : B, σ₂ b) * (G.γ * D) := (Finset.sum_mul _ _ _).symm
          _ = G.γ * D := by rw [hσ₂.2, one_mul]
    _ = (∑ a : A, σ₁ a) * (G.γ * D) := (Finset.sum_mul _ _ _).symm
    _ = G.γ * D := by rw [hσ₁.2, one_mul]

/-- Monotonicity + shift bound for `evalOp`: if `W₁ s' ≤ W₂ s' + C` for all `s'`, then
`evalOp G π₁ π₂ W₁ s ≤ evalOp G π₁ π₂ W₂ s + G.γ * C`! -/
theorem evalOp_le_add (G : StochasticGame S A B) {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hπ₁ : ∀ s, IsMixed (π₁ s)) (hπ₂ : ∀ s, IsMixed (π₂ s))
    {W₁ W₂ : S → ℚ} {C : ℚ} (hW : ∀ s', W₁ s' ≤ W₂ s' + C) (s : S) :
    evalOp G π₁ π₂ W₁ s ≤ evalOp G π₁ π₂ W₂ s + G.γ * C := by
  unfold evalOp eu₁ eu₁Pure stageGame zeroSumGame stagePayoff
  dsimp only
  have hstep : ∀ a b,
      G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * W₁ s' ≤
      (G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * W₂ s') + G.γ * C := fun a b => by
    have hmix := G.trans_isMixed s a b
    have hsum : ∑ s' : S, G.trans s a b s' * W₁ s' ≤
        (∑ s' : S, G.trans s a b s' * W₂ s') + C := by
      calc ∑ s' : S, G.trans s a b s' * W₁ s'
          ≤ ∑ s' : S, G.trans s a b s' * (W₂ s' + C) :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hW s') (hmix.1 s')
        _ = (∑ s' : S, G.trans s a b s' * W₂ s') + (∑ s' : S, G.trans s a b s') * C := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (∑ s' : S, G.trans s a b s' * W₂ s') + C := by rw [hmix.2, one_mul]
    nlinarith [G.γ_nonneg]
  calc ∑ a : A, π₁ s a * ∑ b : B, π₂ s b *
          (G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * W₁ s')
      ≤ ∑ a : A, π₁ s a * ∑ b : B, π₂ s b *
          ((G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * W₂ s') + G.γ * C) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hstep a b) ((hπ₂ s).1 b))
          ((hπ₁ s).1 a)
    _ = (∑ a : A, π₁ s a * ∑ b : B, π₂ s b *
          (G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * W₂ s')) + G.γ * C := by
        have hinner : ∀ a : A,
            ∑ b : B, π₂ s b *
              ((G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * W₂ s') + G.γ * C) =
            (∑ b : B, π₂ s b *
              (G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * W₂ s')) + G.γ * C := by
          intro a
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hπ₂ s).2, one_mul]
        simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hπ₁ s).2, one_mul]

/-- **`δ`-Approximate Shapley Saddle Point (`IsApproxShapleySaddle`)**:
A rational value vector `V : S → ℚ` and stationary Markov policies `(π₁, π₂)` such that at every
state `s : S`, `(π₁ s, π₂ s)` is a `δ`-saddle point of `stageGame G V s` with value `V s`! -/
def IsApproxShapleySaddle (G : StochasticGame S A B) (δ : ℚ) (V : S → ℚ)
    (π₁ : S → A → ℚ) (π₂ : S → B → ℚ) : Prop :=
  (∀ s, IsMixed (π₁ s)) ∧
  (∀ s, IsMixed (π₂ s)) ∧
  (∀ s (σ₁' : A → ℚ), IsMixed σ₁' → eu₁ (stageGame G V s) σ₁' (π₂ s) ≤ V s + δ) ∧
  (∀ s (σ₂' : B → ℚ), IsMixed σ₂' → V s - δ ≤ eu₁ (stageGame G V s) (π₁ s) σ₂')

/-- **Finite-Horizon Upper Optimality against ALL Non-Stationary Deviations**:
Under `IsApproxShapleySaddle G δ V π₁ π₂`, NO non-stationary Player-1 policy `π₁'` can exceed
`V s + δ * geomSum γ H + γ^H * Vmax` against stationary `π₂`! -/
theorem approxShapleySaddle_nsHorizon_upper (G : StochasticGame S A B) {δ : ℚ}
    {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxShapleySaddle G δ V π₁ π₂)
    {Vmax : ℚ} (hVmax : ∀ s, |V s| ≤ Vmax)
    (π₁' : ℕ → S → A → ℚ) (hπ₁' : ∀ t s, IsMixed (π₁' t s)) (H : ℕ) (s : S) :
    nsHorizonVal G π₁' (fun _ => π₂) H s ≤
      V s + δ * geomSum G.γ H + G.γ ^ H * Vmax := by
  induction H generalizing π₁' s with
  | zero =>
    simp only [nsHorizonVal, geomSum_zero, mul_zero, add_zero, pow_zero, one_mul]
    have hb := (abs_le.mp (hVmax s)).1
    linarith
  | succ H ih =>
    unfold nsHorizonVal
    have hprev : ∀ s', nsHorizonVal G (fun t => π₁' (t + 1)) (fun _ => π₂) H s' ≤
        V s' + (δ * geomSum G.γ H + G.γ ^ H * Vmax) := fun s' => by
      have h := ih (fun t => π₁' (t + 1)) (fun t => hπ₁' (t + 1)) s'
      linarith
    have hmon := evalOp_le_add G (hπ₁' 0) hsad.2.1 hprev s
    have hbell : evalOp G (π₁' 0) π₂ V s ≤ V s + δ := hsad.2.2.1 s (π₁' 0 s) (hπ₁' 0 s)
    rw [geomSum_succ, pow_succ]
    linarith

/-- **Finite-Horizon Lower Optimality against ALL Non-Stationary Deviations**:
Under `IsApproxShapleySaddle G δ V π₁ π₂`, stationary `π₁` guarantees at least
`V s - δ * geomSum γ H - γ^H * Vmax` against EVERY non-stationary Player-2 policy `π₂'`! -/
theorem approxShapleySaddle_nsHorizon_lower (G : StochasticGame S A B) {δ : ℚ}
    {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxShapleySaddle G δ V π₁ π₂)
    {Vmax : ℚ} (hVmax : ∀ s, |V s| ≤ Vmax)
    (π₂' : ℕ → S → B → ℚ) (hπ₂' : ∀ t s, IsMixed (π₂' t s)) (H : ℕ) (s : S) :
    V s - δ * geomSum G.γ H - G.γ ^ H * Vmax ≤
      nsHorizonVal G (fun _ => π₁) π₂' H s := by
  induction H generalizing π₂' s with
  | zero =>
    simp only [nsHorizonVal, geomSum_zero, mul_zero, sub_zero, pow_zero, one_mul]
    have hb := (abs_le.mp (hVmax s)).2
    linarith
  | succ H ih =>
    unfold nsHorizonVal
    have hprev : ∀ s', V s' ≤
        nsHorizonVal G (fun _ => π₁) (fun t => π₂' (t + 1)) H s' +
          (δ * geomSum G.γ H + G.γ ^ H * Vmax) := fun s' => by
      have h := ih (fun t => π₂' (t + 1)) (fun t => hπ₂' (t + 1)) s'
      linarith
    have hmon := evalOp_le_add G hsad.1 (hπ₂' 0) hprev s
    have hbell : V s - δ ≤ evalOp G π₁ (π₂' 0) V s := hsad.2.2.2 s (π₂' 0 s) (hπ₂' 0 s)
    rw [geomSum_succ, pow_succ]
    linarith

/-- **Exact Stationary Fixed-Point Upper Optimality**:
If `W = evalOp G π₁' π₂ W` is the exact infinite-horizon rational value of ANY stationary policy
deviation `π₁'` against `π₂`, then `∀ s, W s ≤ V s + δ / (1 - G.γ)`! -/
theorem approxShapleySaddle_fixedPoint_upper [Nonempty S] (G : StochasticGame S A B) {δ : ℚ}
    {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxShapleySaddle G δ V π₁ π₂)
    {π₁' : S → A → ℚ} (hπ₁' : ∀ s, IsMixed (π₁' s))
    {W : S → ℚ} (hW : ∀ s, W s = evalOp G π₁' π₂ W s) (s : S) :
    W s ≤ V s + δ / (1 - G.γ) := by
  set M := finMax (fun s' : S => W s' - V s')
  obtain ⟨sMax, hsMax⟩ := finMax_exists (fun s' : S => W s' - V s')
  have hle : ∀ s', W s' ≤ V s' + M := fun s' => by
    have := le_finMax (fun u : S => W u - V u) s'; linarith
  have hstep : W sMax ≤ V sMax + δ + G.γ * M := by
    rw [hW sMax]
    have hmon := evalOp_le_add G hπ₁' hsad.2.1 hle sMax
    have hbell : evalOp G π₁' π₂ V sMax ≤ V sMax + δ := hsad.2.2.1 sMax (π₁' sMax) (hπ₁' sMax)
    linarith
  have hM_le : (1 - G.γ) * M ≤ δ := by
    have : M = W sMax - V sMax := hsMax
    linarith
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  have hM_div : M ≤ δ / (1 - G.γ) := (le_div_iff₀ h1γ).mpr (by linarith)
  linarith [hle s]

/-- **Exact Stationary Fixed-Point Lower Optimality**:
If `W = evalOp G π₁ π₂' W` is the exact infinite-horizon rational value of ANY stationary policy
deviation `π₂'` against `π₁`, then `∀ s, V s - δ / (1 - G.γ) ≤ W s`! -/
theorem approxShapleySaddle_fixedPoint_lower [Nonempty S] (G : StochasticGame S A B) {δ : ℚ}
    {V : S → ℚ} {π₁ : S → A → ℚ} {π₂ : S → B → ℚ}
    (hsad : IsApproxShapleySaddle G δ V π₁ π₂)
    {π₂' : S → B → ℚ} (hπ₂' : ∀ s, IsMixed (π₂' s))
    {W : S → ℚ} (hW : ∀ s, W s = evalOp G π₁ π₂' W s) (s : S) :
    V s - δ / (1 - G.γ) ≤ W s := by
  set M := finMax (fun s' : S => V s' - W s')
  obtain ⟨sMax, hsMax⟩ := finMax_exists (fun s' : S => V s' - W s')
  have hle : ∀ s', V s' ≤ W s' + M := fun s' => by
    have := le_finMax (fun u : S => V u - W u) s'; linarith
  have hstep : V sMax - δ ≤ W sMax + G.γ * M := by
    have hmon := evalOp_le_add G hsad.1 hπ₂' hle sMax
    have hbell : V sMax - δ ≤ evalOp G π₁ π₂' V sMax := hsad.2.2.2 sMax (π₂' sMax) (hπ₂' sMax)
    rw [← hW sMax] at hmon
    linarith
  have hM_le : (1 - G.γ) * M ≤ δ := by
    have : M = V sMax - W sMax := hsMax
    linarith
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  have hM_div : M ≤ δ / (1 - G.γ) := (le_div_iff₀ h1γ).mpr (by linarith)
  linarith [hle s]

/-- **Approximate Uniqueness / Stability of the Shapley Value over `ℚ`**:
Any two approximate Shapley saddle points `(δ₁, V₁)` and `(δ₂, V₂)` satisfy
`|V₁ s - V₂ s| ≤ (δ₁ + δ₂) / (1 - G.γ)` at every state `s : S`! -/
theorem approxShapleySaddle_value_unique [Nonempty S] (G : StochasticGame S A B) {δ₁ δ₂ : ℚ}
    {V₁ V₂ : S → ℚ} {π₁ π₁' : S → A → ℚ} {π₂ π₂' : S → B → ℚ}
    (h1 : IsApproxShapleySaddle G δ₁ V₁ π₁ π₂)
    (h2 : IsApproxShapleySaddle G δ₂ V₂ π₁' π₂') (s : S) :
    |V₁ s - V₂ s| ≤ (δ₁ + δ₂) / (1 - G.γ) := by
  set D := finMax (fun s' : S => |V₁ s' - V₂ s'|)
  obtain ⟨sMax, hsMax⟩ := finMax_exists (fun s' : S => |V₁ s' - V₂ s'|)
  have hD : ∀ s', |V₁ s' - V₂ s'| ≤ D := fun s' => le_finMax (fun u : S => |V₁ u - V₂ u|) s'
  have hup : V₁ sMax - V₂ sMax ≤ δ₁ + δ₂ + G.γ * D := by
    have ha := h1.2.2.2 sMax (π₂' sMax) (h2.2.1 sMax)
    have hb := h2.2.2.1 sMax (π₁ sMax) (h1.1 sMax)
    have hc := (abs_le.mp (abs_eu₁_stageGame_sub_le G V₁ V₂ hD sMax (h1.1 sMax) (h2.2.1 sMax))).2
    linarith
  have hlo : V₂ sMax - V₁ sMax ≤ δ₁ + δ₂ + G.γ * D := by
    have ha := h2.2.2.2 sMax (π₂ sMax) (h1.2.1 sMax)
    have hb := h1.2.2.1 sMax (π₁' sMax) (h2.1 sMax)
    have hc := (abs_le.mp (abs_eu₁_stageGame_sub_le G V₁ V₂ hD sMax (h2.1 sMax) (h1.2.1 sMax))).1
    linarith
  have hD_le : D ≤ δ₁ + δ₂ + G.γ * D := by
    have hDeq : D = |V₁ sMax - V₂ sMax| := hsMax
    conv_lhs => rw [hDeq]
    rw [abs_le]; constructor <;> linarith
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  have hD_div : D ≤ (δ₁ + δ₂) / (1 - G.γ) := (le_div_iff₀ h1γ).mpr (by linarith)
  exact le_trans (hD s) hD_div

end Definitions

/-! ## §2 Inexact Bellman Value Iteration over `ℚ` (Zero `ℝ`, Zero Banach) -/

section InexactValueIteration

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]

/-- Generic inexact Shapley value iteration starting from `V₀ = 0`, using a stage-game saddle
solver `solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)`. -/
def inexactVI (G : StochasticGame S A B) (solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)) :
    ℕ → S → ℚ
  | 0, _ => 0
  | n + 1, s =>
      let V := inexactVI G solve n
      let p := solve V s
      eu₁ (stageGame G V s) p.1 p.2

/-- A stage-game solver is `α`-accurate if at every state `s` and continuation `V`, it outputs a
mixed pair `(σ₁, σ₂)` forming an `α`-minimax saddle point of `stageGame G V s`. -/
def IsStageSaddleSolver (G : StochasticGame S A B) (α : ℚ)
    (solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)) : Prop :=
  ∀ (V : S → ℚ) (s : S),
    let p := solve V s
    IsMixed p.1 ∧ IsMixed p.2 ∧
    (∀ σ₁' : A → ℚ, IsMixed σ₁' →
      eu₁ (stageGame G V s) σ₁' p.2 ≤ eu₁ (stageGame G V s) p.1 p.2 + α) ∧
    (∀ σ₂' : B → ℚ, IsMixed σ₂' →
      eu₁ (stageGame G V s) p.1 p.2 - α ≤ eu₁ (stageGame G V s) p.1 σ₂')

/-- **Single-Step Inexact Bellman Contraction (`inexactVI_step_contraction`)**:
If `solve` is an `α`-accurate stage saddle solver and `∀ s, |V_{n+1} s - V_n s| ≤ D`, then
`∀ s, |V_{n+2} s - V_{n+1} s| ≤ G.γ * D + 2 * α`! -/
theorem inexactVI_step_contraction (G : StochasticGame S A B) {α : ℚ}
    {solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)} (hsol : IsStageSaddleSolver G α solve)
    (n : ℕ) {D : ℚ} (hD : ∀ s, |inexactVI G solve (n + 1) s - inexactVI G solve n s| ≤ D)
    (s : S) :
    |inexactVI G solve (n + 2) s - inexactVI G solve (n + 1) s| ≤ G.γ * D + 2 * α := by
  set Vn := inexactVI G solve n
  set Vn1 := inexactVI G solve (n + 1)
  have h0 := hsol Vn s
  have h1 := hsol Vn1 s
  set σ₁ := (solve Vn s).1
  set σ₂ := (solve Vn s).2
  set τ₁ := (solve Vn1 s).1
  set τ₂ := (solve Vn1 s).2
  have hval1 : Vn1 s = eu₁ (stageGame G Vn s) σ₁ σ₂ := rfl
  have hval2 : inexactVI G solve (n + 2) s = eu₁ (stageGame G Vn1 s) τ₁ τ₂ := rfl
  rw [hval2, abs_le]
  constructor
  · -- Lower bound: `Vn1 s - Vn2 s ≤ γ * D + 2 * α`
    have ha : Vn1 s - α ≤ eu₁ (stageGame G Vn s) σ₁ τ₂ := by
      rw [hval1]; exact h0.2.2.2 τ₂ h1.2.1
    have hb : eu₁ (stageGame G Vn1 s) σ₁ τ₂ ≤ eu₁ (stageGame G Vn1 s) τ₁ τ₂ + α :=
      h1.2.2.1 σ₁ h0.1
    have hc := (abs_le.mp (abs_eu₁_stageGame_sub_le G Vn1 Vn hD s h0.1 h1.2.1)).1
    linarith
  · -- Upper bound: `Vn2 s - Vn1 s ≤ γ * D + 2 * α`
    have ha : eu₁ (stageGame G Vn1 s) τ₁ τ₂ - α ≤ eu₁ (stageGame G Vn1 s) τ₁ σ₂ :=
      h1.2.2.2 σ₂ h0.2.1
    have hb : eu₁ (stageGame G Vn s) τ₁ σ₂ ≤ Vn1 s + α := by
      rw [hval1]; exact h0.2.2.1 τ₁ h1.1
    have hc := (abs_le.mp (abs_eu₁_stageGame_sub_le G Vn1 Vn hD s h1.1 h0.2.1)).2
    linarith

/-- **Multi-Step Inexact Value Iteration Convergence Bound (`inexactVI_diff_bound`)**:
If `∀ s a b, |G.reward s a b| ≤ Rmax` (`0 ≤ Rmax`) and `0 ≤ α`, then after `k` iterations:
`∀ s, |V_{k+1} s - V_k s| ≤ G.γ ^ k * Rmax + 2 * α / (1 - G.γ)`! -/
theorem inexactVI_diff_bound (G : StochasticGame S A B) {α Rmax : ℚ}
    (_hα : 0 ≤ α) (hRmax : ∀ s a b, |G.reward s a b| ≤ Rmax)
    {solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)} (hsol : IsStageSaddleSolver G α solve)
    (k : ℕ) (s : S) :
    |inexactVI G solve (k + 1) s - inexactVI G solve k s| ≤
      G.γ ^ k * Rmax + 2 * α * geomSum G.γ k := by
  induction k generalizing s with
  | zero =>
    simp only [pow_zero, one_mul, geomSum_zero, mul_zero, add_zero]
    have hV0 : inexactVI G solve 0 s = 0 := rfl
    rw [hV0, sub_zero]
    have h0 := hsol (fun _ => 0) s
    change |eu₁ (stageGame G (fun _ => 0) s) (solve (fun _ => 0) s).1 (solve (fun _ => 0) s).2| ≤
      Rmax
    unfold eu₁ eu₁Pure stageGame zeroSumGame stagePayoff
    dsimp only
    calc |∑ a : A, (solve (fun _ => 0) s).1 a *
            ∑ b : B, (solve (fun _ => 0) s).2 b *
              (G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * 0)|
        ≤ ∑ a : A, |(solve (fun _ => 0) s).1 a *
            ∑ b : B, (solve (fun _ => 0) s).2 b * G.reward s a b| := by
          have hzero : ∀ a b, G.reward s a b + G.γ * ∑ s' : S, G.trans s a b s' * 0 =
              G.reward s a b := fun a b => by simp
          simp_rw [hzero]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (solve (fun _ => 0) s).1 a * Rmax := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (h0.1.1 a)]
          refine mul_le_mul_of_nonneg_left ?_ (h0.1.1 a)
          calc |∑ b : B, (solve (fun _ => 0) s).2 b * G.reward s a b|
              ≤ ∑ b : B, |(solve (fun _ => 0) s).2 b * G.reward s a b| :=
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
    have hstep := inexactVI_step_contraction G hsol k ih s
    rw [pow_succ, geomSum_succ]
    linarith

/-- **Inexact Value Iteration Produces an Approximate Shapley Saddle Point**:
After `k` iterations, `(V_k, π₁_k, π₂_k)` is a `(G.γ ^ k * Rmax + 2 * α / (1 - G.γ) + α)`-
approximate Shapley saddle point of `G`! -/
theorem inexactVI_produces_approxShapleySaddle (G : StochasticGame S A B) {α Rmax : ℚ}
    (hα : 0 ≤ α) (hRmax : ∀ s a b, |G.reward s a b| ≤ Rmax)
    {solve : (S → ℚ) → S → (A → ℚ) × (B → ℚ)} (hsol : IsStageSaddleSolver G α solve)
    (k : ℕ) :
    let V := inexactVI G solve k
    let π₁ := fun s => (solve V s).1
    let π₂ := fun s => (solve V s).2
    IsApproxShapleySaddle G (G.γ ^ k * Rmax + 2 * α / (1 - G.γ) + α) V π₁ π₂ := by
  intro V π₁ π₂
  have hgeom : geomSum G.γ k ≤ 1 / (1 - G.γ) := geomSum_le_inv G.γ_nonneg G.γ_lt_one k
  have hdiff : ∀ s, |inexactVI G solve (k + 1) s - V s| ≤
      G.γ ^ k * Rmax + 2 * α / (1 - G.γ) := fun s => by
    have h1 := inexactVI_diff_bound G hα hRmax hsol k s
    have h2 : 2 * α * geomSum G.γ k ≤ 2 * α * (1 / (1 - G.γ)) :=
      mul_le_mul_of_nonneg_left hgeom (by linarith)
    have h3 : 2 * α * (1 / (1 - G.γ)) = 2 * α / (1 - G.γ) := by ring
    linarith
  refine ⟨fun s => (hsol V s).1, fun s => (hsol V s).2.1, fun s σ₁' hσ₁' => ?_,
    fun s σ₂' hσ₂' => ?_⟩
  · have h1 := (hsol V s).2.2.1 σ₁' hσ₁'
    have h2 := (abs_le.mp (hdiff s)).2
    change eu₁ (stageGame G V s) σ₁' (π₂ s) ≤ _
    change inexactVI G solve (k + 1) s - V s ≤ _ at h2
    have hval : inexactVI G solve (k + 1) s = eu₁ (stageGame G V s) (π₁ s) (π₂ s) := rfl
    linarith
  · have h1 := (hsol V s).2.2.2 σ₂' hσ₂'
    have h2 := (abs_le.mp (hdiff s)).1
    have hval : inexactVI G solve (k + 1) s = eu₁ (stageGame G V s) (π₁ s) (π₂ s) := rfl
    linarith

end InexactValueIteration

/-! ## §3 Computable `ℚ`-Exact MWU Stage Solver & Shapley Value Iteration -/

section ComputableShapleyMWU

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]

/-- Computable MWU step size for achieving `α`-saddle accuracy on bimatrix game `G`. -/
def mwuStageEta (G : BimatrixGame A B) (α : ℚ) : ℚ :=
  min (1 / 4) ((α / 2) / (24 * payoffBound G))

/-- Computable MWU iteration count for achieving `α`-saddle accuracy on `G` with
`|A| ≤ 2 ^ K₁`, `|B| ≤ 2 ^ K₂`. -/
def mwuStageRounds (G : BimatrixGame A B) (α : ℚ) (K₁ K₂ : ℕ) : ℕ :=
  let η := mwuStageEta G α
  Nat.floor (4 * payoffBound G * (max (K₁ : ℚ) (K₂ : ℚ) + 1 / 2) / (η * (α / 2))) + 1

/-- **100% Computable Rational Zero-Sum Stage Solver (`mwuSolveZeroSum`)**:
Runs `mwuStageRounds G α K₁ K₂` iterations of log-free MWU self-play and returns the rational
time-averaged mixed strategies `(mwuAvg₁, mwuAvg₂)`. Zero `Classical.choose`, zero `ℝ`! -/
def mwuSolveZeroSum (G : BimatrixGame A B) (α : ℚ) (K₁ K₂ : ℕ) : (A → ℚ) × (B → ℚ) :=
  let η := mwuStageEta G α
  let T := mwuStageRounds G α K₁ K₂
  (mwuAvg₁ G η T, mwuAvg₂ G η T)

/-- Explicit-horizon correctness proof of `mwuSolveZeroSum`: for ANY finite zero-sum game
`G = zeroSumGame u`, `mwuSolveZeroSum G α K₁ K₂` is an `α`-Nash equilibrium and `α`-Minimax
saddle point! -/
theorem mwuSolveZeroSum_is_eps_saddle [Nonempty A] [Nonempty B]
    (u : A → B → ℚ) {α : ℚ} (hα : 0 < α)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂) :
    let G := zeroSumGame u
    let p := mwuSolveZeroSum G α K₁ K₂
    IsMixed p.1 ∧ IsMixed p.2 ∧
    (∀ σ₁' : A → ℚ, IsMixed σ₁' → eu₁ G σ₁' p.2 ≤ eu₁ G p.1 p.2 + α) ∧
    (∀ σ₂' : B → ℚ, IsMixed σ₂' → eu₁ G p.1 p.2 - α ≤ eu₁ G p.1 σ₂') := by
  intro G p
  set η := mwuStageEta G α
  set T := mwuStageRounds G α K₁ K₂
  set ε := α / 2
  have hε : 0 < ε := by positivity
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have h2M_pos : 0 < 2 * payoffBound G := by linarith
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := le_trans hη4 (by norm_num)
  have hη_eps : 12 * payoffBound G * η ≤ ε / 2 := by
    have hle : η ≤ ε / (24 * payoffBound G) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℚ) ≤ 24 * payoffBound G)
    rw [mul_div_cancel₀ _ (by linarith)] at hmul
    linarith
  have hT_pos : 0 < T := Nat.succ_pos _
  have hTQ_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT_pos
  set Kmax : ℚ := max (K₁ : ℚ) (K₂ : ℚ)
  have hT_gt : 4 * payoffBound G * (Kmax + 1 / 2) / (η * ε) < (T : ℚ) := by
    have h := Nat.lt_floor_add_one (4 * payoffBound G * (Kmax + 1 / 2) / (η * ε))
    exact_mod_cast h
  have hterm_le : 2 * payoffBound G * ((Kmax + 1 / 2) / η) / (T : ℚ) ≤ ε / 2 := by
    have hηε_pos : 0 < η * ε := mul_pos hη_pos hε
    have h1 : 4 * payoffBound G * (Kmax + 1 / 2) < (T : ℚ) * (η * ε) :=
      (div_lt_iff₀ hηε_pos).mp hT_gt
    have h2 : 2 * payoffBound G * ((Kmax + 1 / 2) / η) ≤ (ε / 2) * (T : ℚ) := by
      have h3 : 2 * payoffBound G * ((Kmax + 1 / 2) / η) * η =
          2 * payoffBound G * (Kmax + 1 / 2) := by
        field_simp [ne_of_gt hη_pos]
      nlinarith
    exact (div_le_iff₀ hTQ_pos).mpr h2
  have hall := mwuSelfPlay_eq_mwuWeights G hη_pos hη2
  have hσ₁_mix : ∀ t, IsMixed (mwuPlay₁ G η t) := fun t => (hall t).2.2.2.2.1
  have hσ₂_mix : ∀ t, IsMixed (mwuPlay₂ G η t) := fun t => (hall t).2.2.2.2.2
  have hloss₁ := gameLoss₁_bounds G hσ₂_mix
  have hloss₂ := gameLoss₂_bounds G hσ₁_mix
  have hplay₁_eq : ∀ t a, mwuPlay₁ G η t a = mwuDist η (gameLoss₁ G (mwuPlay₂ G η)) t a := by
    intro t a; unfold mwuPlay₁ mwuDist mwuTotal; rw [(hall t).1]
  have hplay₂_eq : ∀ t b, mwuPlay₂ G η t b = mwuDist η (gameLoss₂ G (mwuPlay₁ G η)) t b := by
    intro t b; unfold mwuPlay₂ mwuDist mwuTotal; rw [(hall t).2.1]
  -- Establish `IsEpsCCE G (empJoint ...) ε` directly from `mwu_additive_regret_bound`:
  have hcce : IsEpsCCE G (empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T) ε := by
    refine ⟨empJoint_isMixed hT_pos hσ₁_mix hσ₂_mix, fun a' => ?_, fun b' => ?_⟩
    · have hreg := mwu_additive_regret_bound hη_pos hη4 hloss₁ hK₁ T a'
      have hid_base : ∑ q : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T q * G.u₁ q.1 q.2 =
          (∑ t ∈ Finset.range T, eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) := by
        unfold empJoint eu₁ eu₁Pure
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type]; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hid_dev : ∑ q : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T q * G.u₁ a' q.2 =
          (∑ t ∈ Finset.range T, eu₁Pure G a' (mwuPlay₂ G η t)) / (T : ℚ) := by
        unfold empJoint eu₁Pure
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ b : B, ∑ a : A, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₁ a' b =
            mwuPlay₂ G η t b * G.u₁ a' b := fun b => by
          have hrew : (∑ a : A, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₁ a' b) =
              (∑ a : A, mwuPlay₁ G η t a) * (mwuPlay₂ G η t b * G.u₁ a' b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [hrew, (hσ₁_mix t).2, one_mul]
        simp only [hinner]
      have hloss_diff : ∀ t,
          eu₁Pure G a' (mwuPlay₂ G η t) - eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t) =
          2 * payoffBound G *
            (mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t - gameLoss₁ G (mwuPlay₂ G η) t a') := by
        intro t
        have hexp : mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t =
            (payoffBound G - eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (2 * payoffBound G) := by
          unfold mwuExpLoss eu₁
          simp_rw [← hplay₁_eq t]
          unfold gameLoss₁
          simp only [mul_div_assoc', ← Finset.sum_div, mul_sub,
            Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ₁_mix t).2, one_mul]
        rw [hexp]; unfold gameLoss₁; field_simp [ne_of_gt h2M_pos]; ring
      rw [hid_dev, hid_base]
      have hdiff_eq :
          (∑ t ∈ Finset.range T, eu₁Pure G a' (mwuPlay₂ G η t)) / (T : ℚ) -
          (∑ t ∈ Finset.range T, eu₁ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) =
          2 * payoffBound G *
            ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t) -
             (∑ t ∈ Finset.range T, gameLoss₁ G (mwuPlay₂ G η) t a')) / (T : ℚ) := by
        rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun t _ => hloss_diff t
      have hK_le : ((K₁ : ℚ) + 1 / 2) / η ≤ (Kmax + 1 / 2) / η :=
        div_le_div_of_nonneg_right (by linarith [le_max_left (K₁ : ℚ) (K₂ : ℚ)]) hη_pos.le
      have hbound :
          2 * payoffBound G *
            ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₁ G (mwuPlay₂ G η)) t) -
             (∑ t ∈ Finset.range T, gameLoss₁ G (mwuPlay₂ G η) t a')) / (T : ℚ) ≤ ε := by
        calc _ ≤ 2 * payoffBound G * (((K₁ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg h2M_pos.le) hTQ_pos.le
          _ ≤ 2 * payoffBound G * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) h2M_pos.le) hTQ_pos.le
          _ = 2 * payoffBound G * ((Kmax + 1 / 2) / η) / (T : ℚ) + 12 * payoffBound G * η := by
              field_simp [ne_of_gt hTQ_pos]; ring
          _ ≤ ε / 2 + ε / 2 := add_le_add hterm_le hη_eps
          _ = ε := by ring
      linarith
    · have hreg := mwu_additive_regret_bound hη_pos hη4 hloss₂ hK₂ T b'
      have hid_base : ∑ q : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T q * G.u₂ q.1 q.2 =
          (∑ t ∈ Finset.range T, eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) := by
        unfold empJoint eu₂ eu₂Pure
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      have hid_dev : ∑ q : A × B, empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T q * G.u₂ q.1 b' =
          (∑ t ∈ Finset.range T, eu₂Pure G (mwuPlay₁ G η t) b') / (T : ℚ) := by
        unfold empJoint eu₂Pure
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type]
        have hinner : ∀ a : A, ∑ b : B, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₂ a b' =
            mwuPlay₁ G η t a * G.u₂ a b' := fun a => by
          have hrew : (∑ b : B, mwuPlay₁ G η t a * mwuPlay₂ G η t b * G.u₂ a b') =
              (∑ b : B, mwuPlay₂ G η t b) * (mwuPlay₁ G η t a * G.u₂ a b') := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
          rw [hrew, (hσ₂_mix t).2, one_mul]
        simp only [hinner]
      have hloss_diff : ∀ t,
          eu₂Pure G (mwuPlay₁ G η t) b' - eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t) =
          2 * payoffBound G *
            (mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t - gameLoss₂ G (mwuPlay₁ G η) t b') := by
        intro t
        have hexp : mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t =
            (payoffBound G - eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (2 * payoffBound G) := by
          unfold mwuExpLoss eu₂
          simp_rw [← hplay₂_eq t]
          unfold gameLoss₂
          simp only [mul_div_assoc', ← Finset.sum_div, mul_sub,
            Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ₂_mix t).2, one_mul]
        rw [hexp]; unfold gameLoss₂; field_simp [ne_of_gt h2M_pos]; ring
      rw [hid_dev, hid_base]
      have hdiff_eq :
          (∑ t ∈ Finset.range T, eu₂Pure G (mwuPlay₁ G η t) b') / (T : ℚ) -
          (∑ t ∈ Finset.range T, eu₂ G (mwuPlay₁ G η t) (mwuPlay₂ G η t)) / (T : ℚ) =
          2 * payoffBound G *
            ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t) -
             (∑ t ∈ Finset.range T, gameLoss₂ G (mwuPlay₁ G η) t b')) / (T : ℚ) := by
        rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun t _ => hloss_diff t
      have hK_le : ((K₂ : ℚ) + 1 / 2) / η ≤ (Kmax + 1 / 2) / η :=
        div_le_div_of_nonneg_right (by linarith [le_max_right (K₁ : ℚ) (K₂ : ℚ)]) hη_pos.le
      have hbound :
          2 * payoffBound G *
            ((∑ t ∈ Finset.range T, mwuExpLoss η (gameLoss₂ G (mwuPlay₁ G η)) t) -
             (∑ t ∈ Finset.range T, gameLoss₂ G (mwuPlay₁ G η) t b')) / (T : ℚ) ≤ ε := by
        calc _ ≤ 2 * payoffBound G * (((K₂ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg h2M_pos.le) hTQ_pos.le
          _ ≤ 2 * payoffBound G * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ)) / (T : ℚ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) h2M_pos.le) hTQ_pos.le
          _ = 2 * payoffBound G * ((Kmax + 1 / 2) / η) / (T : ℚ) + 12 * payoffBound G * η := by
              field_simp [ne_of_gt hTQ_pos]; ring
          _ ≤ ε / 2 + ε / 2 := add_le_add hterm_le hη_eps
          _ = ε := by ring
      linarith
  have hnash := (zeroSum_cce_marginals_are_nash u hcce).1
  rw [marg₁_empJoint_eq_mwuAvg₁ G hη_pos hη2 T, marg₂_empJoint_eq_mwuAvg₂ G hη_pos hη2 T] at hnash
  have h2ε : 2 * ε = α := by dsimp [ε]; ring
  rw [h2ε] at hnash
  refine ⟨hnash.1.1, hnash.2.1, hnash.1.2, fun σ₂' hσ₂' => ?_⟩
  have h2 := hnash.2.2 σ₂' hσ₂'
  rw [eu₂_zeroSumGame, eu₂_zeroSumGame] at h2
  change -eu₁ G p.1 σ₂' ≤ -eu₁ G p.1 p.2 + α at h2
  linarith

/-- **100% Computable Rational MWU Shapley Value Iteration (`shapleyMwuVI`)**:
Runs `k` Bellman value-iteration sweeps from `V₀ = 0`, solving every stage zero-sum game with
`mwuSolveZeroSum` to accuracy `α`. Completely executable over `ℚ`! -/
def shapleyMwuVI (G : StochasticGame S A B) (α : ℚ) (K₁ K₂ : ℕ) : ℕ → S → ℚ :=
  inexactVI G (fun V s => mwuSolveZeroSum (stageGame G V s) α K₁ K₂)

/-- Computable Player-1 stationary Markov policy extracted after `k` MWU-Shapley sweeps. -/
def shapleyMwuPol₁ (G : StochasticGame S A B) (α : ℚ) (K₁ K₂ k : ℕ) (s : S) : A → ℚ :=
  (mwuSolveZeroSum (stageGame G (shapleyMwuVI G α K₁ K₂ k) s) α K₁ K₂).1

/-- Computable Player-2 stationary Markov policy extracted after `k` MWU-Shapley sweeps. -/
def shapleyMwuPol₂ (G : StochasticGame S A B) (α : ℚ) (K₁ K₂ k : ℕ) (s : S) : B → ℚ :=
  (mwuSolveZeroSum (stageGame G (shapleyMwuVI G α K₁ K₂ k) s) α K₁ K₂).2

/-- Elementary rational decay lemma: for `0 ≤ γ < 1`, `0 ≤ C`, and `0 < η`, there exists `k : ℕ`
with `γ ^ k * C ≤ η` (proved via Bernoulli's inequality `(1 + t)^k ≥ 1 + k * t`, zero `ℝ`!). -/
theorem exists_pow_mul_le {γ C η : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (_hC : 0 ≤ C) (hη : 0 < η) :
    ∃ k : ℕ, γ ^ k * C ≤ η := by
  by_cases hγz : γ = 0
  · refine ⟨1, ?_⟩; subst hγz; simp; linarith
  have hγpos : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
  let t : ℚ := (1 - γ) / γ
  have ht_pos : 0 < t := div_pos (by linarith) hγpos
  have h1t : 1 + t = 1 / γ := by
    dsimp [t]; field_simp [ne_of_gt hγpos]; ring
  obtain ⟨k, hk⟩ := exists_nat_gt (C / (η * t))
  refine ⟨k, ?_⟩
  have hbern : 1 + (k : ℚ) * t ≤ (1 + t) ^ k := one_add_mul_le_pow (by linarith) k
  rw [h1t, one_div, inv_pow] at hbern
  have hpow_pos : 0 < γ ^ k := pow_pos hγpos k
  have hC_le : C ≤ η * (k : ℚ) * t := by
    have h1 := (div_lt_iff₀ (mul_pos hη ht_pos)).mp hk
    linarith
  have hge : C / η ≤ (γ ^ k)⁻¹ := by
    rw [div_le_iff₀ hη]
    have : (k : ℚ) * t ≤ (γ ^ k)⁻¹ := by linarith
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hge hpow_pos.le
  rw [mul_inv_cancel₀ (ne_of_gt hpow_pos)] at hmul
  have hfin : γ ^ k * C / η ≤ 1 := by simpa [mul_div_assoc] using hmul
  exact (div_le_one hη).mp hfin

/-- **FLAGSHIP COMPUTABLE `ℚ`-EXACT SHAPLEY STOCHASTIC GAMES THEOREM
(`shapley_computable_eps_optimal_rat`)**:
For **EVERY** finite discounted zero-sum stochastic game `G : StochasticGame S A B` and **EVERY**
rational tolerance `ε > 0`, there exist explicit computable rational stage tolerance `α > 0`,
iteration count `k : ℕ`, and horizon threshold `H₀ : ℕ` such that the **100% computable**
value vector `V := shapleyMwuVI G α K₁ K₂ k` and stationary Markov policies
`(π₁, π₂) := (shapleyMwuPol₁ G α K₁ K₂ k, shapleyMwuPol₂ G α K₁ K₂ k)` satisfy:
1. **`(ε * (1 - G.γ) / 4)`-Approximate Shapley Saddle Point**,
2. **Stationary Fixed-Point `(ε / 4)`-Optimality** against EVERY exact stationary policy value
   `W = evalOp G π₁' π₂ W` (and symmetrically for Player 2), AND
3. **Finite-Horizon `ε`-Minimax Optimality** across EVERY horizon `H ≥ H₀` and EVERY starting
   state `s : S`, against **ALL** non-stationary time-varying Markov deviations `(π₁', π₂')`:
   `nsHorizonVal G π₁' (fun _ => π₂) H s - nsHorizonVal G (fun _ => π₁) π₂' H s ≤ ε`! -/
theorem shapley_computable_eps_optimal_rat [Nonempty S] [Nonempty A] [Nonempty B]
    (G : StochasticGame S A B) {ε : ℚ} (hε : 0 < ε)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂) :
    ∃ (α : ℚ) (k H₀ : ℕ), 0 < α ∧
      let V := shapleyMwuVI G α K₁ K₂ k
      let π₁ := shapleyMwuPol₁ G α K₁ K₂ k
      let π₂ := shapleyMwuPol₂ G α K₁ K₂ k
      IsApproxShapleySaddle G (ε * (1 - G.γ) / 4) V π₁ π₂ ∧
      (∀ (π₁' : S → A → ℚ) (W : S → ℚ), (∀ s, IsMixed (π₁' s)) →
        (∀ s, W s = evalOp G π₁' π₂ W s) → ∀ s, W s ≤ V s + ε / 4) ∧
      (∀ (π₂' : S → B → ℚ) (W : S → ℚ), (∀ s, IsMixed (π₂' s)) →
        (∀ s, W s = evalOp G π₁ π₂' W s) → ∀ s, V s - ε / 4 ≤ W s) ∧
      (∀ (H : ℕ), H ≥ H₀ →
        ∀ (π₁' : ℕ → S → A → ℚ) (π₂' : ℕ → S → B → ℚ),
          (∀ t s, IsMixed (π₁' t s)) → (∀ t s, IsMixed (π₂' t s)) →
          ∀ s, nsHorizonVal G π₁' (fun _ => π₂) H s -
               nsHorizonVal G (fun _ => π₁) π₂' H s ≤ ε) := by
  have h1γ : 0 < 1 - G.γ := by linarith [G.γ_lt_one]
  -- Choose uniform reward bound `Rmax ≥ 0`
  let Rmax : ℚ := finMax (fun p : S × A × B => |G.reward p.1 p.2.1 p.2.2|)
  have hRmax : ∀ s a b, |G.reward s a b| ≤ Rmax := fun s a b =>
    le_finMax (fun p : S × A × B => |G.reward p.1 p.2.1 p.2.2|) (s, a, b)
  have hRmax_nn : 0 ≤ Rmax := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    exact le_trans (abs_nonneg _) (hRmax s₀ a₀ b₀)
  -- Choose `α > 0` so `2 * α / (1 - γ) + α ≤ ε * (1 - γ) / 8`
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
  -- Choose `k : ℕ` so `G.γ ^ k * Rmax ≤ δTarget / 2`
  obtain ⟨k, hk⟩ := exists_pow_mul_le G.γ_nonneg G.γ_lt_one hRmax_nn (by linarith : 0 < δTarget / 2)
  have hsol : IsStageSaddleSolver G α (fun V s => mwuSolveZeroSum (stageGame G V s) α K₁ K₂) :=
    fun V s => mwuSolveZeroSum_is_eps_saddle (stagePayoff G V s) hα_pos hK₁ hK₂
  have hsad_raw := inexactVI_produces_approxShapleySaddle G hα_pos.le hRmax hsol k
  dsimp only at hsad_raw
  have hsad : IsApproxShapleySaddle G δTarget
      (shapleyMwuVI G α K₁ K₂ k) (shapleyMwuPol₁ G α K₁ K₂ k) (shapleyMwuPol₂ G α K₁ K₂ k) := by
    refine ⟨hsad_raw.1, hsad_raw.2.1, fun s σ₁' hσ₁' => ?_, fun s σ₂' hσ₂' => ?_⟩
    · have h1 := hsad_raw.2.2.1 s σ₁' hσ₁'
      change eu₁ (stageGame G (shapleyMwuVI G α K₁ K₂ k) s) σ₁'
        (shapleyMwuPol₂ G α K₁ K₂ k s) ≤ shapleyMwuVI G α K₁ K₂ k s + _ at h1
      linarith
    · have h1 := hsad_raw.2.2.2 s σ₂' hσ₂'
      change shapleyMwuVI G α K₁ K₂ k s - _ ≤
        eu₁ (stageGame G (shapleyMwuVI G α K₁ K₂ k) s)
          (shapleyMwuPol₁ G α K₁ K₂ k s) σ₂' at h1
      linarith
  -- Bound `Vmax = max_s |V s|` and pick `H₀` so `γ^H₀ * Vmax ≤ ε / 4`!
  set V := shapleyMwuVI G α K₁ K₂ k
  set π₁ := shapleyMwuPol₁ G α K₁ K₂ k
  set π₂ := shapleyMwuPol₂ G α K₁ K₂ k
  let Vmax : ℚ := finMax (fun s : S => |V s|)
  have hVmax : ∀ s, |V s| ≤ Vmax := fun s => le_finMax (fun u : S => |V u|) s
  have hVmax_nn : 0 ≤ Vmax := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact le_trans (abs_nonneg _) (hVmax s₀)
  obtain ⟨H₀, hH₀⟩ := exists_pow_mul_le G.γ_nonneg G.γ_lt_one hVmax_nn (by linarith : 0 < ε / 4)
  have hδdiv : δTarget / (1 - G.γ) = ε / 4 := by
    dsimp [δTarget]; field_simp [ne_of_gt h1γ]
  refine ⟨α, k, H₀, hα_pos, hsad, ?_, ?_, ?_⟩
  · intro π₁' W hπ₁' hW s
    have h := approxShapleySaddle_fixedPoint_upper G hsad hπ₁' hW s
    rw [hδdiv] at h; exact h
  · intro π₂' W hπ₂' hW s
    have h := approxShapleySaddle_fixedPoint_lower G hsad hπ₂' hW s
    rw [hδdiv] at h; exact h
  · intro H hH π₁' π₂' hπ₁' hπ₂' s
    have hup := approxShapleySaddle_nsHorizon_upper G hsad hVmax π₁' hπ₁' H s
    have hlo := approxShapleySaddle_nsHorizon_lower G hsad hVmax π₂' hπ₂' H s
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

end ComputableShapleyMWU

/-! ## §4 Concrete 2-State Discounted Stochastic Game Benchmark -/

section Benchmark

/-- Concrete 2-state (`Bool`), 2-action (`Bool`) discounted stochastic game (`γ = 1 / 2`):
- In state `true` ("Matching Pennies state"): Matching Pennies reward `±1`, stays in `true` if
  actions match (`a = b`), transitions to `false` if actions mismatch (`a ≠ b`).
- In state `false` ("Safe/Absorbing state"): reward `2` if `a = true`, `0` if `a = false`, always
  stays in `false`.
Exact rational `0`-Shapley saddle point: `V(false) = 4` (since `2 + (1/2) * 4 = 4`) and
`V(true) = 4 / 3` (since `(1/2) * ((1/2) * V(true) + (1/2) * 4) = V(true)` under uniform play). -/
def twoStateGame : StochasticGame Bool Bool Bool where
  reward s a b :=
    if s then (if a = b then 1 else -1)
    else (if a then 2 else 0)
  trans s a b s' :=
    if s then (if s' = (a == b) then 1 else 0)
    else (if s' = false then 1 else 0)
  trans_isMixed s a b := by
    refine ⟨fun s' => by cases s <;> cases a <;> cases b <;> cases s' <;> norm_num, ?_⟩
    cases s <;> cases a <;> cases b <;> simp
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

def twoStateVal : Bool → ℚ
  | true => 4 / 3
  | false => 4

def twoStatePol₁ : Bool → Bool → ℚ
  | true, _ => 1 / 2
  | false, true => 1
  | false, false => 0

def twoStatePol₂ : Bool → Bool → ℚ
  | true, _ => 1 / 2
  | false, _ => 1 / 2

/-- Kernel-verified exact `0`-Shapley saddle point for `twoStateGame`! -/
theorem twoStateGame_exact_shapley_saddle :
    IsApproxShapleySaddle twoStateGame 0 twoStateVal twoStatePol₁ twoStatePol₂ := by
  have hπ₁ : ∀ s, IsMixed (twoStatePol₁ s) := fun s => by
    cases s
    · refine ⟨fun a => by cases a <;> norm_num [twoStatePol₁], by simp [twoStatePol₁]⟩
    · refine ⟨fun a => by cases a <;> norm_num [twoStatePol₁], by simp [twoStatePol₁]⟩
  have hπ₂ : ∀ s, IsMixed (twoStatePol₂ s) := fun s => by
    cases s <;>
      exact ⟨fun b => by cases b <;> norm_num [twoStatePol₂], by simp [twoStatePol₂]⟩
  refine ⟨hπ₁, hπ₂, fun s σ₁' hσ₁' => ?_, fun s σ₂' hσ₂' => ?_⟩
  · cases s
    · -- State `false`: `stagePayoff = (2 + 2) = 4` for `a = true`, `0 + 2 = 2` for `a = false`
      have hsum : σ₁' true + σ₁' false = 1 := by simpa [Fintype.sum_bool] using hσ₁'.2
      have hnn := hσ₁'.1 false
      simp [eu₁, eu₁Pure, stageGame, zeroSumGame, stagePayoff, twoStateGame, twoStateVal,
        twoStatePol₂]
      linarith
    · -- State `true`: both actions give exact `4 / 3` against `(1/2, 1/2)`!
      have hsum : σ₁' true + σ₁' false = 1 := by simpa [Fintype.sum_bool] using hσ₁'.2
      simp [eu₁, eu₁Pure, stageGame, zeroSumGame, stagePayoff, twoStateGame, twoStateVal,
        twoStatePol₂]
      linarith
  · cases s
    · -- State `false`: `π₁ false = e_true` gives exact `4` against ANY `σ₂'`!
      have hsum : σ₂' true + σ₂' false = 1 := by simpa [Fintype.sum_bool] using hσ₂'.2
      simp [eu₁, eu₁Pure, stageGame, zeroSumGame, stagePayoff, twoStateGame, twoStateVal,
        twoStatePol₁]
      linarith
    · -- State `true`: `π₁ true = (1/2, 1/2)` gives exact `4 / 3` against ANY `σ₂'`!
      have hsum : σ₂' true + σ₂' false = 1 := by simpa [Fintype.sum_bool] using hσ₂'.2
      simp [eu₁, eu₁Pure, stageGame, zeroSumGame, stagePayoff, twoStateGame, twoStateVal,
        twoStatePol₁]
      linarith

end Benchmark

end Rati.LogicalInduction.StochasticGames
