/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Cartesian.InfraBayesian
import Rati.LogicalInduction.ReflectiveOracle
import Rati.LogicalInduction.Online

/-!
# Strong Infra-Bayesian Minimax, Computable Minimax Solvers, & Blum–Mansour Aumann CE

This module connects `Rati.Cartesian.InfraBayesian`, `Rati.LogicalInduction.ReflectiveOracle`,
and `Rati.LogicalInduction.Online` into three cross-cutting, **100% `ℝ`-free over `ℚ`** results:

## Main Results

1. **§1 Constructive `ℝ`-Free Strong Infra-Bayesian Minimax Duality & Infra-Bayesian Nash**:
   * `InfraDist.mix`: convex mixture of `sa`-measures in an `InfraDist E`, proving exact
     bilinearity of `(Θ.mix lam).eval (mixedPayoff U σ)` even with nonzero affine offsets `b ≠ 0`!
   * **`infra_strong_minimax_rat`**: upgrades `InfraBayesian.infra_le_dual_minimax` from weak
     duality to **strong `ℝ`-free minimax equality over `ℚ`**: for every finite `InfraDist E`,
     finite action space `A`, payoff `U : A → E → ℚ`, and `ε > 0`, there exist a rational mixed
     policy `σ* ∈ Δ_A` and a matching rational mixed worst-case Nature `sa`-measure `lam*` with
     duality gap `≤ ε` (zero `ℝ`, zero Hahn–Banach, zero LP duality!).
   * **`chu_strong_minimax_rat`**: direct randomized Chu-dual strong minimax equality on any
     finite `CartesianFrame W`.
   * **`approx_infra_nash_rat`**: constructive `ℝ`-free existence of rational `ε`-**Infra-Bayesian
     / Ambiguity-Averse Nash Equilibria** for any finite 2-player game with Knightian `InfraDist`
     uncertainty, proved via a clean 4-player Murphy reduction to `approx_nash_nplayer_rat`!

2. **§2 Executable `ℚ`-Exact MWU Minimax Solver (`Online.lean` → Zero-Sum Nash)**:
   * `marg₁`, `marg₂`, **`zeroSum_cce_marginals_are_nash`**: the marginals of ANY `ε`-CCE of a
     zero-sum game automatically form a `(2 * ε)`-Nash equilibrium and `(2 * ε)`-Minimax saddle
     point!
   * **`mwu_computable_minimax_solver`**: 100% executable `ℚ`-exact Minimax solver (`mwuAvg₁`,
     `mwuAvg₂`) converging in `O(log(|A| + |B|) / ε²)` rational steps without Sperner grids.
   * Concrete **Rock–Paper–Scissors (`rpsGame`)** & kernel-evaluated rational benchmarks.

3. **§3 Computable `ℚ`-Native Blum–Mansour Swap-Regret → Full Aumann Correlated Equilibrium**:
   * `approx_stationary_dist_rat`: every finite rational row-stochastic matrix admits a rational
     `α`-stationary distribution via `Sperner.approx_brouwer_simplex_rat`.
   * `stationaryBool` / `stationaryBool_exact`: 100% computable closed-form **exact `0`-stationary
     distribution** for any 2×2 rational row-stochastic matrix!
   * **`blum_mansour_swap_regret_bound`** & **`blum_mansour_converges_to_eps_aumannCE`**: running
     `|A|` copies of `Online.mwuDist` with `α`-stationary play achieves vanishing swap regret and
     converges to a **full Aumann swap-map `ε`-Correlated Equilibrium (`IsEpsAumannCE`)**!
   * **`bmSelfPlayBool`** & **`bmSelfPlayBool_converges_to_eps_aumannCE`**: 100% executable,
     zero-Sperner rational Blum–Mansour self-play for arbitrary 2×2 games (e.g., Chicken /
     Hawk–Dove), provably converging to full Aumann `ε`-CE!
-/

namespace Rati.LogicalInduction.EquilibriumDynamics

open scoped BigOperators
open Rati.Math Rati.Math.Sperner Rati.Cartesian Rati.Cartesian.InfraBayesian
  Rati.LogicalInduction Rati.LogicalInduction.Online Rati.LogicalInduction.ReflectiveOracle

/-! ## §1 Constructive `ℝ`-Free Strong Infra-Bayesian Minimax & Infra-Bayesian Nash -/

section InfraMinimaxAndNash

/-- Convex mixture `∑ i, lam i • (Θ.val i)` of the `sa`-measures in an `InfraDist E`. -/
def infraMix {E : Type} (Θ : InfraDist E) (lam : Θ.Idx → ℚ) (hlam : ∀ i, 0 ≤ lam i) :
    AMeasure E where
  m e := ∑ i : Θ.Idx, lam i * (Θ.val i).m e
  b := ∑ i : Θ.Idx, lam i * (Θ.val i).b
  m_nonneg e := Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) ((Θ.val i).m_nonneg e)

/-- Exact linearity of `infraMix` evaluation in the mixture weights `lam`. -/
theorem infraMix_eval {E : Type} [Fintype E] (Θ : InfraDist E)
    (lam : Θ.Idx → ℚ) (hlam : ∀ i, 0 ≤ lam i) (f : E → ℚ) :
    (infraMix Θ lam hlam).eval f = ∑ i : Θ.Idx, lam i * (Θ.val i).eval f := by
  unfold AMeasure.eval infraMix
  simp only [Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Mixed action payoff function `e ↦ ∑ a, σ a * U a e`. -/
def mixedPayoff {A E : Type} [Fintype A] (U : A → E → ℚ) (σ : A → ℚ) (e : E) : ℚ :=
  ∑ a : A, σ a * U a e

/-- **Exact Linearity of `AMeasure.eval` in Mixed Actions `σ ∈ Δ_A`** (holds even with nonzero
affine offset `μ.b ≠ 0`!). -/
theorem aMeasure_eval_mixedPayoff {A E : Type} [Fintype A] [Fintype E]
    (μ : AMeasure E) (U : A → E → ℚ) {σ : A → ℚ} (hσ : IsMixed σ) :
    μ.eval (mixedPayoff U σ) = ∑ a : A, σ a * μ.eval (U a) := by
  unfold AMeasure.eval mixedPayoff
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hσ.2, one_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring

/-- Exact bilinearity of `(infraMix Θ lam).eval (mixedPayoff U σ)` with the zero-sum game
`u(a, i) = (Θ.val i).eval (U a)`. -/
theorem infraMix_eval_mixedPayoff_eq_eu₁ {A E : Type} [Fintype A] [Fintype E]
    (Θ : InfraDist E) (U : A → E → ℚ) {σ : A → ℚ} (hσ : IsMixed σ)
    {lam : Θ.Idx → ℚ} (hlam : ∀ i, 0 ≤ lam i) :
    (infraMix Θ lam hlam).eval (mixedPayoff U σ) =
      eu₁ (zeroSumGame fun a (i : Θ.Idx) => (Θ.val i).eval (U a)) σ lam := by
  rw [infraMix_eval]
  simp_rw [aMeasure_eval_mixedPayoff _ U hσ, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold eu₁ eu₁Pure zeroSumGame
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- Lower expectation `Θ.eval f` is bounded above by every convex mixture `(infraMix Θ lam).eval f`
(`lam ∈ Δ_{Θ.Idx}`). -/
theorem infraEval_le_infraMix {E : Type} [Fintype E] (Θ : InfraDist E)
    {lam : Θ.Idx → ℚ} (hlam : IsMixed lam) (f : E → ℚ) :
    Θ.eval f ≤ (infraMix Θ lam hlam.1).eval f := by
  rw [infraMix_eval]
  calc Θ.eval f = (∑ i : Θ.Idx, lam i) * Θ.eval f := by rw [hlam.2, one_mul]
    _ = ∑ i : Θ.Idx, lam i * Θ.eval f := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Θ.Idx, lam i * (Θ.val i).eval f :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (finMin_le (fun j : Θ.Idx => (Θ.val j).eval f) i) (hlam.1 i)

/-- **FLAGSHIP CONSTRUCTIVE `ℝ`-FREE STRONG INFRA-BAYESIAN MINIMAX DUALITY OVER `ℚ`**:
Upgrades `InfraBayesian.infra_le_dual_minimax` from weak duality to strong `ε`-minimax equality!
For ANY finite action space `A`, finite environment `E`, arbitrary `InfraDist E` (`Θ`, including
nonzero affine offsets `b ≠ 0`), rational payoff `U : A → E → ℚ`, and EVERY `ε > 0`, there exist:
* a rational mixed policy `σ* ∈ Δ_A`, and
* a rational mixed worst-case Nature `sa`-measure `lam* ∈ Δ_{Θ.Idx}`
such that:
1. **Strong Minimax Duality Gap `≤ ε`**:
   `finMax (fun a => (infraMix Θ lam* hlam*.1).eval (U a)) - Θ.eval (mixedPayoff U σ*) ≤ ε`,
2. **Agent `ε`-Maximin Optimality**:
   `∀ σ' ∈ Δ_A, Θ.eval (mixedPayoff U σ') ≤ Θ.eval (mixedPayoff U σ*) + ε`, and
3. **Nature `ε`-Minimax Optimality**:
   `∀ lam' ∈ Δ_{Θ.Idx}, finMax (fun a => (infraMix Θ lam* hlam*.1).eval (U a)) ≤`
   `  finMax (fun a => (infraMix Θ lam' hlam'.1).eval (U a)) + ε`! -/
theorem infra_strong_minimax_rat {A E : Type} [Fintype A] [Nonempty A] [Fintype E]
    (Θ : InfraDist E) (U : A → E → ℚ) {ε : ℚ} (hε : 0 < ε) :
    ∃ (σStar : A → ℚ) (lamStar : Θ.Idx → ℚ) (_ : IsMixed σStar) (hlam : IsMixed lamStar),
      finMax (fun a : A => (infraMix Θ lamStar hlam.1).eval (U a)) -
        Θ.eval (mixedPayoff U σStar) ≤ ε ∧
      (∀ σ' : A → ℚ, IsMixed σ' →
        Θ.eval (mixedPayoff U σ') ≤ Θ.eval (mixedPayoff U σStar) + ε) ∧
      (∀ (lam' : Θ.Idx → ℚ) (hlam' : IsMixed lam'),
        finMax (fun a : A => (infraMix Θ lamStar hlam.1).eval (U a)) ≤
          finMax (fun a : A => (infraMix Θ lam' hlam'.1).eval (U a)) + ε) := by
  classical
  let u : A → Θ.Idx → ℚ := fun a i => (Θ.val i).eval (U a)
  obtain ⟨σStar, lamStar, hσ, hlam, h1, h2, hgap⟩ := minimax_von_neumann_rat u hε
  refine ⟨σStar, lamStar, hσ, hlam, ?_, ?_, ?_⟩
  · -- (1) Strong minimax duality gap ≤ ε
    obtain ⟨aMax, haMax⟩ := finMax_exists (fun a : A => (infraMix Θ lamStar hlam.1).eval (U a))
    obtain ⟨iMin, hiMin⟩ := finMin_exists (fun i : Θ.Idx => (Θ.val i).eval (mixedPayoff U σStar))
    have hA_pure : mixedPayoff U (pureMixed aMax) = U aMax := by
      funext e; unfold mixedPayoff pureMixed; simp
    have hA_val : finMax (fun a : A => (infraMix Θ lamStar hlam.1).eval (U a)) =
        eu₁ (zeroSumGame u) (pureMixed aMax) lamStar := by
      rw [haMax, ← hA_pure, infraMix_eval_mixedPayoff_eq_eu₁ Θ U (pureMixed_isMixed aMax) hlam.1]
    have hI_val : Θ.eval (mixedPayoff U σStar) =
        eu₁ (zeroSumGame u) σStar (pureMixed iMin) := by
      change finMin (fun i : Θ.Idx => (Θ.val i).eval (mixedPayoff U σStar)) = _
      rw [hiMin, aMeasure_eval_mixedPayoff (Θ.val iMin) U hσ]
      unfold eu₁ eu₁Pure zeroSumGame pureMixed u
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    rw [hA_val, hI_val]
    exact hgap (pureMixed aMax) (pureMixed iMin) (pureMixed_isMixed aMax) (pureMixed_isMixed iMin)
  · -- (2) Agent ε-maximin optimality
    intro σ' hσ'
    have hlo : Θ.eval (mixedPayoff U σ') ≤ (infraMix Θ lamStar hlam.1).eval (mixedPayoff U σ') :=
      infraEval_le_infraMix Θ hlam (mixedPayoff U σ')
    rw [infraMix_eval_mixedPayoff_eq_eu₁ Θ U hσ' hlam.1] at hlo
    obtain ⟨iMin, hiMin⟩ := finMin_exists (fun i : Θ.Idx => (Θ.val i).eval (mixedPayoff U σStar))
    have hI_val : Θ.eval (mixedPayoff U σStar) =
        eu₁ (zeroSumGame u) σStar (pureMixed iMin) := by
      change finMin (fun i : Θ.Idx => (Θ.val i).eval (mixedPayoff U σStar)) = _
      rw [hiMin, aMeasure_eval_mixedPayoff (Θ.val iMin) U hσ]
      unfold eu₁ eu₁Pure zeroSumGame pureMixed u
      refine Finset.sum_congr rfl fun a _ => by simp
    have hg := hgap σ' (pureMixed iMin) hσ' (pureMixed_isMixed iMin)
    linarith
  · -- (3) Nature ε-minimax optimality
    intro lam' hlam'
    obtain ⟨aMax, haMax⟩ := finMax_exists (fun a : A => (infraMix Θ lamStar hlam.1).eval (U a))
    have hA_pure : mixedPayoff U (pureMixed aMax) = U aMax := by
      funext e; unfold mixedPayoff pureMixed; simp
    have hA_val : finMax (fun a : A => (infraMix Θ lamStar hlam.1).eval (U a)) =
        eu₁ (zeroSumGame u) (pureMixed aMax) lamStar := by
      rw [haMax, ← hA_pure, infraMix_eval_mixedPayoff_eq_eu₁ Θ U (pureMixed_isMixed aMax) hlam.1]
    have hhi : eu₁ (zeroSumGame u) σStar lam' ≤
        finMax (fun a : A => (infraMix Θ lam' hlam'.1).eval (U a)) := by
      rw [← infraMix_eval_mixedPayoff_eq_eu₁ Θ U hσ hlam'.1,
        aMeasure_eval_mixedPayoff (infraMix Θ lam' hlam'.1) U hσ]
      calc ∑ a : A, σStar a * (infraMix Θ lam' hlam'.1).eval (U a)
          ≤ ∑ a : A, σStar a * finMax (fun a' : A => (infraMix Θ lam' hlam'.1).eval (U a')) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (le_finMax (fun a' : A => (infraMix Θ lam' hlam'.1).eval (U a')) a) (hσ.1 a)
        _ = (∑ a : A, σStar a) * finMax (fun a' : A => (infraMix Θ lam' hlam'.1).eval (U a')) :=
            (Finset.sum_mul _ _ _).symm
        _ = finMax (fun a' : A => (infraMix Θ lam' hlam'.1).eval (U a')) := by rw [hσ.2, one_mul]
    have hg := hgap (pureMixed aMax) lam' (pureMixed_isMixed aMax) hlam'
    linarith

/-- **Randomized Chu-Dual Strong Minimax Theorem (`chu_strong_minimax_rat`)**:
Direct upgrade of `InfraBayesian.infra_le_dual_minimax` on any finite `CartesianFrame W`:
under full Knightian ignorance, randomizing actions `σ ∈ Δ_{C.Agent}` and environments
`τ ∈ Δ_{C.Env}` closes the Chu-dual minimax gap to `≤ ε` for every rational `ε > 0`! -/
theorem chu_strong_minimax_rat {W : Type} (C : CartesianFrame W)
    [Fintype C.Agent] [Nonempty C.Agent] [Fintype C.Env] [Nonempty C.Env]
    (U : W → ℚ) {ε : ℚ} (hε : 0 < ε) :
    ∃ (σStar : C.Agent → ℚ) (τStar : C.Env → ℚ),
      IsMixed σStar ∧ IsMixed τStar ∧
      finMax (fun a : C.Agent => ∑ e : C.Env, τStar e * U (C.dual.eval e a)) -
        finMin (fun e : C.Env => ∑ a : C.Agent, σStar a * U (C.eval a e)) ≤ ε := by
  classical
  obtain ⟨σStar, τStar, hσ, hτ, hgap, _, _⟩ :=
    infra_strong_minimax_rat (InfraDist.fullIgnorance (E := C.Env))
      (fun a e => U (C.eval a e)) hε
  refine ⟨σStar, τStar, hσ, hτ, ?_⟩
  have hL : (fun a : C.Agent => (infraMix (InfraDist.fullIgnorance (E := C.Env)) τStar hτ.1).eval
      (fun e => U (C.eval a e))) =
      (fun a : C.Agent => ∑ e : C.Env, τStar e * U (C.dual.eval e a)) := by
    funext a
    rw [infraMix_eval]
    refine Finset.sum_congr rfl fun e _ => ?_
    change τStar e * (AMeasure.dirac e).eval (fun e' => U (C.eval a e')) = _
    unfold AMeasure.eval AMeasure.dirac
    simp [CartesianFrame.dual]
  have hR : (InfraDist.fullIgnorance (E := C.Env)).eval
      (mixedPayoff (fun a e => U (C.eval a e)) σStar) =
      finMin (fun e : C.Env => ∑ a : C.Agent, σStar a * U (C.eval a e)) := by
    rw [InfraDist.eval_fullIgnorance]
    rfl
  rw [hL, hR] at hgap
  exact hgap

/-! ### Constructive `ℝ`-Free Infra-Bayesian / Ambiguity-Averse 2-Player Nash Equilibrium -/

/-- A 2-player game with Knightian / Infra-Bayesian payoff uncertainty: Player 1 holds an
`InfraDist E₁` and state-dependent payoff `U₁ : A → B → E₁ → ℚ`; Player 2 holds `Θ₂ : InfraDist E₂`
and `U₂ : A → B → E₂ → ℚ`. -/
structure InfraBimatrixGame (A B E₁ E₂ : Type) where
  Θ₁ : InfraDist E₁
  Θ₂ : InfraDist E₂
  U₁ : A → B → E₁ → ℚ
  U₂ : A → B → E₂ → ℚ

/-- Player 1's Knightian / Infra-Bayesian expected utility under mixed profile `(σ₁, σ₂)`. -/
def infraEU₁ {A B E₁ E₂ : Type} [Fintype A] [Fintype B] [Fintype E₁]
    (G : InfraBimatrixGame A B E₁ E₂) (σ₁ : A → ℚ) (σ₂ : B → ℚ) : ℚ :=
  G.Θ₁.eval (fun e => ∑ a : A, ∑ b : B, σ₁ a * σ₂ b * G.U₁ a b e)

/-- Player 2's Knightian / Infra-Bayesian expected utility under mixed profile `(σ₁, σ₂)`. -/
def infraEU₂ {A B E₁ E₂ : Type} [Fintype A] [Fintype B] [Fintype E₂]
    (G : InfraBimatrixGame A B E₁ E₂) (σ₁ : A → ℚ) (σ₂ : B → ℚ) : ℚ :=
  G.Θ₂.eval (fun e => ∑ a : A, ∑ b : B, σ₁ a * σ₂ b * G.U₂ a b e)

/-- Rational **`ε`-Infra-Bayesian (Ambiguity-Averse) Nash Equilibrium**: neither player can
improve their worst-case `InfraDist` expected payoff by more than `ε` via unilateral deviation! -/
def IsEpsInfraNash {A B E₁ E₂ : Type} [Fintype A] [Fintype B] [Fintype E₁] [Fintype E₂]
    (G : InfraBimatrixGame A B E₁ E₂) (ε : ℚ) (σ₁ : A → ℚ) (σ₂ : B → ℚ) : Prop :=
  IsMixed σ₁ ∧ IsMixed σ₂ ∧
  (∀ σ₁' : A → ℚ, IsMixed σ₁' → infraEU₁ G σ₁' σ₂ ≤ infraEU₁ G σ₁ σ₂ + ε) ∧
  (∀ σ₂' : B → ℚ, IsMixed σ₂' → infraEU₂ G σ₁ σ₂' ≤ infraEU₂ G σ₁ σ₂ + ε)

/-- Action family for the 4-player Murphy reduction (`0 = Agent 1, 1 = Agent 2, 2 = Murphy 1,
3 = Murphy 2`). -/
private abbrev InfraAct (A B I₁ I₂ : Type) : Fin 4 → Type
  | 0 => A
  | 1 => B
  | 2 => I₁
  | 3 => I₂

private instance {A B I₁ I₂ : Type} [Fintype A] [Fintype B] [Fintype I₁] [Fintype I₂]
    (i : Fin 4) : Fintype (InfraAct A B I₁ I₂ i) :=
  match i with
  | 0 => ‹Fintype A›
  | 1 => ‹Fintype B›
  | 2 => ‹Fintype I₁›
  | 3 => ‹Fintype I₂›

private instance {A B I₁ I₂ : Type} [Nonempty A] [Nonempty B] [Nonempty I₁] [Nonempty I₂]
    (i : Fin 4) : Nonempty (InfraAct A B I₁ I₂ i) :=
  match i with
  | 0 => ‹Nonempty A›
  | 1 => ‹Nonempty B›
  | 2 => ‹Nonempty I₁›
  | 3 => ‹Nonempty I₂›

private instance {A B I₁ I₂ : Type} [DecidableEq A] [DecidableEq B] [DecidableEq I₁]
    [DecidableEq I₂] (i : Fin 4) : DecidableEq (InfraAct A B I₁ I₂ i) :=
  match i with
  | 0 => ‹DecidableEq A›
  | 1 => ‹DecidableEq B›
  | 2 => ‹DecidableEq I₁›
  | 3 => ‹DecidableEq I₂›

/-- Explicit equivalence between `A × B × I₁ × I₂` and dependent 4-player pure profiles
`(j : Fin 4) → InfraAct A B I₁ I₂ j`. -/
private def infraTupleEquiv (A B I₁ I₂ : Type) :
    (A × B × I₁ × I₂) ≃ ((j : Fin 4) → InfraAct A B I₁ I₂ j) where
  toFun t j := match j with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2.1
    | 3 => t.2.2.2
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv t := by rcases t with ⟨a, b, i₁, i₂⟩; rfl
  right_inv f := by funext j; fin_cases j <;> rfl

/-- Exact linearity of `AMeasure.eval` on a 2-player product distribution `(σ₁, σ₂)`. -/
theorem aMeasure_eval_prodPayoff {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (μ : AMeasure E) (U : A → B → E → ℚ)
    {σ₁ : A → ℚ} {σ₂ : B → ℚ} (hσ₁ : IsMixed σ₁) (hσ₂ : IsMixed σ₂) :
    μ.eval (fun e => ∑ a : A, ∑ b : B, σ₁ a * σ₂ b * U a b e) =
      ∑ a : A, ∑ b : B, σ₁ a * σ₂ b * μ.eval (U a b) := by
  unfold AMeasure.eval
  have hsum1 : ∑ a : A, ∑ b : B, σ₁ a * σ₂ b = 1 := by
    simp_rw [← Finset.mul_sum, hσ₂.2, mul_one]
    exact hσ₁.2
  simp only [mul_add, Finset.sum_add_distrib]
  have hb : (∑ a : A, ∑ b : B, σ₁ a * σ₂ b * μ.b) = μ.b := by
    simp_rw [← Finset.sum_mul]
    rw [hsum1, one_mul]
  rw [hb]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring

/-- `euNDev` equals `euN` at the updated mixed strategy profile `Function.update σ i τ`. -/
private theorem euNDev_eq_euN_update {ι : Type*} {Act : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
    (G : NPlayerGame ι Act) (i : ι) (τ : Act i → ℚ) (σ : (j : ι) → Act j → ℚ) :
    euNDev G i τ σ = euN G i (Function.update σ i τ) := by
  rw [euN_eq_sum_pure]
  unfold euNDev euNPure
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  simp only [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hne]
  · rfl

/-- **CONSTRUCTIVE `ℝ`-FREE EXISTENCE OF INFRA-BAYESIAN / AMBIGUITY-AVERSE NASH EQUILIBRIA OVER
`ℚ` (`approx_infra_nash_rat`)**:
Every finite 2-player game with Knightian `InfraDist` uncertainty admits a rational `ε`-Infra-Nash
equilibrium `(σ₁*, σ₂*) ∈ Δ_A × Δ_B` for every `ε > 0`, proved via a 4-player Murphy reduction
directly from `approx_nash_nplayer_rat`! -/
theorem approx_infra_nash_rat {A B E₁ E₂ : Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype E₁] [Fintype E₂]
    (G : InfraBimatrixGame A B E₁ E₂) {ε : ℚ} (hε : 0 < ε) :
    ∃ (σ₁ : A → ℚ) (σ₂ : B → ℚ), IsEpsInfraNash G ε σ₁ σ₂ := by
  have _ : DecidableEq A := Classical.decEq A
  have _ : DecidableEq B := Classical.decEq B
  have _ : DecidableEq G.Θ₁.Idx := Classical.decEq G.Θ₁.Idx
  have _ : DecidableEq G.Θ₂.Idx := Classical.decEq G.Θ₂.Idx
  let G4 : NPlayerGame (Fin 4) (InfraAct A B G.Θ₁.Idx G.Θ₂.Idx) :=
    { u := fun p a => match p with
        | 0 => (G.Θ₁.val (a 2)).eval (G.U₁ (a 0) (a 1))
        | 1 => (G.Θ₂.val (a 3)).eval (G.U₂ (a 0) (a 1))
        | 2 => -(G.Θ₁.val (a 2)).eval (G.U₁ (a 0) (a 1))
        | 3 => -(G.Θ₂.val (a 3)).eval (G.U₂ (a 0) (a 1)) }
  obtain ⟨σ, hσ_mix, hσ_nash⟩ := approx_nash_nplayer_rat G4 (by linarith : 0 < ε / 2)
  let σ₁ : A → ℚ := σ 0
  let σ₂ : B → ℚ := σ 1
  let lam₁ : G.Θ₁.Idx → ℚ := σ 2
  let lam₂ : G.Θ₂.Idx → ℚ := σ 3
  have hσ₁ : IsMixed σ₁ := hσ_mix 0
  have hσ₂ : IsMixed σ₂ := hσ_mix 1
  have hlam₁ : IsMixed lam₁ := hσ_mix 2
  have hlam₂ : IsMixed lam₂ := hσ_mix 3
  have hprod4 : ∀ (τ : (j : Fin 4) → InfraAct A B G.Θ₁.Idx G.Θ₂.Idx j → ℚ)
      (a : A) (b : B) (i₁ : G.Θ₁.Idx) (i₂ : G.Θ₂.Idx),
      (∏ j : Fin 4, τ j (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx (a, b, i₁, i₂) j)) =
        τ 0 a * τ 1 b * τ 2 i₁ * τ 3 i₂ := fun τ a b i₁ i₂ => by
    rw [Fin.prod_univ_four]
    dsimp [infraTupleEquiv]
  -- Helper evaluating the bilinear sum for Player 1 / Murphy 1 under arbitrary `(τ₀, τ₁, μ₁, μ₂)`:
  have hsum1_eval : ∀ (τ₀ : A → ℚ) (τ₁ : B → ℚ) (μ₁ : G.Θ₁.Idx → ℚ) (μ₂ : G.Θ₂.Idx → ℚ)
      (hτ₀ : IsMixed τ₀) (hτ₁ : IsMixed τ₁) (hμ₁ : IsMixed μ₁) (hμ₂ : IsMixed μ₂),
      (∑ a : A, ∑ b : B, ∑ i₁ : G.Θ₁.Idx, ∑ i₂ : G.Θ₂.Idx,
        τ₀ a * τ₁ b * μ₁ i₁ * μ₂ i₂ * (G.Θ₁.val i₁).eval (G.U₁ a b)) =
        (infraMix G.Θ₁ μ₁ hμ₁.1).eval (fun e => ∑ a, ∑ b, τ₀ a * τ₁ b * G.U₁ a b e) := by
    intro τ₀ τ₁ μ₁ μ₂ hτ₀ hτ₁ hμ₁ hμ₂
    have hdrop : ∀ a b i₁,
        (∑ i₂ : G.Θ₂.Idx, τ₀ a * τ₁ b * μ₁ i₁ * μ₂ i₂ * (G.Θ₁.val i₁).eval (G.U₁ a b)) =
        τ₀ a * τ₁ b * μ₁ i₁ * (G.Θ₁.val i₁).eval (G.U₁ a b) := fun a b i₁ => by
      have hrew : (∑ i₂ : G.Θ₂.Idx,
            τ₀ a * τ₁ b * μ₁ i₁ * μ₂ i₂ * (G.Θ₁.val i₁).eval (G.U₁ a b)) =
          (∑ i₂ : G.Θ₂.Idx, μ₂ i₂) *
            (τ₀ a * τ₁ b * μ₁ i₁ * (G.Θ₁.val i₁).eval (G.U₁ a b)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₂ _ => by ring
      rw [hrew, hμ₂.2, one_mul]
    simp only [hdrop]
    rw [infraMix_eval]
    simp_rw [aMeasure_eval_prodPayoff _ G.U₁ hτ₀ hτ₁, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i₁ _ => by ring
  -- Helper evaluating the bilinear sum for Player 2 / Murphy 2:
  have hsum2_eval : ∀ (τ₀ : A → ℚ) (τ₁ : B → ℚ) (μ₁ : G.Θ₁.Idx → ℚ) (μ₂ : G.Θ₂.Idx → ℚ)
      (hτ₀ : IsMixed τ₀) (hτ₁ : IsMixed τ₁) (hμ₁ : IsMixed μ₁) (hμ₂ : IsMixed μ₂),
      (∑ a : A, ∑ b : B, ∑ i₁ : G.Θ₁.Idx, ∑ i₂ : G.Θ₂.Idx,
        τ₀ a * τ₁ b * μ₁ i₁ * μ₂ i₂ * (G.Θ₂.val i₂).eval (G.U₂ a b)) =
        (infraMix G.Θ₂ μ₂ hμ₂.1).eval (fun e => ∑ a, ∑ b, τ₀ a * τ₁ b * G.U₂ a b e) := by
    intro τ₀ τ₁ μ₁ μ₂ hτ₀ hτ₁ hμ₁ hμ₂
    have hdrop : ∀ a b,
        (∑ i₁ : G.Θ₁.Idx, ∑ i₂ : G.Θ₂.Idx,
          τ₀ a * τ₁ b * μ₁ i₁ * μ₂ i₂ * (G.Θ₂.val i₂).eval (G.U₂ a b)) =
        ∑ i₂ : G.Θ₂.Idx, τ₀ a * τ₁ b * μ₂ i₂ * (G.Θ₂.val i₂).eval (G.U₂ a b) := fun a b => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      have hrew : (∑ i₁ : G.Θ₁.Idx,
            τ₀ a * τ₁ b * μ₁ i₁ * μ₂ i₂ * (G.Θ₂.val i₂).eval (G.U₂ a b)) =
          (∑ i₁ : G.Θ₁.Idx, μ₁ i₁) *
            (τ₀ a * τ₁ b * μ₂ i₂ * (G.Θ₂.val i₂).eval (G.U₂ a b)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ => by ring
      rw [hrew, hμ₁.2, one_mul]
    simp only [hdrop]
    rw [infraMix_eval]
    simp_rw [aMeasure_eval_prodPayoff _ G.U₂ hτ₀ hτ₁, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i₂ _ => by ring
  -- Evaluate `euN G4` at `σ` for all 4 players:
  have heuN0 : euN G4 0 σ =
      (infraMix G.Θ₁ lam₁ hlam₁.1).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₁ a b e) := by
    unfold euN
    rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
    simp only [hprod4, Fintype.sum_prod_type]
    exact hsum1_eval σ₁ σ₂ lam₁ lam₂ hσ₁ hσ₂ hlam₁ hlam₂
  have heuN1 : euN G4 1 σ =
      (infraMix G.Θ₂ lam₂ hlam₂.1).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₂ a b e) := by
    unfold euN
    rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
    simp only [hprod4, Fintype.sum_prod_type]
    exact hsum2_eval σ₁ σ₂ lam₁ lam₂ hσ₁ hσ₂ hlam₁ hlam₂
  have heuN2 : euN G4 2 σ =
      -(infraMix G.Θ₁ lam₁ hlam₁.1).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₁ a b e) := by
    unfold euN
    rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
    simp only [hprod4, Fintype.sum_prod_type, G4, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (hsum1_eval σ₁ σ₂ lam₁ lam₂ hσ₁ hσ₂ hlam₁ hlam₂)
  have heuN3 : euN G4 3 σ =
      -(infraMix G.Θ₂ lam₂ hlam₂.1).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₂ a b e) := by
    unfold euN
    rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
    simp only [hprod4, Fintype.sum_prod_type, G4, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (hsum2_eval σ₁ σ₂ lam₁ lam₂ hσ₁ hσ₂ hlam₁ hlam₂)
  refine ⟨σ₁, σ₂, hσ₁, hσ₂, ?_, ?_⟩
  · -- Player 1 `ε`-best response under `G.Θ₁`:
    intro σ₁' hσ₁'
    have hdev0 : euNDev G4 0 σ₁' σ =
        (infraMix G.Θ₁ lam₁ hlam₁.1).eval (fun e => ∑ a, ∑ b, σ₁' a * σ₂ b * G.U₁ a b e) := by
      rw [euNDev_eq_euN_update]
      unfold euN
      rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
      simp only [hprod4, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), Fintype.sum_prod_type]
      dsimp only [G4, infraTupleEquiv]
      exact hsum1_eval σ₁' σ₂ lam₁ lam₂ hσ₁' hσ₂ hlam₁ hlam₂
    obtain ⟨iMin, hiMin⟩ := finMin_exists
      (fun i : G.Θ₁.Idx => (G.Θ₁.val i).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₁ a b e))
    have hdev2 : euNDev G4 2 (pureMixed iMin) σ = -infraEU₁ G σ₁ σ₂ := by
      rw [euNDev_eq_euN_update]
      unfold euN
      rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
      simp only [hprod4, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2), Fintype.sum_prod_type, G4,
        mul_neg, Finset.sum_neg_distrib]
      dsimp only [infraTupleEquiv]
      have h1 := hsum1_eval σ₁ σ₂ (pureMixed iMin) lam₂ hσ₁ hσ₂ (pureMixed_isMixed iMin) hlam₂
      have h2 : (infraMix G.Θ₁ (pureMixed iMin) (pureMixed_isMixed iMin).1).eval
          (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₁ a b e) = infraEU₁ G σ₁ σ₂ := by
        rw [infraMix_eval]
        unfold pureMixed infraEU₁ InfraDist.eval
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hiMin.symm
      exact congrArg Neg.neg (h1.trans h2)
    have hbr0 := hσ_nash 0 σ₁' hσ₁'
    have hbr2 := hσ_nash 2 (pureMixed iMin) (pureMixed_isMixed iMin)
    rw [hdev0, heuN0] at hbr0
    rw [hdev2, heuN2] at hbr2
    have hlo : infraEU₁ G σ₁' σ₂ ≤
        (infraMix G.Θ₁ lam₁ hlam₁.1).eval (fun e => ∑ a, ∑ b, σ₁' a * σ₂ b * G.U₁ a b e) :=
      infraEval_le_infraMix G.Θ₁ hlam₁ _
    linarith
  · -- Player 2 `ε`-best response under `G.Θ₂`:
    intro σ₂' hσ₂'
    have hdev1 : euNDev G4 1 σ₂' σ =
        (infraMix G.Θ₂ lam₂ hlam₂.1).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂' b * G.U₂ a b e) := by
      rw [euNDev_eq_euN_update]
      unfold euN
      rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
      simp only [hprod4, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1), Fintype.sum_prod_type]
      dsimp only [G4, infraTupleEquiv]
      exact hsum2_eval σ₁ σ₂' lam₁ lam₂ hσ₁ hσ₂' hlam₁ hlam₂
    obtain ⟨iMin, hiMin⟩ := finMin_exists
      (fun i : G.Θ₂.Idx => (G.Θ₂.val i).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₂ a b e))
    have hdev3 : euNDev G4 3 (pureMixed iMin) σ = -infraEU₂ G σ₁ σ₂ := by
      rw [euNDev_eq_euN_update]
      unfold euN
      rw [← Equiv.sum_comp (infraTupleEquiv A B G.Θ₁.Idx G.Θ₂.Idx)]
      simp only [hprod4, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), Fintype.sum_prod_type, G4,
        mul_neg, Finset.sum_neg_distrib]
      dsimp only [infraTupleEquiv]
      have h1 := hsum2_eval σ₁ σ₂ lam₁ (pureMixed iMin) hσ₁ hσ₂ hlam₁ (pureMixed_isMixed iMin)
      have h2 : (infraMix G.Θ₂ (pureMixed iMin) (pureMixed_isMixed iMin).1).eval
          (fun e => ∑ a, ∑ b, σ₁ a * σ₂ b * G.U₂ a b e) = infraEU₂ G σ₁ σ₂ := by
        rw [infraMix_eval]
        unfold pureMixed infraEU₂ InfraDist.eval
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hiMin.symm
      exact congrArg Neg.neg (h1.trans h2)
    have hbr1 := hσ_nash 1 σ₂' hσ₂'
    have hbr3 := hσ_nash 3 (pureMixed iMin) (pureMixed_isMixed iMin)
    rw [hdev1, heuN1] at hbr1
    rw [hdev3, heuN3] at hbr3
    have hlo : infraEU₂ G σ₁ σ₂' ≤
        (infraMix G.Θ₂ lam₂ hlam₂.1).eval (fun e => ∑ a, ∑ b, σ₁ a * σ₂' b * G.U₂ a b e) :=
      infraEval_le_infraMix G.Θ₂ hlam₂ _
    linarith

end InfraMinimaxAndNash

/-! ## §2 Executable `ℚ`-Exact MWU Minimax Solver (`Online.lean` → Zero-Sum Nash) -/

section ComputableMinimax

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Player 1 marginal `marg₁ ν a = ∑ b, ν (a, b)` of a joint distribution `ν : A × B → ℚ`. -/
def marg₁ (ν : A × B → ℚ) (a : A) : ℚ :=
  ∑ b : B, ν (a, b)

/-- Player 2 marginal `marg₂ ν b = ∑ a, ν (a, b)` of a joint distribution `ν : A × B → ℚ`. -/
def marg₂ (ν : A × B → ℚ) (b : B) : ℚ :=
  ∑ a : A, ν (a, b)

theorem marg₁_isMixed {ν : A × B → ℚ} (hν : IsMixed ν) : IsMixed (marg₁ ν) := by
  refine ⟨fun a => Finset.sum_nonneg fun b _ => hν.1 (a, b), ?_⟩
  unfold marg₁
  rw [← Fintype.sum_prod_type]
  exact hν.2

theorem marg₂_isMixed {ν : A × B → ℚ} (hν : IsMixed ν) : IsMixed (marg₂ ν) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => hν.1 (a, b), ?_⟩
  unfold marg₂
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hν.2

/-- **Zero-Sum CCE Marginals Are Nash / Minimax Saddle Points (`zeroSum_cce_marginals_are_nash`)**:
In ANY 2-player zero-sum game `zeroSumGame u`, the marginals `(marg₁ ν, marg₂ ν)` of ANY `ε`-CCE
`ν` automatically form a **`(2 * ε)`-Nash Equilibrium** AND a **`(2 * ε)`-Minimax Saddle Point**! -/
theorem zeroSum_cce_marginals_are_nash (u : A → B → ℚ) {ν : A × B → ℚ} {ε : ℚ}
    (hcce : IsEpsCCE (zeroSumGame u) ν ε) :
    IsEpsNash (zeroSumGame u) (2 * ε) (marg₁ ν) (marg₂ ν) ∧
    (∀ (σ₁' : A → ℚ) (σ₂' : B → ℚ), IsMixed σ₁' → IsMixed σ₂' →
      eu₁ (zeroSumGame u) σ₁' (marg₂ ν) - eu₁ (zeroSumGame u) (marg₁ ν) σ₂' ≤ 2 * ε) := by
  rcases hcce with ⟨hν, hdev₁, hdev₂⟩
  have hm₁ : IsMixed (marg₁ ν) := marg₁_isMixed hν
  have hm₂ : IsMixed (marg₂ ν) := marg₂_isMixed hν
  set V : ℚ := ∑ p : A × B, ν p * u p.1 p.2
  -- Player 1 upper bound against `marg₂ ν`:
  have h1_pure : ∀ a' : A, eu₁Pure (zeroSumGame u) a' (marg₂ ν) ≤ V + ε := by
    intro a'
    have h := hdev₁ a'
    have hrew : eu₁Pure (zeroSumGame u) a' (marg₂ ν) =
        ∑ p : A × B, ν p * (zeroSumGame u).u₁ a' p.2 := by
      unfold eu₁Pure marg₂ zeroSumGame
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
    rw [hrew]; exact h
  have h1_mix : ∀ σ₁' : A → ℚ, IsMixed σ₁' → eu₁ (zeroSumGame u) σ₁' (marg₂ ν) ≤ V + ε := by
    intro σ₁' hσ₁'
    unfold eu₁
    calc ∑ a : A, σ₁' a * eu₁Pure (zeroSumGame u) a (marg₂ ν)
        ≤ ∑ a : A, σ₁' a * (V + ε) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1_pure a) (hσ₁'.1 a)
      _ = (∑ a : A, σ₁' a) * (V + ε) := (Finset.sum_mul _ _ _).symm
      _ = V + ε := by rw [hσ₁'.2, one_mul]
  -- Player 2 lower bound for Player 1 against `marg₁ ν`:
  have h2_pure : ∀ b' : B, V - ε ≤ ∑ a : A, marg₁ ν a * u a b' := by
    intro b'
    have h := hdev₂ b'
    have hL : ∑ p : A × B, ν p * (zeroSumGame u).u₂ p.1 b' =
        -(∑ a : A, marg₁ ν a * u a b') := by
      unfold marg₁ zeroSumGame
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hR : ∑ p : A × B, ν p * (zeroSumGame u).u₂ p.1 p.2 = -V := by
      unfold zeroSumGame
      dsimp [V]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hL, hR] at h
    linarith
  have h2_mix : ∀ σ₂' : B → ℚ, IsMixed σ₂' → V - ε ≤ eu₁ (zeroSumGame u) (marg₁ ν) σ₂' := by
    intro σ₂' hσ₂'
    have hrew : eu₁ (zeroSumGame u) (marg₁ ν) σ₂' =
        ∑ b : B, σ₂' b * (∑ a : A, marg₁ ν a * u a b) := by
      unfold eu₁ eu₁Pure zeroSumGame
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hrew]
    calc V - ε = (∑ b : B, σ₂' b) * (V - ε) := by rw [hσ₂'.2, one_mul]
      _ = ∑ b : B, σ₂' b * (V - ε) := Finset.sum_mul _ _ _
      _ ≤ ∑ b : B, σ₂' b * (∑ a : A, marg₁ ν a * u a b) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h2_pure b) (hσ₂'.1 b)
  have hval_hi : eu₁ (zeroSumGame u) (marg₁ ν) (marg₂ ν) ≤ V + ε := h1_mix (marg₁ ν) hm₁
  have hval_lo : V - ε ≤ eu₁ (zeroSumGame u) (marg₁ ν) (marg₂ ν) := h2_mix (marg₂ ν) hm₂
  refine ⟨⟨⟨hm₁, fun σ₁' hσ₁' => by linarith [h1_mix σ₁' hσ₁']⟩,
    ⟨hm₂, fun σ₂' hσ₂' => ?_⟩⟩, fun σ₁' σ₂' hσ₁' hσ₂' => by
      linarith [h1_mix σ₁' hσ₁', h2_mix σ₂' hσ₂']⟩
  rw [eu₂_zeroSumGame, eu₂_zeroSumGame]
  linarith [h2_mix σ₂' hσ₂']

/-- Computable time-averaged MWU strategy for Player 1 over `T` rounds. -/
def mwuAvg₁ (G : BimatrixGame A B) (η : ℚ) (T : ℕ) (a : A) : ℚ :=
  (∑ t ∈ Finset.range T, mwuPlay₁ G η t a) / (T : ℚ)

/-- Computable time-averaged MWU strategy for Player 2 over `T` rounds. -/
def mwuAvg₂ (G : BimatrixGame A B) (η : ℚ) (T : ℕ) (b : B) : ℚ :=
  (∑ t ∈ Finset.range T, mwuPlay₂ G η t b) / (T : ℚ)

theorem marg₁_empJoint_eq_mwuAvg₁ [Nonempty A] [Nonempty B] (G : BimatrixGame A B)
    {η : ℚ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) (T : ℕ) :
    marg₁ (empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T) = mwuAvg₁ G η T := by
  have hall := mwuSelfPlay_eq_mwuWeights G hη0 hη2
  funext a
  unfold marg₁ empJoint mwuAvg₁
  simp only
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, (hall t).2.2.2.2.2.2, mul_one]

theorem marg₂_empJoint_eq_mwuAvg₂ [Nonempty A] [Nonempty B] (G : BimatrixGame A B)
    {η : ℚ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) (T : ℕ) :
    marg₂ (empJoint (mwuPlay₁ G η) (mwuPlay₂ G η) T) = mwuAvg₂ G η T := by
  have hall := mwuSelfPlay_eq_mwuWeights G hη0 hη2
  funext b
  unfold marg₂ empJoint mwuAvg₂
  simp only
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_mul, (hall t).2.2.2.2.1.2, one_mul]

/-- **Executable `ℚ`-Exact MWU Minimax & Zero-Sum Nash Solver (`mwu_computable_minimax_solver`)**:
Computes a rational `ε`-Nash equilibrium and `ε`-Minimax saddle point `(mwuAvg₁, mwuAvg₂)` for ANY
finite zero-sum game `u : A → B → ℚ` in `O(log(|A| + |B|) / ε²)` executable rational steps —
ZERO Sperner grids, ZERO `ℝ`, 100% kernel-computable! -/
theorem mwu_computable_minimax_solver [Nonempty A] [Nonempty B]
    (u : A → B → ℚ) {ε : ℚ} (hε : 0 < ε)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂) :
    let G := zeroSumGame u
    let η : ℚ := min (1 / 4) ((ε / 2) / (24 * payoffBound G))
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      IsEpsNash G ε (mwuAvg₁ G η T) (mwuAvg₂ G η T) ∧
      (∀ (σ₁' : A → ℚ) (σ₂' : B → ℚ), IsMixed σ₁' → IsMixed σ₂' →
        eu₁ G σ₁' (mwuAvg₂ G η T) - eu₁ G (mwuAvg₁ G η T) σ₂' ≤ ε) := by
  intro G η
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη2 : η ≤ 1 / 2 := le_trans (min_le_left _ _) (by norm_num)
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := mwu_converges_to_eps_cce G (by linarith : 0 < ε / 2) hK₁ hK₂
  refine ⟨T₀, hT₀_pos, fun T hT => ?_⟩
  have hres := zeroSum_cce_marginals_are_nash u (hT₀ T hT)
  rw [marg₁_empJoint_eq_mwuAvg₁ G hη0 hη2 T, marg₂_empJoint_eq_mwuAvg₂ G hη0 hη2 T] at hres
  have h2 : 2 * (ε / 2) = ε := by ring
  rw [h2] at hres
  exact hres

/-- Concrete **Rock–Paper–Scissors** payoff matrix (`0 = Rock, 1 = Paper, 2 = Scissors`). -/
def rpsPayoff : Fin 3 → Fin 3 → ℚ
  | 0, 0 => 0 | 0, 1 => -1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 0  | 1, 2 => -1
  | 2, 0 => -1 | 2, 1 => 1 | 2, 2 => 0

/-- Rock–Paper–Scissors zero-sum bimatrix game. -/
def rpsGame : BimatrixGame (Fin 3) (Fin 3) := zeroSumGame rpsPayoff

/-- Uniform `(1/3, 1/3, 1/3)` strategy on `Fin 3`. -/
def uniformFin3 : Fin 3 → ℚ := fun _ => 1 / 3

theorem rps_uniform_exact_minimax :
    IsEpsNash rpsGame 0 uniformFin3 uniformFin3 ∧
    eu₁ rpsGame uniformFin3 uniformFin3 = 0 := by
  have hmix : IsMixed uniformFin3 := by
    refine ⟨fun _ => by unfold uniformFin3; norm_num, ?_⟩
    simp [uniformFin3]
  refine ⟨⟨isEpsBestResponse₁_of_pure hmix fun a => ?_,
    isEpsBestResponse₂_of_pure hmix fun b => ?_⟩, ?_⟩
  · fin_cases a <;> simp [eu₁, eu₁Pure, rpsGame, zeroSumGame, rpsPayoff, uniformFin3,
      Fin.sum_univ_three]
  · fin_cases b <;> simp [eu₂, eu₂Pure, rpsGame, zeroSumGame, rpsPayoff, uniformFin3,
      Fin.sum_univ_three]
  · simp [eu₁, eu₁Pure, rpsGame, zeroSumGame, rpsPayoff, uniformFin3, Fin.sum_univ_three]

/-- **Kernel-Verified Executable `ℚ` Benchmark**: `mwuAvg₁` on Rock–Paper–Scissors preserves the
exact uniform `(1/3, 1/3, 1/3)` saddle point! -/
theorem mwuAvg₁_rps_bench :
    mwuAvg₁ rpsGame (1 / 4) 2 0 = 1 / 3 ∧
    mwuAvg₁ rpsGame (1 / 4) 2 1 = 1 / 3 ∧
    mwuAvg₁ rpsGame (1 / 4) 2 2 = 1 / 3 := by
  simp [mwuAvg₁, mwuPlay₁, mwuSelfPlayWeights, rpsGame, zeroSumGame, rpsPayoff, eu₁Pure, eu₂Pure,
    payoffBound, Finset.sum_range_succ, Fin.sum_univ_three]
  norm_num

end ComputableMinimax

/-! ## §3 Computable `ℚ`-Native Blum–Mansour Swap-Regret → Full Aumann Correlated Equilibrium -/

section BlumMansourAumannCE

/-- A matrix `Q : A → A → ℚ` is **row-stochastic** if every row `Q a` is a mixed strategy. -/
def IsRowStochastic {A : Type*} [Fintype A] (Q : A → A → ℚ) : Prop :=
  ∀ a : A, IsMixed (Q a)

/-- `σ ∈ Δ_A` is an **`α`-approximate stationary distribution** of row-stochastic matrix `Q` if
`∀ a', |∑ a, σ a * Q a a' - σ a'| ≤ α`. -/
def IsEpsStationary {A : Type*} [Fintype A] (Q : A → A → ℚ) (α : ℚ) (σ : A → ℚ) : Prop :=
  IsMixed σ ∧ ∀ a' : A, |∑ a : A, σ a * Q a a' - σ a'| ≤ α

/-- **Constructive `ℝ`-Free Approximate Stationary Distribution over `ℚ`
(`approx_stationary_dist_rat`)**:
Every finite rational row-stochastic matrix `Q : A → A → ℚ` admits a rational `α`-stationary
distribution `σ ∈ Δ_A` for every `α > 0`, via `Sperner.approx_brouwer_simplex_rat`! -/
theorem approx_stationary_dist_rat {A : Type*} [Fintype A] [Nonempty A]
    (Q : A → A → ℚ) (hQ : IsRowStochastic Q) {α : ℚ} (hα : 0 < α) :
    ∃ σ : A → ℚ, IsEpsStationary Q α σ := by
  classical
  have hcard_pos : 0 < Fintype.card A := Fintype.card_pos
  let d : ℕ := Fintype.card A - 1
  have hd : d + 1 = Fintype.card A := Nat.sub_add_cancel hcard_pos
  let e : A ≃ Fin (d + 1) := (Fintype.equivFin A).trans (finCongr hd.symm)
  let G : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ) := fun y j =>
    ∑ i : Fin (d + 1), y i * Q (e.symm i) (e.symm j)
  have hG_map : ∀ y, InSimplex y → InSimplex (G y) := by
    intro y hy
    refine ⟨fun j => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hy.1 i) ((hQ (e.symm i)).1 (e.symm j)), ?_⟩
    unfold G
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin (d + 1), ∑ j : Fin (d + 1), y i * Q (e.symm i) (e.symm j) = y i := by
      intro i
      rw [← Finset.mul_sum]
      have hsum : ∑ j : Fin (d + 1), Q (e.symm i) (e.symm j) = 1 := by
        rw [Equiv.sum_comp e.symm (Q (e.symm i))]
        exact (hQ (e.symm i)).2
      rw [hsum, mul_one]
    simp only [hrow]
    exact hy.2
  have hG_lip : ∀ y₁ y₂, InSimplex y₁ → InSimplex y₂ → ∀ δ : ℚ,
      (∀ i, |y₁ i - y₂ i| ≤ δ) → ∀ j, |G y₁ j - G y₂ j| ≤ ((d + 1 : ℕ) : ℚ) * δ := by
    intro y₁ y₂ _ _ δ hδ j
    unfold G
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin (d + 1), (y₁ i * Q (e.symm i) (e.symm j) - y₂ i * Q (e.symm i) (e.symm j))|
        ≤ ∑ i : Fin (d + 1),
            |y₁ i * Q (e.symm i) (e.symm j) - y₂ i * Q (e.symm i) (e.symm j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (d + 1), |y₁ i - y₂ i| * Q (e.symm i) (e.symm j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg ((hQ (e.symm i)).1 (e.symm j))]
      _ ≤ ∑ _i : Fin (d + 1), δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle1 : Q (e.symm i) (e.symm j) ≤ 1 := (hQ (e.symm i)).le_one (e.symm j)
          have hnn : 0 ≤ Q (e.symm i) (e.symm j) := (hQ (e.symm i)).1 (e.symm j)
          have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ i)
          calc |y₁ i - y₂ i| * Q (e.symm i) (e.symm j) ≤ δ * 1 :=
                mul_le_mul (hδ i) hle1 hnn hδ_nn
            _ = δ := mul_one δ
      _ = ((d + 1 : ℕ) : ℚ) * δ := by simp
  obtain ⟨yStar, hyStar, hfix⟩ :=
    approx_brouwer_simplex_rat d G hG_map ((d + 1 : ℕ) : ℚ) (Nat.cast_nonneg _) hG_lip α hα
  refine ⟨fun a => yStar (e a), ⟨fun a => hyStar.1 (e a), ?_⟩, fun a' => ?_⟩
  · rw [Equiv.sum_comp e yStar]; exact hyStar.2
  · have hq := hfix (e a')
    have hsum : ∑ a : A, yStar (e a) * Q a a' = G yStar (e a') := by
      unfold G
      rw [← Equiv.sum_comp e (fun i => yStar i * Q (e.symm i) (e.symm (e a')))]
      refine Finset.sum_congr rfl fun a _ => by simp
    rw [hsum]
    exact hq

/-- **Closed-Form Exact `0`-Stationary Distribution for Any 2×2 Row-Stochastic Matrix (`Bool`)**:
100% computable over `ℚ` in `O(1)` arithmetic — ZERO Sperner grid! -/
def stationaryBool (Q : Bool → Bool → ℚ) : Bool → ℚ :=
  let p := Q false true
  let r := Q true false
  if p + r = 0 then fun _ => 1 / 2
  else fun b => if b then p / (p + r) else r / (p + r)

/-- `stationaryBool Q` is an **EXACT `0`-stationary distribution** for every 2×2 row-stochastic
matrix `Q : Bool → Bool → ℚ`! -/
theorem stationaryBool_exact {Q : Bool → Bool → ℚ} (hQ : IsRowStochastic Q) :
    IsEpsStationary Q 0 (stationaryBool Q) := by
  have hT_nn : 0 ≤ Q true true ∧ 0 ≤ Q true false := ⟨(hQ true).1 true, (hQ true).1 false⟩
  have hF_nn : 0 ≤ Q false true ∧ 0 ≤ Q false false := ⟨(hQ false).1 true, (hQ false).1 false⟩
  have hT_sum : Q true true + Q true false = 1 := by
    have := (hQ true).2; simp only [Fintype.sum_bool] at this; linarith
  have hF_sum : Q false true + Q false false = 1 := by
    have := (hQ false).2; simp only [Fintype.sum_bool] at this; linarith
  unfold stationaryBool
  by_cases h0 : Q false true + Q true false = 0
  · have hp0 : Q false true = 0 := by linarith
    have hr0 : Q true false = 0 := by linarith
    have hTT : Q true true = 1 := by linarith
    have hFF : Q false false = 1 := by linarith
    simp only [h0, ↓reduceIte]
    refine ⟨⟨fun _ => by norm_num, by simp⟩, fun a' => ?_⟩
    cases a' <;> simp [hp0, hr0, hTT, hFF]
  · have hpos : 0 < Q false true + Q true false := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    refine ⟨⟨fun b => by cases b <;> exact div_nonneg (by linarith) hpos.le, ?_⟩, fun a' => ?_⟩
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← add_div, div_self h0]
    · cases a'
      · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        have hFF : Q false false = 1 - Q false true := by linarith
        rw [hFF]
        have heq : Q false true / (Q false true + Q true false) * Q true false +
            Q true false / (Q false true + Q true false) * (1 - Q false true) -
            Q true false / (Q false true + Q true false) = 0 := by
          field_simp [h0]; ring
        rw [heq, abs_zero]
      · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        have hTT : Q true true = 1 - Q true false := by linarith
        rw [hTT]
        have heq : Q false true / (Q false true + Q true false) * (1 - Q true false) +
            Q true false / (Q false true + Q true false) * Q false true -
            Q false true / (Q false true + Q true false) = 0 := by
          field_simp [h0]; ring
        rw [heq, abs_zero]

/-- Weighted per-learner loss `wLoss a t a' = σ t a * loss t a'` for Blum–Mansour internal learner
`a : A`. -/
def bmWeightedLoss {A : Type*} (σ : ℕ → A → ℚ) (loss : ℕ → A → ℚ) (a : A) (t : ℕ) (a' : A) : ℚ :=
  σ t a * loss t a'

/-- **Blum–Mansour Swap-Regret Bound over `ℚ` (`blum_mansour_swap_regret_bound`)**:
If `|A|` internal MWU learners run on `bmWeightedLoss σ loss a` with step size `0 < η ≤ 1 / 4`,
and each round's action distribution `σ t` is an `α`-approximate stationary distribution of the
learners' matrix `a ↦ mwuDist η (bmWeightedLoss σ loss a) t`, then for EVERY swap map `f : A → A`
and EVERY horizon `T : ℕ`:
`(∑ t < T, ∑ a, σ t a * loss t a) - (∑ t < T, ∑ a, σ t a * loss t (f a)) ≤`
`  |A| * (((K : ℚ) + 1 / 2) / η + 6 * η * T + α * T)`! -/
theorem blum_mansour_swap_regret_bound {A : Type*} [Fintype A] [Nonempty A]
    {η α : ℚ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    {loss : ℕ → A → ℚ} (hloss : ∀ t a, 0 ≤ loss t a ∧ loss t a ≤ 1)
    {σ : ℕ → A → ℚ}
    (hstat : ∀ t, IsEpsStationary (fun a a' => mwuDist η (bmWeightedLoss σ loss a) t a') α (σ t))
    {K : ℕ} (hK : Fintype.card A ≤ 2 ^ K) (T : ℕ) (f : A → A) :
    (∑ t ∈ Finset.range T, ∑ a : A, σ t a * loss t a) -
      (∑ t ∈ Finset.range T, ∑ a : A, σ t a * loss t (f a)) ≤
      (Fintype.card A : ℚ) * (((K : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) := by
  have hwloss : ∀ a t a', 0 ≤ bmWeightedLoss σ loss a t a' ∧ bmWeightedLoss σ loss a t a' ≤ 1 := by
    intro a t a'
    unfold bmWeightedLoss
    have hσ0 := (hstat t).1.1 a
    have hσ1 := (hstat t).1.le_one a
    have hl := hloss t a'
    exact ⟨mul_nonneg hσ0 hl.1, by nlinarith⟩
  -- Step 1: Sum `mwu_additive_regret_bound` across all `a : A` comparing learner `a` against `f a`.
  have hsum_reg :
      (∑ a : A, ∑ t ∈ Finset.range T, mwuExpLoss η (bmWeightedLoss σ loss a) t) -
      (∑ a : A, ∑ t ∈ Finset.range T, bmWeightedLoss σ loss a t (f a)) ≤
      (Fintype.card A : ℚ) * (((K : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ a : A,
          ((∑ t ∈ Finset.range T, mwuExpLoss η (bmWeightedLoss σ loss a) t) -
           (∑ t ∈ Finset.range T, bmWeightedLoss σ loss a t (f a)))
        ≤ ∑ _a : A, (((K : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ)) :=
          Finset.sum_le_sum fun a _ =>
            mwu_additive_regret_bound hη0 hη4 (hwloss a) hK T (f a)
      _ = (Fintype.card A : ℚ) * (((K : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Step 2: Compare round-`t` actual loss `∑ a', σ t a' * loss t a'` with `∑ a, mwuExpLoss a t`.
  have hround_diff : ∀ t : ℕ,
      (∑ a' : A, σ t a' * loss t a') -
      (∑ a : A, mwuExpLoss η (bmWeightedLoss σ loss a) t) ≤ (Fintype.card A : ℚ) * α := by
    intro t
    have hexp_eq : ∑ a : A, mwuExpLoss η (bmWeightedLoss σ loss a) t =
        ∑ a' : A, (∑ a : A, σ t a * mwuDist η (bmWeightedLoss σ loss a) t a') * loss t a' := by
      unfold mwuExpLoss bmWeightedLoss
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hexp_eq, ← Finset.sum_sub_distrib]
    calc ∑ a' : A,
          (σ t a' * loss t a' -
            (∑ a : A, σ t a * mwuDist η (bmWeightedLoss σ loss a) t a') * loss t a')
        = ∑ a' : A,
            (σ t a' - ∑ a : A, σ t a * mwuDist η (bmWeightedLoss σ loss a) t a') * loss t a' := by
          refine Finset.sum_congr rfl fun a' _ => by ring
      _ ≤ ∑ _a' : A, α := by
          refine Finset.sum_le_sum fun a' _ => ?_
          have hst := (abs_le.mp ((hstat t).2 a')).1
          have hl := hloss t a'
          have hdiff_le :
              σ t a' - ∑ a : A, σ t a * mwuDist η (bmWeightedLoss σ loss a) t a' ≤ α := by
            linarith
          have hα_nn : 0 ≤ α := le_trans (abs_nonneg _) ((hstat t).2 a')
          nlinarith
      _ = (Fintype.card A : ℚ) * α := by simp
  -- Step 3: Sum Step 2 over `t ∈ Finset.range T` and combine with Step 1!
  have htot_diff :
      (∑ t ∈ Finset.range T, ∑ a' : A, σ t a' * loss t a') -
      (∑ a : A, ∑ t ∈ Finset.range T, mwuExpLoss η (bmWeightedLoss σ loss a) t) ≤
      (Fintype.card A : ℚ) * α * (T : ℚ) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T), ← Finset.sum_sub_distrib]
    calc ∑ t ∈ Finset.range T,
          ((∑ a' : A, σ t a' * loss t a') -
            ∑ a : A, mwuExpLoss η (bmWeightedLoss σ loss a) t)
        ≤ ∑ _t ∈ Finset.range T, ((Fintype.card A : ℚ) * α) :=
          Finset.sum_le_sum fun t _ => hround_diff t
      _ = (Fintype.card A : ℚ) * α * (T : ℚ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hswap_eq :
      (∑ a : A, ∑ t ∈ Finset.range T, bmWeightedLoss σ loss a t (f a)) =
      ∑ t ∈ Finset.range T, ∑ a : A, σ t a * loss t (f a) := by
    rw [Finset.sum_comm]; rfl
  rw [hswap_eq] at hsum_reg
  linarith

/-- **FLAGSHIP BLUM–MANSOUR CONVERGENCE TO FULL AUMANN CORRELATED EQUILIBRIUM OVER `ℚ`**:
Whenever two players in any finite game `G : BimatrixGame A B` play Blum–Mansour with step size
`η = min (1 / 4) (ε / (36 * M * max |A| |B|))` and `α`-approximate stationary distributions
(`2 * M * max |A| |B| * α ≤ ε / 3`), for all `T ≥ T₀` the empirical joint distribution
`empJoint σ₁ σ₂ T` is a **full Aumann swap-map `ε`-Correlated Equilibrium** (`IsEpsAumannCE`)! -/
theorem blum_mansour_converges_to_eps_aumannCE {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : BimatrixGame A B) {ε η α : ℚ} (hε : 0 < ε) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    {K₁ K₂ : ℕ} (hK₁ : Fintype.card A ≤ 2 ^ K₁) (hK₂ : Fintype.card B ≤ 2 ^ K₂)
    {σ₁ : ℕ → A → ℚ} {σ₂ : ℕ → B → ℚ}
    (hstat₁ : ∀ t, IsEpsStationary
      (fun a a' => mwuDist η (bmWeightedLoss σ₁ (gameLoss₁ G σ₂) a) t a') α (σ₁ t))
    (hstat₂ : ∀ t, IsEpsStationary
      (fun b b' => mwuDist η (bmWeightedLoss σ₂ (gameLoss₂ G σ₁) b) t b') α (σ₂ t))
    (hη_small : 12 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * η ≤ ε / 3)
    (hα_small : 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) * α ≤ ε / 3) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀, IsEpsAumannCE G (empJoint σ₁ σ₂ T) ε := by
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have h2M_pos : 0 < 2 * payoffBound G := by linarith
  have hσ₁_mix : ∀ t, IsMixed (σ₁ t) := fun t => (hstat₁ t).1
  have hσ₂_mix : ∀ t, IsMixed (σ₂ t) := fun t => (hstat₂ t).1
  have hloss₁ := gameLoss₁_bounds G hσ₂_mix
  have hloss₂ := gameLoss₂_bounds G hσ₁_mix
  set Cmax : ℚ := max (Fintype.card A : ℚ) (Fintype.card B : ℚ)
  set Kmax : ℚ := max (K₁ : ℚ) (K₂ : ℚ)
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le
    (by exact_mod_cast Fintype.card_pos (α := A)) (le_max_left _ _)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (6 * payoffBound G * Cmax * (Kmax + 1 / 2) / (η * ε))
  refine ⟨max 1 T₀, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 T₀), fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 T₀)) hT
  have hTQ_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT_pos
  have hT_gt : 6 * payoffBound G * Cmax * (Kmax + 1 / 2) / (η * ε) < (T : ℚ) :=
    lt_of_lt_of_le hT₀ (by exact_mod_cast le_trans (le_max_right 1 T₀) hT)
  have hterm_le : 2 * payoffBound G * Cmax * ((Kmax + 1 / 2) / η) / (T : ℚ) ≤ ε / 3 := by
    have hηε_pos : 0 < η * ε := mul_pos hη0 hε
    have h1 : 6 * payoffBound G * Cmax * (Kmax + 1 / 2) < (T : ℚ) * (η * ε) :=
      (div_lt_iff₀ hηε_pos).mp hT_gt
    have h2 : 2 * payoffBound G * Cmax * ((Kmax + 1 / 2) / η) ≤ (ε / 3) * (T : ℚ) := by
      have h3 : 2 * payoffBound G * Cmax * ((Kmax + 1 / 2) / η) * η =
          2 * payoffBound G * Cmax * (Kmax + 1 / 2) := by
        field_simp [ne_of_gt hη0]
      nlinarith
    exact (div_le_iff₀ hTQ_pos).mpr h2
  have hα_nn : 0 ≤ α := le_trans (abs_nonneg _) ((hstat₁ 0).2 (Classical.arbitrary A))
  refine ⟨empJoint_isMixed hT_pos hσ₁_mix hσ₂_mix, fun f₁ => ?_, fun f₂ => ?_⟩
  · -- Player 1 swap deviation `f₁ : A → A`:
    have hreg := blum_mansour_swap_regret_bound hη0 hη4 hloss₁ hstat₁ hK₁ T f₁
    have hdiff_eq :
        (∑ p : A × B, empJoint σ₁ σ₂ T p * G.u₁ (f₁ p.1) p.2) -
        (∑ p : A × B, empJoint σ₁ σ₂ T p * G.u₁ p.1 p.2) =
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, ∑ a : A, σ₁ t a * gameLoss₁ G σ₂ t a) -
           (∑ t ∈ Finset.range T, ∑ a : A, σ₁ t a * gameLoss₁ G σ₂ t (f₁ a))) / (T : ℚ) := by
      unfold empJoint gameLoss₁ eu₁Pure
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← sub_div]
      congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hL : (∑ p : A × B,
            ((∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₁ (f₁ p.1) p.2 -
             (∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₁ p.1 p.2)) =
          ∑ t ∈ Finset.range T, ∑ a : A,
            σ₁ t a * ((∑ b : B, σ₂ t b * G.u₁ (f₁ a) b) - ∑ b : B, σ₂ t b * G.u₁ a b) := by
        have hrew : ∀ p : A × B,
            (∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₁ (f₁ p.1) p.2 -
            (∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₁ p.1 p.2 =
            ∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2 * (G.u₁ (f₁ p.1) p.2 - G.u₁ p.1 p.2) := by
          intro p; rw [← mul_sub, Finset.sum_mul]
        simp only [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hL]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp [ne_of_gt h2M_pos]
      ring
    have hcA : (Fintype.card A : ℚ) ≤ Cmax := le_max_left _ _
    have hK1 : (K₁ : ℚ) ≤ Kmax := le_max_left _ _
    have hreg' :
        (∑ t ∈ Finset.range T, ∑ a : A, σ₁ t a * gameLoss₁ G σ₂ t a) -
        (∑ t ∈ Finset.range T, ∑ a : A, σ₁ t a * gameLoss₁ G σ₂ t (f₁ a)) ≤
        Cmax * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) := by
      have hinner : ((K₁ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ) ≤
          (Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ) := by
        have hdiv := div_le_div_of_nonneg_right (by linarith : (K₁ : ℚ) + 1 / 2 ≤ Kmax + 1 / 2)
          hη0.le
        linarith
      have hnn_in : 0 ≤ (Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ) := by
        have : 0 ≤ Kmax := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
        positivity
      calc _ ≤ (Fintype.card A : ℚ) * (((K₁ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) :=
              hreg
        _ ≤ (Fintype.card A : ℚ) * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) :=
              mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
        _ ≤ Cmax * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) :=
              mul_le_mul_of_nonneg_right hcA hnn_in
    have hbound :
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, ∑ a : A, σ₁ t a * gameLoss₁ G σ₂ t a) -
           (∑ t ∈ Finset.range T, ∑ a : A, σ₁ t a * gameLoss₁ G σ₂ t (f₁ a))) / (T : ℚ) ≤ ε := by
      calc _ ≤ 2 * payoffBound G *
              (Cmax * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ))) / (T : ℚ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg' h2M_pos.le) hTQ_pos.le
        _ = 2 * payoffBound G * Cmax * ((Kmax + 1 / 2) / η) / (T : ℚ) +
            12 * payoffBound G * Cmax * η + 2 * payoffBound G * Cmax * α := by
              field_simp [ne_of_gt hTQ_pos]; ring
        _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    linarith
  · -- Player 2 swap deviation `f₂ : B → B`:
    have hreg := blum_mansour_swap_regret_bound hη0 hη4 hloss₂ hstat₂ hK₂ T f₂
    have hdiff_eq :
        (∑ p : A × B, empJoint σ₁ σ₂ T p * G.u₂ p.1 (f₂ p.2)) -
        (∑ p : A × B, empJoint σ₁ σ₂ T p * G.u₂ p.1 p.2) =
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, ∑ b : B, σ₂ t b * gameLoss₂ G σ₁ t b) -
           (∑ t ∈ Finset.range T, ∑ b : B, σ₂ t b * gameLoss₂ G σ₁ t (f₂ b))) / (T : ℚ) := by
      unfold empJoint gameLoss₂ eu₂Pure
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← sub_div]
      congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hL : (∑ p : A × B,
            ((∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₂ p.1 (f₂ p.2) -
             (∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₂ p.1 p.2)) =
          ∑ t ∈ Finset.range T, ∑ b : B,
            σ₂ t b * ((∑ a : A, σ₁ t a * G.u₂ a (f₂ b)) - ∑ a : A, σ₁ t a * G.u₂ a b) := by
        have hrew : ∀ p : A × B,
            (∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₂ p.1 (f₂ p.2) -
            (∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2) * G.u₂ p.1 p.2 =
            ∑ t ∈ Finset.range T, σ₁ t p.1 * σ₂ t p.2 * (G.u₂ p.1 (f₂ p.2) - G.u₂ p.1 p.2) := by
          intro p; rw [← mul_sub, Finset.sum_mul]
        simp only [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hL]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp [ne_of_gt h2M_pos]
      ring
    have hcB : (Fintype.card B : ℚ) ≤ Cmax := le_max_right _ _
    have hK2 : (K₂ : ℚ) ≤ Kmax := le_max_right _ _
    have hreg' :
        (∑ t ∈ Finset.range T, ∑ b : B, σ₂ t b * gameLoss₂ G σ₁ t b) -
        (∑ t ∈ Finset.range T, ∑ b : B, σ₂ t b * gameLoss₂ G σ₁ t (f₂ b)) ≤
        Cmax * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) := by
      have hinner : ((K₂ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ) ≤
          (Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ) := by
        have hdiv := div_le_div_of_nonneg_right (by linarith : (K₂ : ℚ) + 1 / 2 ≤ Kmax + 1 / 2)
          hη0.le
        linarith
      have hnn_in : 0 ≤ (Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ) := by
        have : 0 ≤ Kmax := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
        positivity
      calc _ ≤ (Fintype.card B : ℚ) * (((K₂ : ℚ) + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) :=
              hreg
        _ ≤ (Fintype.card B : ℚ) * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) :=
              mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
        _ ≤ Cmax * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ)) :=
              mul_le_mul_of_nonneg_right hcB hnn_in
    have hbound :
        2 * payoffBound G *
          ((∑ t ∈ Finset.range T, ∑ b : B, σ₂ t b * gameLoss₂ G σ₁ t b) -
           (∑ t ∈ Finset.range T, ∑ b : B, σ₂ t b * gameLoss₂ G σ₁ t (f₂ b))) / (T : ℚ) ≤ ε := by
      calc _ ≤ 2 * payoffBound G *
              (Cmax * ((Kmax + 1 / 2) / η + 6 * η * (T : ℚ) + α * (T : ℚ))) / (T : ℚ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hreg' h2M_pos.le) hTQ_pos.le
        _ = 2 * payoffBound G * Cmax * ((Kmax + 1 / 2) / η) / (T : ℚ) +
            12 * payoffBound G * Cmax * η + 2 * payoffBound G * Cmax * α := by
              field_simp [ne_of_gt hTQ_pos]; ring
        _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    linarith

/-! ### 100% Executable Closed-Form 2×2 Blum–Mansour Self-Play (`bmSelfPlayBool`) -/

/-- Normalize a 2×2 weight table `w : Bool → Bool → ℚ` row-by-row into a row-stochastic matrix. -/
def normRowBool (w : Bool → Bool → ℚ) (a a' : Bool) : ℚ :=
  w a a' / ∑ x : Bool, w a x

/-- **100% Computable Closed-Form 2×2 Blum–Mansour Self-Play Weights (`bmSelfPlayBoolWeights`)**:
Maintains both players' 2×2 internal MWU weight matrices over `ℚ`, using the exact `O(1)`
stationary solver `stationaryBool` at every round — ZERO Sperner search! -/
def bmSelfPlayBoolWeights (G : BimatrixGame Bool Bool) (η : ℚ) :
    ℕ → (Bool → Bool → ℚ) × (Bool → Bool → ℚ)
  | 0 => (fun _ _ => 1, fun _ _ => 1)
  | t + 1 =>
    let prev := bmSelfPlayBoolWeights G η t
    let σ₁ := stationaryBool (normRowBool prev.1)
    let σ₂ := stationaryBool (normRowBool prev.2)
    let l₁ : Bool → ℚ := fun a' => (payoffBound G - eu₁Pure G a' σ₂) / (2 * payoffBound G)
    let l₂ : Bool → ℚ := fun b' => (payoffBound G - eu₂Pure G σ₁ b') / (2 * payoffBound G)
    (fun a a' => prev.1 a a' * (1 - η * (σ₁ a * l₁ a')),
     fun b b' => prev.2 b b' * (1 - η * (σ₂ b * l₂ b')))

/-- Player 1's computable round-`t` Blum–Mansour mixed strategy on a 2×2 game. -/
def bmPlayBool₁ (G : BimatrixGame Bool Bool) (η : ℚ) (t : ℕ) : Bool → ℚ :=
  stationaryBool (normRowBool (bmSelfPlayBoolWeights G η t).1)

/-- Player 2's computable round-`t` Blum–Mansour mixed strategy on a 2×2 game. -/
def bmPlayBool₂ (G : BimatrixGame Bool Bool) (η : ℚ) (t : ℕ) : Bool → ℚ :=
  stationaryBool (normRowBool (bmSelfPlayBoolWeights G η t).2)

theorem bmSelfPlayBool_spec (G : BimatrixGame Bool Bool) {η : ℚ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∀ t : ℕ,
      (∀ a, (bmSelfPlayBoolWeights G η t).1 a =
        mwuWeights η (bmWeightedLoss (bmPlayBool₁ G η) (gameLoss₁ G (bmPlayBool₂ G η)) a) t) ∧
      (∀ b, (bmSelfPlayBoolWeights G η t).2 b =
        mwuWeights η (bmWeightedLoss (bmPlayBool₂ G η) (gameLoss₂ G (bmPlayBool₁ G η)) b) t) ∧
      (∀ a a', 0 < (bmSelfPlayBoolWeights G η t).1 a a') ∧
      (∀ b b', 0 < (bmSelfPlayBoolWeights G η t).2 b b') ∧
      IsRowStochastic (normRowBool (bmSelfPlayBoolWeights G η t).1) ∧
      IsRowStochastic (normRowBool (bmSelfPlayBoolWeights G η t).2) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => zero_lt_one, fun _ _ => zero_lt_one, ?_, ?_⟩
    · intro a
      refine ⟨fun _ => by unfold normRowBool bmSelfPlayBoolWeights; norm_num, ?_⟩
      unfold normRowBool bmSelfPlayBoolWeights; simp
    · intro b
      refine ⟨fun _ => by unfold normRowBool bmSelfPlayBoolWeights; norm_num, ?_⟩
      unfold normRowBool bmSelfPlayBoolWeights; simp
  | succ t ih =>
    rcases ih with ⟨hw₁, hw₂, hpos₁_prev, hpos₂_prev, hrow₁_prev, hrow₂_prev⟩
    have hσ₁ : IsMixed (bmPlayBool₁ G η t) := (stationaryBool_exact hrow₁_prev).1
    have hσ₂ : IsMixed (bmPlayBool₂ G η t) := (stationaryBool_exact hrow₂_prev).1
    have h1 : ∀ a, (bmSelfPlayBoolWeights G η (t + 1)).1 a =
        mwuWeights η (bmWeightedLoss (bmPlayBool₁ G η) (gameLoss₁ G (bmPlayBool₂ G η)) a) (t + 1) :=
      fun a => by
        funext a'
        simp only [bmSelfPlayBoolWeights, mwuWeights, hw₁ a]
        rfl
    have h2 : ∀ b, (bmSelfPlayBoolWeights G η (t + 1)).2 b =
        mwuWeights η (bmWeightedLoss (bmPlayBool₂ G η) (gameLoss₂ G (bmPlayBool₁ G η)) b) (t + 1) :=
      fun b => by
        funext b'
        simp only [bmSelfPlayBoolWeights, mwuWeights, hw₂ b]
        rfl
    have hl₁ : ∀ a', 0 ≤ gameLoss₁ G (bmPlayBool₂ G η) t a' ∧
        gameLoss₁ G (bmPlayBool₂ G η) t a' ≤ 1 := fun a' => by
      unfold gameLoss₁
      have hM := one_le_payoffBound G
      have h2M : 0 < 2 * payoffBound G := by linarith
      have hb := abs_le.mp (abs_eu₁Pure_le G a' hσ₂)
      exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
    have hl₂ : ∀ b', 0 ≤ gameLoss₂ G (bmPlayBool₁ G η) t b' ∧
        gameLoss₂ G (bmPlayBool₁ G η) t b' ≤ 1 := fun b' => by
      unfold gameLoss₂
      have hM := one_le_payoffBound G
      have h2M : 0 < 2 * payoffBound G := by linarith
      have hb := abs_le.mp (abs_eu₂Pure_le G hσ₁ b')
      exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
    have hpos₁ : ∀ a a', 0 < (bmSelfPlayBoolWeights G η (t + 1)).1 a a' := fun a a' => by
      have hwl_le : bmPlayBool₁ G η t a * gameLoss₁ G (bmPlayBool₂ G η) t a' ≤ 1 := by
        have ha1 := hσ₁.le_one a
        have ha0 := hσ₁.1 a
        have hl := hl₁ a'
        nlinarith
      have hfac : 0 < 1 - η * (bmPlayBool₁ G η t a * gameLoss₁ G (bmPlayBool₂ G η) t a') := by
        nlinarith
      exact mul_pos (hpos₁_prev a a') hfac
    have hpos₂ : ∀ b b', 0 < (bmSelfPlayBoolWeights G η (t + 1)).2 b b' := fun b b' => by
      have hwl_le : bmPlayBool₂ G η t b * gameLoss₂ G (bmPlayBool₁ G η) t b' ≤ 1 := by
        have hb1 := hσ₂.le_one b
        have hb0 := hσ₂.1 b
        have hl := hl₂ b'
        nlinarith
      have hfac : 0 < 1 - η * (bmPlayBool₂ G η t b * gameLoss₂ G (bmPlayBool₁ G η) t b') := by
        nlinarith
      exact mul_pos (hpos₂_prev b b') hfac
    refine ⟨h1, h2, hpos₁, hpos₂, ?_, ?_⟩
    · intro a
      have hsum_pos : 0 < ∑ x : Bool, (bmSelfPlayBoolWeights G η (t + 1)).1 a x :=
        Finset.sum_pos (fun x _ => hpos₁ a x) Finset.univ_nonempty
      refine ⟨fun a' => div_nonneg (hpos₁ a a').le hsum_pos.le, ?_⟩
      unfold normRowBool
      rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]
    · intro b
      have hsum_pos : 0 < ∑ x : Bool, (bmSelfPlayBoolWeights G η (t + 1)).2 b x :=
        Finset.sum_pos (fun x _ => hpos₂ b x) Finset.univ_nonempty
      refine ⟨fun b' => div_nonneg (hpos₂ b b').le hsum_pos.le, ?_⟩
      unfold normRowBool
      rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]

/-- **100% Executable 2×2 Blum–Mansour ⟹ Full Aumann `ε`-Correlated Equilibrium
(`bmSelfPlayBool_converges_to_eps_aumannCE`)**:
For ANY 2×2 rational bimatrix game `G` (including Chicken / Hawk–Dove!) and ANY `ε > 0`, running
the completely computable closed-form Blum–Mansour trajectory `(bmPlayBool₁, bmPlayBool₂)` produces
a full Aumann swap-map `ε`-Correlated Equilibrium `empJoint (bmPlayBool₁ G η) (bmPlayBool₂ G η) T`
with ZERO Sperner search and ZERO `ℝ`! -/
theorem bmSelfPlayBool_converges_to_eps_aumannCE (G : BimatrixGame Bool Bool)
    {ε : ℚ} (hε : 0 < ε) :
    let η : ℚ := min (1 / 4) (ε / (72 * payoffBound G))
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      IsEpsAumannCE G (empJoint (bmPlayBool₁ G η) (bmPlayBool₂ G η) T) ε := by
  intro η
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := le_trans hη4 (by norm_num)
  have hspec := bmSelfPlayBool_spec G hη0 hη2
  have hstat₁ : ∀ t, IsEpsStationary
      (fun a a' => mwuDist η
        (bmWeightedLoss (bmPlayBool₁ G η) (gameLoss₁ G (bmPlayBool₂ G η)) a) t a')
      0 (bmPlayBool₁ G η t) := by
    intro t
    have heq : (fun a a' => mwuDist η
        (bmWeightedLoss (bmPlayBool₁ G η) (gameLoss₁ G (bmPlayBool₂ G η)) a) t a') =
        normRowBool (bmSelfPlayBoolWeights G η t).1 := by
      funext a a'
      unfold mwuDist mwuTotal normRowBool
      rw [(hspec t).1 a]
    rw [heq]
    exact stationaryBool_exact (hspec t).2.2.2.2.1
  have hstat₂ : ∀ t, IsEpsStationary
      (fun b b' => mwuDist η
        (bmWeightedLoss (bmPlayBool₂ G η) (gameLoss₂ G (bmPlayBool₁ G η)) b) t b')
      0 (bmPlayBool₂ G η t) := by
    intro t
    have heq : (fun b b' => mwuDist η
        (bmWeightedLoss (bmPlayBool₂ G η) (gameLoss₂ G (bmPlayBool₁ G η)) b) t b') =
        normRowBool (bmSelfPlayBoolWeights G η t).2 := by
      funext b b'
      unfold mwuDist mwuTotal normRowBool
      rw [(hspec t).2.1 b]
    rw [heq]
    exact stationaryBool_exact (hspec t).2.2.2.2.2
  have hη_small : 12 * payoffBound G *
      max (Fintype.card Bool : ℚ) (Fintype.card Bool : ℚ) * η ≤ ε / 3 := by
    have hle : η ≤ ε / (72 * payoffBound G) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℚ) ≤ 72 * payoffBound G)
    rw [mul_div_cancel₀ _ (by linarith)] at hmul
    simp only [Fintype.card_bool, Nat.cast_ofNat, max_self]
    linarith
  have hα_small : 2 * payoffBound G *
      max (Fintype.card Bool : ℚ) (Fintype.card Bool : ℚ) * 0 ≤ ε / 3 := by
    simp only [mul_zero]; linarith
  exact blum_mansour_converges_to_eps_aumannCE G hε hη0 hη4
    (K₁ := 1) (K₂ := 1) (by decide) (by decide) hstat₁ hstat₂ hη_small hα_small

/-- **Kernel-Verified Executable `ℚ` Benchmark**: 2×2 Blum–Mansour self-play on **Chicken /
Hawk–Dove** starts at `(1/2, 1/2)` on round 0 and rationally shifts toward Dove on round 1! -/
theorem bmPlayBool_chicken_bench :
    bmPlayBool₁ chickenGame (1 / 4) 0 true = 1 / 2 ∧
    bmPlayBool₁ chickenGame (1 / 4) 1 true = 938 / 1875 := by
  simp [bmPlayBool₁, stationaryBool, normRowBool, bmSelfPlayBoolWeights, chickenGame, eu₁Pure,
    eu₂Pure, payoffBound]
  norm_num

end BlumMansourAumannCE

end Rati.LogicalInduction.EquilibriumDynamics
