/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.DefensiveLI
import Rati.LogicalInduction.Imprecise
import Rati.LogicalInduction.StochasticGames
import Rati.LogicalInduction.TrainableInfra

/-!
# Native Predictor–Trader Minimax & Label-Free Arbitrage Co-Training (`ℝ`-Free over `ℚ`)

This module develops a **100% `ℝ`-free, computable rational theory of Predictor–Trader Minimax
Co-Training** for Logical Induction and Infra-Bayesian / Bid-Ask predictors over `ℚ`:

## Architecture & Main Results

1. **§1 Label-Free Logical Arbitrage Gradients (Dutch-Book & Self-Trust Drift)**:
   * **Deductive Dutch-Book Arbitrage (ZERO Labels Needed)**:
     - **`modusPonens_dutchBook_label_free`** (plus `modusPonens_dutchBook_exec` and Bid-Ask
       generalization `modusPonens_bidAsk_dutchBook_label_free`): if `(pA, pImp, pB)` violates
       modus ponens coherence (`pA + pImp - 1 > pB`), the explicit label-free portfolio
       `(-1, -1, +1)` earns strictly positive profit `≥ pA + pImp - 1 - pB > 0` in **EVERY**
       consistent Boolean world `w : Bool × Bool` simultaneously!
     - **`negation_dutchBook_label_free`**: if `p φ + p ψ ≠ 1` for contradictory claims
       (`∀ w, eval w φ + eval w ψ = 1`), an explicit label-free portfolio earns exact profit
       `|p φ + p ψ - 1| > 0` in every world!
     - **`entailment_dutchBook_label_free`** (and `entailment_bidAsk_dutchBook_label_free`):
       if `∀ w, eval w φ ≤ eval w ψ` and `p φ > p ψ`, buying `ψ` and selling `φ` earns
       `≥ p φ - p ψ > 0` in every world!
   * **Fast-vs-Slow Compute-Budget Self-Trust Arbitrage (ZERO External Labels Needed)**:
     - `selfTrustArbProfit pFast pSlow c T := ∑ t ∈ Finset.range T, c t * (pSlow t - pFast t)`.
     - **`selfTrust_brier_distillation_identity`**: for `c t = pSlow t - pFast t`, the
       label-free self-trust arbitrage equals the exact squared distillation gap
       `∑ (pSlow t - pFast t)^2`, and whenever `pSlow` is unbiased along the drift direction
       (`∑ (pSlow t - pFast t) * (y t - pSlow t) = 0`), yields the exact Pythagorean
       reasoning-distillation identity:
       `∑ (y t - pFast t)^2 = ∑ (y t - pSlow t)^2 + ∑ (pSlow t - pFast t)^2`!

2. **§2 Bid-Ask Minimax Co-Training & Exact Spread-Regularization Phase Transition**:
   * Single-claim Bid-Ask trader payoff `bidAskPayoff b a w q` (linked directly to
     `Imprecise.bidAskTerm` via `bidAskPayoff_eq_bidAskTerm`) and exact worst-case arbitrage
     `worstArb L U b a := max (max (U - a) 0) (max (b - L) 0)`.
   * **`worstArb_eq_sup`**: proves that `worstArb L U b a` upper-bounds `bidAskPayoff b a w q`
     for all `w ∈ [L, U]` and `|q| ≤ 1`, AND is attained by an explicit 3-action adversarial
     trader bank `{(+1, U), (-1, L), (0, L)}`.
   * Regularized minimax co-training objective `coTrainObj L U lam b a := worstArb L U b a +
     lam * (a - b)` with exact optimum `coTrainOptVal L U lam := min lam (1 / 2) * (U - L)`.
   * **FLAGSHIP EXACT PHASE-TRANSITION THEOREM (`coTrainObj_phase_transition`)**:
     - **Regime A (`0 < lam < 1 / 2`, Knightian / Ambiguity-Preserving)**: the **exact unique
       minimizer** is the Walley credal envelope `(b*, a*) = (L, U)` with value `lam * (U - L)`
       and **zero arbitrage** (`worstArb = 0`) — collapsing to sharp `(v, v)` on settled claims
       (`L = U = v`) while preserving the full Knightian spread `[L, U]` on unresolved claims!
     - **Regime B (`1 / 2 < lam`, Over-Regularized Sharp Collapse)**: the **exact unique
       minimizer** is the sharp midpoint `(m, m)` (`m = (L + U) / 2`) with value `(U - L) / 2`,
       destroying the Knightian spread and leaving strictly positive arbitrage `(U - L) / 2 > 0`!
     - **Critical Threshold (`lam = 1 / 2`)**: the minimizers are **exactly** all symmetric
       sub-intervals `[m - r, m + r]` (`0 ≤ r ≤ (U - L) / 2`), each achieving `(U - L) / 2`!
   * Quantitative stability bounds `coTrainObj_subopt_knightian_bounds` (tracking `(L, U)`)
     and `coTrainObj_subopt_collapse_spread_bound` (spread collapse in Regime B).

3. **§3 Computable `ℚ`-Exact Minimax Co-Training Loop (`coTrainMWU`)**:
   * Discrete valid Bid-Ask grid `GridInterval G` with resolution `1 / (G + 1)` competing against
     the 3-trader adversarial bank `CoTrainTrader` via `StochasticGames.mwuSolveZeroSum`
     (built directly on `Online.mwuWeights` / `Online.mwu_additive_regret_bound`).
   * Because the co-training payoff is affine in `(b, a)`, the mixed predictor output collapses
     with zero loss to a single deterministic valid Bid-Ask quote `coTrainMWUQuote L U lam G ε`.
   * **`coTrainMWU_converges_to_eps_saddle_rat`**: for every `ε > 0` and grid resolution `G`,
     `coTrainMWU` computes an `ε`-saddle point whose deterministic Bid-Ask quote satisfies
     `coTrainOptVal L U lam ≤ coTrainObj L U lam b a ≤ coTrainOptVal L U lam + ε + 1 / (G + 1)`
     (and `≤ coTrainOptVal L U lam + ε + 1 / G` for `1 ≤ G`), recovering `[L, U]` for
     `0 < lam < 1 / 2` and collapsing to the sharp midpoint for `1 / 2 < lam`!

4. **§4 Kernel-Verified Concrete Rational Benchmarks**:
   * `bench_modusPonens_dutchBook`: inconsistent prices `(4/5, 9/10, 3/10)` exploited for
     guaranteed profit `≥ 2/5` across all 4 Boolean worlds without labels.
   * `bench_coTrain_phase_transition`: `[L, U] = [1/4, 3/4]` exhibiting the exact phase
     transition across `lam = 1/4 < 1/2`, `lam = 1/2`, and `lam = 3/4 > 1/2`.
   * `bench_selfTrust_brier_distillation`: concrete Pythagorean distillation identity check.
-/

namespace Rati.LogicalInduction.CoTrainedLIA

open scoped BigOperators
open Rati.LogicalInduction Rati.LogicalInduction.Imprecise Rati.LogicalInduction.Online
  Rati.LogicalInduction.ReflectiveOracle Rati.LogicalInduction.EquilibriumDynamics
  Rati.LogicalInduction.StochasticGames Rati.LogicalInduction.TrainableInfra

/-! ## §1 Label-Free Logical Arbitrage Gradients (Dutch-Book & Self-Trust Drift) -/

section LabelFreeDutchBook

/-- Three-claim Modus Ponens triple `(A, A → B, B)`. -/
inductive MPClaim where
  | A
  | imp
  | B
  deriving DecidableEq, Repr

/-- Consistent Boolean truth evaluation of `(A, A → B, B)` in world `w = (a, b) : Bool × Bool`. -/
def mpEval (w : Bool × Bool) : MPClaim → ℚ
  | .A => if w.1 then 1 else 0
  | .imp => if !w.1 || w.2 then 1 else 0
  | .B => if w.2 then 1 else 0

/-- Explicit label-free Modus Ponens Dutch-Book portfolio: sell `A`, sell `A → B`, buy `B`
(`q = (-1, -1, +1)`). -/
def mpDutchBookOrders : ExecPortfolio MPClaim ℚ :=
  [(.A, -1), (.imp, -1), (.B, 1)]

/-- `Finsupp`-based `Portfolio` form of the Modus Ponens Dutch-Book trade `(-1, -1, +1)`. -/
noncomputable def mpDutchBookPort : Portfolio MPClaim ℚ :=
  Finsupp.single .A (-1) + Finsupp.single .imp (-1) + Finsupp.single .B 1

theorem mpDutchBookPort_eq_toPortfolio :
    mpDutchBookPort = mpDutchBookOrders.toPortfolio := by
  simp [mpDutchBookPort, mpDutchBookOrders, ExecPortfolio.toPortfolio, add_assoc]

/-- Key Boolean tautology inequality: in every consistent Boolean world `w : Bool × Bool`,
`eval w B - eval w A - eval w (A → B) ≥ -1`. -/
theorem mpEval_tautology_ge (w : Bool × Bool) :
    (-1 : ℚ) ≤ mpEval w .B - mpEval w .A - mpEval w .imp := by
  rcases w with ⟨a, b⟩
  cases a <;> cases b <;> dsimp [mpEval] <;> norm_num

/-- **Executable Label-Free Modus Ponens Dutch-Book (`modusPonens_dutchBook_exec`)**:
If prices `(pA, pImp, pB)` violate modus ponens coherence (`pA + pImp - 1 > pB`), then the
explicit executable portfolio `(-1, -1, +1)` earns strictly positive profit
`≥ pA + pImp - 1 - pB > 0` in **EVERY** consistent Boolean world `w : Bool × Bool` simultaneously
— requiring ZERO ground-truth labels! -/
theorem modusPonens_dutchBook_exec (price : MPClaim → ℚ)
    (hviol : price .B < price .A + price .imp - 1) (w : Bool × Bool) :
    0 < price .A + price .imp - 1 - price .B ∧
    price .A + price .imp - 1 - price .B ≤ execProfit price mpEval mpDutchBookOrders w := by
  have htaut := mpEval_tautology_ge w
  refine ⟨by linarith, ?_⟩
  unfold execProfit mpDutchBookOrders
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

/-- **Label-Free Modus Ponens Dutch-Book Theorem (`modusPonens_dutchBook_label_free`)**:
If a market `P : Market MPClaim ℚ` on day `n` violates modus ponens coherence
(`P n .A + P n .imp - 1 > P n .B`), then `mpDutchBookPort` (`sell A`, `sell A → B`, `buy B`)
earns strictly positive profit `≥ P n .A + P n .imp - 1 - P n .B > 0` in **EVERY** consistent
Boolean world `w : Bool × Bool` simultaneously, with ZERO ground-truth labels `y`! -/
theorem modusPonens_dutchBook_label_free (P : Market MPClaim ℚ) (n : ℕ)
    (hviol : P n .B < P n .A + P n .imp - 1) (w : Bool × Bool) :
    0 < P n .A + P n .imp - 1 - P n .B ∧
    P n .A + P n .imp - 1 - P n .B ≤ portfolioProfit P mpEval mpDutchBookPort w n := by
  rw [mpDutchBookPort_eq_toPortfolio, ← execProfit_eq_portfolioProfit]
  exact modusPonens_dutchBook_exec (P n) hviol w

/-- **Bid-Ask Label-Free Modus Ponens Dutch-Book (`modusPonens_bidAsk_dutchBook_label_free`)**:
In any `Imprecise.BidAskMarket MPClaim ℚ`, if `bid A + bid (A → B) - 1 > ask B`, then
`mpDutchBookPort` earns `≥ bid A + bid (A → B) - 1 - ask B > 0` in EVERY consistent Boolean
world `w : Bool × Bool`! -/
theorem modusPonens_bidAsk_dutchBook_label_free (M : BidAskMarket MPClaim ℚ) (n : ℕ)
    (hviol : M.ask n .B < M.bid n .A + M.bid n .imp - 1) (w : Bool × Bool) :
    0 < M.bid n .A + M.bid n .imp - 1 - M.ask n .B ∧
    M.bid n .A + M.bid n .imp - 1 - M.ask n .B ≤
      bidAskPortfolioProfit M mpEval mpDutchBookPort w n := by
  have htaut := mpEval_tautology_ge w
  refine ⟨by linarith, ?_⟩
  have hsup1 := bidAskPortfolioProfit_add_ge M mpEval
    (Finsupp.single .A (-1) + Finsupp.single .imp (-1)) (Finsupp.single .B 1) w n
  have hsup2 := bidAskPortfolioProfit_add_ge M mpEval
    (Finsupp.single .A (-1)) (Finsupp.single .imp (-1)) w n
  have hA : bidAskPortfolioProfit M mpEval (Finsupp.single .A (-1)) w n =
      -(mpEval w .A - M.bid n .A) := by
    rw [bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hneg : ¬ (0 : ℚ) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte]; ring
  have hImp : bidAskPortfolioProfit M mpEval (Finsupp.single .imp (-1)) w n =
      -(mpEval w .imp - M.bid n .imp) := by
    rw [bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hneg : ¬ (0 : ℚ) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte]; ring
  have hB : bidAskPortfolioProfit M mpEval (Finsupp.single .B 1) w n =
      mpEval w .B - M.ask n .B := by
    rw [bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hpos : (0 : ℚ) ≤ 1 := zero_le_one
    simp only [hpos, ↓reduceIte]; ring
  unfold mpDutchBookPort
  linarith

/-- **Label-Free Negation Dutch-Book Theorem (`negation_dutchBook_label_free`)**:
For any complementary claim pair `(φ, ψ)` (`∀ w, eval w φ + eval w ψ = 1`), if
`P n φ + P n ψ ≠ 1`, then buying both (when sum `< 1`) or selling both (when sum `> 1`)
earns exact strictly positive profit `|P n φ + P n ψ - 1| > 0` in **EVERY** world `w`! -/
theorem negation_dutchBook_label_free {Φ World : Type*}
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (φ ψ : Φ) (n : ℕ)
    (hneg : ∀ w, eval w φ + eval w ψ = 1)
    (hviol : P n φ + P n ψ ≠ 1) :
    let s : ℚ := if P n φ + P n ψ < 1 then 1 else -1
    let port : Portfolio Φ ℚ := Finsupp.single φ s + Finsupp.single ψ s
    0 < |P n φ + P n ψ - 1| ∧
    ∀ w, portfolioProfit P eval port w n = |P n φ + P n ψ - 1| := by
  intro s port
  have hne0 : P n φ + P n ψ - 1 ≠ 0 := sub_ne_zero.mpr hviol
  refine ⟨abs_pos.mpr hne0, fun w => ?_⟩
  have hprof : portfolioProfit P eval port w n = s * (1 - (P n φ + P n ψ)) := by
    dsimp only [port]
    rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]
    calc s * (eval w φ - P n φ) + s * (eval w ψ - P n ψ)
        = s * ((eval w φ + eval w ψ) - (P n φ + P n ψ)) := by ring
      _ = s * (1 - (P n φ + P n ψ)) := by rw [hneg w]
  rw [hprof]
  dsimp only [s]
  split_ifs with hlt
  · rw [one_mul, abs_of_neg (by linarith)]; ring
  · have hgt : 1 < P n φ + P n ψ :=
      lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hviol)
    rw [abs_of_pos (by linarith)]; ring

/-- **Label-Free Entailment Dutch-Book Theorem (`entailment_dutchBook_label_free`)**:
Whenever `φ` entails `ψ` across all consistent worlds (`∀ w, eval w φ ≤ eval w ψ`), if a
predictor prices `P n ψ < P n φ`, then buying `ψ` and selling `φ` earns strictly positive
profit `≥ P n φ - P n ψ > 0` in **EVERY** world `w`, with ZERO labels! -/
theorem entailment_dutchBook_label_free {Φ World : Type*}
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (φ ψ : Φ) (n : ℕ)
    (hent : ∀ w, eval w φ ≤ eval w ψ)
    (hviol : P n ψ < P n φ) (w : World) :
    0 < P n φ - P n ψ ∧
    P n φ - P n ψ ≤
      portfolioProfit P eval (Finsupp.single ψ 1 + Finsupp.single φ (-1)) w n := by
  refine ⟨sub_pos.mpr hviol, ?_⟩
  rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]
  linarith [hent w]

/-- **Bid-Ask Label-Free Entailment Dutch-Book (`entailment_bidAsk_dutchBook_label_free`)**:
In any `Imprecise.BidAskMarket Φ ℚ`, if `∀ w, eval w φ ≤ eval w ψ` and `M.ask n ψ < M.bid n φ`,
then buying `ψ` and selling `φ` earns `≥ M.bid n φ - M.ask n ψ > 0` in **EVERY** world `w`! -/
theorem entailment_bidAsk_dutchBook_label_free {Φ World : Type*}
    (M : BidAskMarket Φ ℚ) (eval : World → Φ → ℚ) (φ ψ : Φ) (n : ℕ)
    (hent : ∀ w, eval w φ ≤ eval w ψ)
    (hviol : M.ask n ψ < M.bid n φ) (w : World) :
    0 < M.bid n φ - M.ask n ψ ∧
    M.bid n φ - M.ask n ψ ≤
      bidAskPortfolioProfit M eval (Finsupp.single ψ 1 + Finsupp.single φ (-1)) w n := by
  refine ⟨sub_pos.mpr hviol, ?_⟩
  have hsup := bidAskPortfolioProfit_add_ge M eval
    (Finsupp.single ψ 1) (Finsupp.single φ (-1)) w n
  have hbuy : bidAskPortfolioProfit M eval (Finsupp.single ψ 1) w n =
      eval w ψ - M.ask n ψ := by
    rw [bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hpos : (0 : ℚ) ≤ 1 := zero_le_one
    simp only [hpos, ↓reduceIte]; ring
  have hsell : bidAskPortfolioProfit M eval (Finsupp.single φ (-1)) w n =
      -(eval w φ - M.bid n φ) := by
    rw [bidAskPortfolioProfit_single]
    unfold bidAskTerm
    have hneg : ¬ (0 : ℚ) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte]; ring
  linarith [hent w]

end LabelFreeDutchBook

section SelfTrustDrift

/-- **Label-Free Self-Trust Arbitrage Profit (`selfTrustArbProfit`)**:
Profit earned by a drift critic `c : ℕ → ℚ` buying `c t` shares at the fast predictor's price
`pFast t` and unwinding at the slower/deeper compute predictor's price `pSlow t`, with ZERO
external ground-truth labels! -/
def selfTrustArbProfit (pFast pSlow c : ℕ → ℚ) (T : ℕ) : ℚ :=
  ∑ t ∈ Finset.range T, c t * (pSlow t - pFast t)

/-- Cumulative squared Brier loss `∑_{t < T} (y t - p t)^2`. -/
def brierLossSum (p y : ℕ → ℚ) (T : ℕ) : ℚ :=
  ∑ t ∈ Finset.range T, (y t - p t) ^ 2

/-- Whenever fast and slow predictions both lie in `[0, 1]`, the canonical drift critic
`c t = pSlow t - pFast t` is automatically bounded: `|c t| ≤ 1`. -/
theorem selfTrust_driftCritic_abs_le_one {pFast pSlow : ℕ → ℚ}
    (hFast : ∀ t, 0 ≤ pFast t ∧ pFast t ≤ 1)
    (hSlow : ∀ t, 0 ≤ pSlow t ∧ pSlow t ≤ 1) (t : ℕ) :
    |pSlow t - pFast t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(hFast t).1, (hFast t).2, (hSlow t).1, (hSlow t).2]

/-- Exact algebraic Brier decomposition into slow loss, label-free distillation gap, and
cross-term `2 * ∑ (pSlow t - pFast t) * (y t - pSlow t)`. -/
theorem brierLossSum_decomp (pFast pSlow y : ℕ → ℚ) (T : ℕ) :
    brierLossSum pFast y T =
      brierLossSum pSlow y T +
        (∑ t ∈ Finset.range T, (pSlow t - pFast t) ^ 2) +
        2 * ∑ t ∈ Finset.range T, (pSlow t - pFast t) * (y t - pSlow t) := by
  unfold brierLossSum
  calc ∑ t ∈ Finset.range T, (y t - pFast t) ^ 2
      = ∑ t ∈ Finset.range T,
          ((y t - pSlow t) ^ 2 + (pSlow t - pFast t) ^ 2 +
            2 * ((pSlow t - pFast t) * (y t - pSlow t))) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = (∑ t ∈ Finset.range T, (y t - pSlow t) ^ 2) +
          (∑ t ∈ Finset.range T, (pSlow t - pFast t) ^ 2) +
          ∑ t ∈ Finset.range T, 2 * ((pSlow t - pFast t) * (y t - pSlow t)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ t ∈ Finset.range T, (y t - pSlow t) ^ 2) +
          (∑ t ∈ Finset.range T, (pSlow t - pFast t) ^ 2) +
          2 * ∑ t ∈ Finset.range T, (pSlow t - pFast t) * (y t - pSlow t) := by
        rw [Finset.mul_sum]

/-- **FLAGSHIP FAST-VS-SLOW REASONING-DISTILLATION IDENTITY
(`selfTrust_brier_distillation_identity`)**:
1. With the drift critic `c t = pSlow t - pFast t`, the label-free self-trust arbitrage equals
   the exact squared distillation gap `∑_{t < T} (pSlow t - pFast t)^2` (always `≥ 0`).
2. For **ANY** true label sequence `y : ℕ → ℚ`, if `pSlow` is unbiased along the drift direction
   (`∑_{t < T} (pSlow t - pFast t) * (y t - pSlow t) = 0`), then:
   `∑_{t < T} (y t - pFast t)^2 = ∑_{t < T} (y t - pSlow t)^2 + ∑_{t < T} (pSlow t - pFast t)^2`
   — so minimizing label-free self-trust arbitrage against the slower compute budget **identically
   reduces true Brier loss without needing a single external label**! -/
theorem selfTrust_brier_distillation_identity (pFast pSlow y : ℕ → ℚ) (T : ℕ)
    (hunbiased : ∑ t ∈ Finset.range T, (pSlow t - pFast t) * (y t - pSlow t) = 0) :
    selfTrustArbProfit pFast pSlow (fun t => pSlow t - pFast t) T =
        ∑ t ∈ Finset.range T, (pSlow t - pFast t) ^ 2 ∧
    0 ≤ selfTrustArbProfit pFast pSlow (fun t => pSlow t - pFast t) T ∧
    brierLossSum pFast y T =
        brierLossSum pSlow y T + ∑ t ∈ Finset.range T, (pSlow t - pFast t) ^ 2 := by
  have harb : selfTrustArbProfit pFast pSlow (fun t => pSlow t - pFast t) T =
      ∑ t ∈ Finset.range T, (pSlow t - pFast t) ^ 2 := by
    unfold selfTrustArbProfit
    exact Finset.sum_congr rfl fun t _ => by ring
  refine ⟨harb, ?_, ?_⟩
  · rw [harb]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  · rw [brierLossSum_decomp pFast pSlow y T, hunbiased, mul_zero, add_zero]

end SelfTrustDrift

/-! ## §2 Bid-Ask Minimax Co-Training & Exact Spread-Regularization Phase Transition -/

section BidAskMinimaxPhaseTransition

/-- Single-claim Bid-Ask trader payoff for position `q` against quote `(b, a)` when the realized
outcome is `w`: `q * (w - a)` if buying (`0 ≤ q`), `q * (w - b)` if selling (`q < 0`). -/
def bidAskPayoff (b a w q : ℚ) : ℚ :=
  if 0 ≤ q then q * (w - a) else q * (w - b)

/-- Direct bridge between `bidAskPayoff` and `Imprecise.bidAskTerm`. -/
@[simp]
theorem bidAskPayoff_eq_bidAskTerm {Φ World : Type*} (M : BidAskMarket Φ ℚ)
    (eval : World → Φ → ℚ) (w : World) (n : ℕ) (φ : Φ) (q : ℚ) :
    bidAskPayoff (M.bid n φ) (M.ask n φ) (eval w φ) q = bidAskTerm M eval w n φ q := rfl

/-- Worst-case bounded trader arbitrage over all `q ∈ [-1, 1]` and all plausible outcomes
`w ∈ [L, U]` against Bid-Ask quote `(b, a)`. -/
def worstArb (L U b a : ℚ) : ℚ :=
  max (max (U - a) 0) (max (b - L) 0)

theorem worstArb_nonneg (L U b a : ℚ) : 0 ≤ worstArb L U b a :=
  le_trans (le_max_right (U - a) 0) (le_max_left _ _)

theorem worstArb_eq_zero_of_encloses {L U b a : ℚ} (hb : b ≤ L) (ha : U ≤ a) :
    worstArb L U b a = 0 := by
  unfold worstArb
  rw [max_eq_right (by linarith : U - a ≤ 0), max_eq_right (by linarith : b - L ≤ 0), max_self]

/-- **Exact Supremum Characterization (`worstArb_eq_sup`)**:
For every credal interval `[L, U]` (`L ≤ U`) and every Bid-Ask quote `(b, a)` (`b ≤ a`):
1. Every bounded trader `(q, w)` with `|q| ≤ 1` and `w ∈ [L, U]` earns at most `worstArb L U b a`.
2. This bound is **exact and attained** by an explicit extremal trader `(q*, w*)` with
   `|q*| ≤ 1` and `w* ∈ [L, U]`. -/
theorem worstArb_eq_sup {L U b a : ℚ} (hLU : L ≤ U) (_hba : b ≤ a) :
    (∀ w q : ℚ, L ≤ w → w ≤ U → |q| ≤ 1 → bidAskPayoff b a w q ≤ worstArb L U b a) ∧
    (∃ wStar qStar : ℚ, L ≤ wStar ∧ wStar ≤ U ∧ |qStar| ≤ 1 ∧
      bidAskPayoff b a wStar qStar = worstArb L U b a) := by
  constructor
  · intro w q hLw hwU hq
    have hq_bounds := abs_le.mp hq
    unfold bidAskPayoff worstArb
    split_ifs with hq0
    · have h1 : w - a ≤ max (U - a) 0 := le_trans (by linarith) (le_max_left _ _)
      have h2 : q * (w - a) ≤ q * max (U - a) 0 := mul_le_mul_of_nonneg_left h1 hq0
      have h3 : q * max (U - a) 0 ≤ 1 * max (U - a) 0 :=
        mul_le_mul_of_nonneg_right hq_bounds.2 (le_max_right _ _)
      exact le_trans (le_trans h2 (by simpa using h3)) (le_max_left _ _)
    · have hnq0 : 0 ≤ -q := by linarith
      have hnq1 : -q ≤ 1 := by linarith [hq_bounds.1]
      have h1 : b - w ≤ max (b - L) 0 := le_trans (by linarith) (le_max_left _ _)
      have h2 : (-q) * (b - w) ≤ (-q) * max (b - L) 0 := mul_le_mul_of_nonneg_left h1 hnq0
      have h3 : (-q) * max (b - L) 0 ≤ 1 * max (b - L) 0 :=
        mul_le_mul_of_nonneg_right hnq1 (le_max_right _ _)
      have heq : q * (w - b) = (-q) * (b - w) := by ring
      rw [heq]
      exact le_trans (le_trans h2 (by simpa using h3)) (le_max_right _ _)
  · rcases le_total (max (b - L) 0) (max (U - a) 0) with hle | hge
    · have hw_eq : worstArb L U b a = max (U - a) 0 := max_eq_left hle
      by_cases hUa : 0 ≤ U - a
      · refine ⟨U, 1, hLU, le_rfl, by norm_num, ?_⟩
        rw [hw_eq, max_eq_left hUa]
        unfold bidAskPayoff
        simp
      · refine ⟨U, 0, hLU, le_rfl, by norm_num, ?_⟩
        rw [hw_eq, max_eq_right (not_le.mp hUa).le]
        unfold bidAskPayoff
        simp
    · have hw_eq : worstArb L U b a = max (b - L) 0 := max_eq_right hge
      by_cases hbL : 0 ≤ b - L
      · refine ⟨L, -1, le_rfl, hLU, by norm_num, ?_⟩
        rw [hw_eq, max_eq_left hbL]
        unfold bidAskPayoff
        have hneg : ¬ (0 : ℚ) ≤ -1 := by norm_num
        simp only [hneg, ↓reduceIte]; ring
      · refine ⟨L, 0, le_rfl, hLU, by norm_num, ?_⟩
        rw [hw_eq, max_eq_right (not_le.mp hbL).le]
        unfold bidAskPayoff
        simp

/-- **Regularized Bid-Ask Minimax Co-Training Objective (`coTrainObj`)**:
Worst-case trader arbitrage plus spread-shrinkage penalty `lam * (a - b)`. -/
def coTrainObj (L U lam b a : ℚ) : ℚ :=
  worstArb L U b a + lam * (a - b)

/-- Exact continuous minimax optimal value `min lam (1 / 2) * (U - L)` across all regimes. -/
def coTrainOptVal (L U lam : ℚ) : ℚ :=
  min lam (1 / 2) * (U - L)

/-- Fundamental slack decomposition for any Bid-Ask quote `(b, a)`:
`(a - b) + max (U - a) 0 + max (b - L) 0 ≥ U - L` and `max dU dL ≥ (dU + dL) / 2`. -/
theorem coTrainObj_fundamental_decomp (L U lam b a : ℚ) :
    let dU := max (U - a) 0
    let dL := max (b - L) 0
    U - L ≤ (a - b) + (dU + dL) ∧
    (dU + dL) / 2 ≤ worstArb L U b a ∧
    coTrainObj L U lam b a = worstArb L U b a + lam * (a - b) := by
  intro dU dL
  refine ⟨?_, ?_, rfl⟩
  · have h1 : U - a ≤ dU := le_max_left _ _
    have h2 : b - L ≤ dL := le_max_left _ _
    linarith
  · have h1 : dU ≤ worstArb L U b a := le_max_left _ _
    have h2 : dL ≤ worstArb L U b a := le_max_right _ _
    linarith

/-- Universal lower bound across all regimes (`0 < lam`): every Bid-Ask quote `(b, a)` with
`b ≤ a` satisfies `coTrainOptVal L U lam ≤ coTrainObj L U lam b a`. -/
theorem coTrainOptVal_le_coTrainObj {L U lam b a : ℚ} (hlam : 0 < lam) (hba : b ≤ a) :
    coTrainOptVal L U lam ≤ coTrainObj L U lam b a := by
  have hd := coTrainObj_fundamental_decomp L U lam b a
  dsimp only at hd
  set dU := max (U - a) 0
  set dL := max (b - L) 0
  have hdU : 0 ≤ dU := le_max_right _ _
  have hdL : 0 ≤ dL := le_max_right _ _
  unfold coTrainOptVal
  rcases le_total lam (1 / 2) with hle | hge
  · rw [min_eq_left hle]
    have h1 : lam * (dU + dL) ≤ (dU + dL) / 2 := by nlinarith
    have h2 : lam * (U - L) ≤ lam * ((a - b) + (dU + dL)) :=
      mul_le_mul_of_nonneg_left hd.1 hlam.le
    linarith [hd.2.1, hd.2.2]
  · rw [min_eq_right hge]
    have h1 : (1 / 2 : ℚ) * (a - b) ≤ lam * (a - b) :=
      mul_le_mul_of_nonneg_right hge (sub_nonneg.mpr hba)
    linarith [hd.1, hd.2.1, hd.2.2]

/-- Value of `coTrainObj` at the Walley credal envelope `(L, U)`. -/
theorem coTrainObj_at_envelope (L U lam : ℚ) :
    coTrainObj L U lam L U = lam * (U - L) := by
  unfold coTrainObj
  rw [worstArb_eq_zero_of_encloses le_rfl le_rfl, zero_add]

/-- Value of `coTrainObj` at the sharp midpoint `m = (L + U) / 2`. -/
theorem coTrainObj_at_midpoint {L U : ℚ} (hLU : L ≤ U) (lam : ℚ) :
    let m := (L + U) / 2
    worstArb L U m m = (U - L) / 2 ∧
    coTrainObj L U lam m m = (U - L) / 2 := by
  intro m
  have h1 : U - m = (U - L) / 2 := by dsimp [m]; ring
  have h2 : m - L = (U - L) / 2 := by dsimp [m]; ring
  have hnn : 0 ≤ (U - L) / 2 := by linarith
  have hw : worstArb L U m m = (U - L) / 2 := by
    unfold worstArb
    rw [h1, h2, max_eq_left hnn, max_self]
  refine ⟨hw, ?_⟩
  unfold coTrainObj
  rw [hw, sub_self, mul_zero, add_zero]

/-- **Regime A (`0 < lam < 1 / 2`, Knightian / Ambiguity-Preserving Exact Uniqueness)**:
The **EXACT UNIQUE MINIMIZER** of `coTrainObj L U lam` over all `b ≤ a` is the Walley credal
envelope `(L, U)` with value `lam * (U - L)` and zero arbitrage (`worstArb = 0`)! -/
theorem coTrainObj_regimeA_unique_minimizer {L U lam : ℚ}
    (hlam0 : 0 < lam) (hlam_lt : lam < 1 / 2) :
    worstArb L U L U = 0 ∧
    coTrainObj L U lam L U = lam * (U - L) ∧
    (∀ b a : ℚ, b ≤ a → coTrainObj L U lam L U ≤ coTrainObj L U lam b a) ∧
    (∀ b a : ℚ, b ≤ a → (b, a) ≠ (L, U) →
      coTrainObj L U lam L U < coTrainObj L U lam b a) := by
  refine ⟨worstArb_eq_zero_of_encloses le_rfl le_rfl, coTrainObj_at_envelope L U lam, ?_, ?_⟩
  · intro b a hba
    rw [coTrainObj_at_envelope]
    have h := coTrainOptVal_le_coTrainObj (L := L) (U := U) hlam0 hba
    unfold coTrainOptVal at h
    rw [min_eq_left hlam_lt.le] at h
    exact h
  · intro b a _ hne
    rw [coTrainObj_at_envelope]
    have hd := coTrainObj_fundamental_decomp L U lam b a
    dsimp only at hd
    set dU := max (U - a) 0
    set dL := max (b - L) 0
    have hdU : 0 ≤ dU := le_max_right _ _
    have hdL : 0 ≤ dL := le_max_right _ _
    by_cases hsum : 0 < dU + dL
    · have hgap : 0 < (1 / 2 - lam) * (dU + dL) := mul_pos (by linarith) hsum
      have h1 : lam * (U - L) ≤ lam * ((a - b) + (dU + dL)) :=
        mul_le_mul_of_nonneg_left hd.1 hlam0.le
      linarith [hd.2.1, hd.2.2]
    · have hsum0 : dU + dL = 0 := le_antisymm (not_lt.mp hsum) (add_nonneg hdU hdL)
      have hdU0 : dU = 0 := by linarith
      have hdL0 : dL = 0 := by linarith
      have hUa : U ≤ a := by
        have : U - a ≤ 0 := by rw [← hdU0]; exact le_max_left _ _
        linarith
      have hbL : b ≤ L := by
        have : b - L ≤ 0 := by rw [← hdL0]; exact le_max_left _ _
        linarith
      have hstrict : U - L < a - b := by
        by_contra hle
        have hb_eq : b = L := by linarith
        have ha_eq : a = U := by linarith
        exact hne (Prod.ext hb_eq ha_eq)
      have hw0 : worstArb L U b a = 0 := worstArb_eq_zero_of_encloses hbL hUa
      unfold coTrainObj
      rw [hw0, zero_add]
      exact mul_lt_mul_of_pos_left hstrict hlam0

/-- **Regime B (`1 / 2 < lam`, Over-Regularized Sharp-Collapse Exact Uniqueness)**:
The **EXACT UNIQUE MINIMIZER** of `coTrainObj L U lam` over all `b ≤ a` is the sharp midpoint
`((L + U) / 2, (L + U) / 2)` with value `(U - L) / 2`, leaving arbitrage `(U - L) / 2`! -/
theorem coTrainObj_regimeB_unique_minimizer {L U lam : ℚ}
    (hLU : L ≤ U) (hlam_gt : 1 / 2 < lam) :
    let m := (L + U) / 2
    worstArb L U m m = (U - L) / 2 ∧
    coTrainObj L U lam m m = (U - L) / 2 ∧
    (∀ b a : ℚ, b ≤ a → coTrainObj L U lam m m ≤ coTrainObj L U lam b a) ∧
    (∀ b a : ℚ, b ≤ a → (b, a) ≠ (m, m) →
      coTrainObj L U lam m m < coTrainObj L U lam b a) := by
  intro m
  have hm := coTrainObj_at_midpoint hLU lam
  refine ⟨hm.1, hm.2, ?_, ?_⟩
  · intro b a hba
    rw [hm.2]
    have h := coTrainOptVal_le_coTrainObj (L := L) (U := U) (by linarith : 0 < lam) hba
    unfold coTrainOptVal at h
    rw [min_eq_right hlam_gt.le] at h
    linarith
  · intro b a hba hne
    rw [hm.2]
    have hd := coTrainObj_fundamental_decomp L U lam b a
    dsimp only at hd
    by_cases hsp : 0 < a - b
    · have hgap : 0 < (lam - 1 / 2) * (a - b) := mul_pos (by linarith) hsp
      linarith [hd.1, hd.2.1, hd.2.2]
    · have hab_eq : b = a := by linarith
      subst hab_eq
      have hbm : b ≠ m := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hbm with hlt | hgt
      · have h1 : (U - L) / 2 < U - b := by dsimp [m] at hlt; linarith
        have h2 : U - b ≤ worstArb L U b b :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        unfold coTrainObj
        rw [sub_self, mul_zero, add_zero]
        linarith
      · have h1 : (U - L) / 2 < b - L := by dsimp [m] at hgt; linarith
        have h2 : b - L ≤ worstArb L U b b :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        unfold coTrainObj
        rw [sub_self, mul_zero, add_zero]
        linarith

/-- **Critical Threshold (`lam = 1 / 2`) Exact Characterization**:
At `lam = 1 / 2`, a Bid-Ask quote `(b, a)` (`b ≤ a`) achieves the optimal objective `(U - L) / 2`
**IF AND ONLY IF** it is a symmetric sub-interval `[m - r, m + r]` (`0 ≤ r ≤ (U - L) / 2`)
around the midpoint `m = (L + U) / 2`! -/
theorem coTrainObj_critical_iff {L U b a : ℚ} (hba : b ≤ a) :
    let m := (L + U) / 2
    coTrainObj L U (1 / 2) b a = (U - L) / 2 ↔
      ∃ r : ℚ, 0 ≤ r ∧ r ≤ (U - L) / 2 ∧ b = m - r ∧ a = m + r := by
  intro m
  constructor
  · intro heq
    have hd := coTrainObj_fundamental_decomp L U (1 / 2) b a
    dsimp only at hd
    set dU := max (U - a) 0
    set dL := max (b - L) 0
    have hdU_le : dU ≤ worstArb L U b a := le_max_left _ _
    have hdL_le : dL ≤ worstArb L U b a := le_max_right _ _
    have hUa_le : U - a ≤ dU := le_max_left _ _
    have hbL_le : b - L ≤ dL := le_max_left _ _
    have hdU_nn : 0 ≤ dU := le_max_right _ _
    have hdL_nn : 0 ≤ dL := le_max_right _ _
    have hsum_eq : (a - b) + (dU + dL) = U - L := by linarith [hd.1, hd.2.1, hd.2.2]
    have hmax_eq : worstArb L U b a = (dU + dL) / 2 := by linarith [hd.1, hd.2.1, hd.2.2]
    have hd_eq : dU = dL := by linarith
    refine ⟨(a - b) / 2, by linarith, by linarith, ?_, ?_⟩
    · by_cases hd0 : dU = 0
      · have hdL0 : dL = 0 := by linarith
        have hUa : U ≤ a := by linarith
        have hbL : b ≤ L := by linarith
        dsimp [m]; linarith
      · have hdU_pos : 0 < dU := lt_of_le_of_ne hdU_nn (Ne.symm hd0)
        have hdL_pos : 0 < dL := by linarith
        have h1 : dU = U - a := by
          dsimp only [dU] at hdU_pos ⊢
          rcases le_total (U - a) 0 with hle | hge
          · rw [max_eq_right hle] at hdU_pos; exact absurd hdU_pos (lt_irrefl 0)
          · exact max_eq_left hge
        have h2 : dL = b - L := by
          dsimp only [dL] at hdL_pos ⊢
          rcases le_total (b - L) 0 with hle | hge
          · rw [max_eq_right hle] at hdL_pos; exact absurd hdL_pos (lt_irrefl 0)
          · exact max_eq_left hge
        dsimp [m]; linarith
    · by_cases hd0 : dU = 0
      · have hdL0 : dL = 0 := by linarith
        have hUa : U ≤ a := by linarith
        have hbL : b ≤ L := by linarith
        dsimp [m]; linarith
      · have hdU_pos : 0 < dU := lt_of_le_of_ne hdU_nn (Ne.symm hd0)
        have hdL_pos : 0 < dL := by linarith
        have h1 : dU = U - a := by
          dsimp only [dU] at hdU_pos ⊢
          rcases le_total (U - a) 0 with hle | hge
          · rw [max_eq_right hle] at hdU_pos; exact absurd hdU_pos (lt_irrefl 0)
          · exact max_eq_left hge
        have h2 : dL = b - L := by
          dsimp only [dL] at hdL_pos ⊢
          rcases le_total (b - L) 0 with hle | hge
          · rw [max_eq_right hle] at hdL_pos; exact absurd hdL_pos (lt_irrefl 0)
          · exact max_eq_left hge
        dsimp [m]; linarith
  · rintro ⟨r, hr0, hrU, rfl, rfl⟩
    unfold coTrainObj worstArb
    have h1 : U - (m + r) = (U - L) / 2 - r := by dsimp [m]; ring
    have h2 : (m - r) - L = (U - L) / 2 - r := by dsimp [m]; ring
    have hnn : 0 ≤ (U - L) / 2 - r := by linarith
    rw [h1, h2, max_eq_left hnn, max_self]
    ring

/-- **FLAGSHIP EXACT EQUILIBRIUM PHASE-TRANSITION THEOREM (`coTrainObj_phase_transition`)**:
For any valid credal interval `[L, U]` (`ValidInterval L U`, representing the unresolved truth
range of a claim under current deductive knowledge `PC(D_n)`):
1. **Regime A (`0 < lam < 1 / 2`, Knightian / Ambiguity-Preserving)**:
   - `(L, U)` is valid, achieves **zero arbitrage** (`worstArb = 0`) and objective `lam * (U - L)`,
     and **strictly beats every other quote `(b, a) ≠ (L, U)`**!
   - On settled claims (`L = U`), this collapses to the exact sharp truth `(L, L)` (`a* - b* = 0`);
     on unresolved claims (`L < U`), it preserves the exact nontrivial Knightian spread `[L, U]`.
2. **Regime B (`1 / 2 < lam`, Over-Regularized Sharp Collapse)**:
   - The sharp midpoint `(m, m)` (`m = (L + U) / 2`) is valid, achieves objective `(U - L) / 2`,
     and **strictly beats every other quote `(b, a) ≠ (m, m)`** — destroying the Knightian spread
     and leaving arbitrage `(U - L) / 2` (strictly positive whenever `L < U`)!
3. **Critical Threshold (`lam = 1 / 2`)**:
   - Every symmetric sub-interval `[m - r, m + r]` (`0 ≤ r ≤ (U - L) / 2`) is valid and achieves
     the exact optimal objective `(U - L) / 2`, and these are the **only** minimizers! -/
theorem coTrainObj_phase_transition {L U : ℚ} (hLU : ValidInterval L U) :
    let m := (L + U) / 2
    -- 1. Regime A (`0 < lam < 1/2`): unique minimizer is `(L, U)` with ZERO arbitrage
    (∀ lam : ℚ, 0 < lam → lam < 1 / 2 →
      ValidInterval L U ∧ worstArb L U L U = 0 ∧ coTrainObj L U lam L U = lam * (U - L) ∧
      ∀ b a : ℚ, ValidInterval b a → (b, a) ≠ (L, U) →
        coTrainObj L U lam L U < coTrainObj L U lam b a) ∧
    -- 2. Regime B (`1/2 < lam`): unique minimizer is sharp midpoint `(m, m)`
    (∀ lam : ℚ, 1 / 2 < lam →
      ValidInterval m m ∧ worstArb L U m m = (U - L) / 2 ∧ coTrainObj L U lam m m = (U - L) / 2 ∧
      ∀ b a : ℚ, ValidInterval b a → (b, a) ≠ (m, m) →
        coTrainObj L U lam m m < coTrainObj L U lam b a) ∧
    -- 3. Critical threshold (`lam = 1/2`): exact symmetric-interval continuum `[m - r, m + r]`
    ((∀ b a : ℚ, ValidInterval b a → (U - L) / 2 ≤ coTrainObj L U (1 / 2) b a) ∧
     (∀ r : ℚ, 0 ≤ r → r ≤ (U - L) / 2 →
       ValidInterval (m - r) (m + r) ∧ coTrainObj L U (1 / 2) (m - r) (m + r) = (U - L) / 2) ∧
     (∀ b a : ℚ, ValidInterval b a →
       (coTrainObj L U (1 / 2) b a = (U - L) / 2 ↔
         ∃ r : ℚ, 0 ≤ r ∧ r ≤ (U - L) / 2 ∧ b = m - r ∧ a = m + r))) := by
  intro m
  rcases hLU with ⟨hL0, hLU_le, hU1⟩
  have hm_val : ValidInterval m m := ⟨by dsimp [m]; linarith, le_rfl, by dsimp [m]; linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam0 hlam_lt
    have hA := coTrainObj_regimeA_unique_minimizer (L := L) (U := U) hlam0 hlam_lt
    exact ⟨⟨hL0, hLU_le, hU1⟩, hA.1, hA.2.1, fun b a hba hne => hA.2.2.2 b a hba.2.1 hne⟩
  · intro lam hlam_gt
    have hB := coTrainObj_regimeB_unique_minimizer hLU_le hlam_gt
    exact ⟨hm_val, hB.1, hB.2.1, fun b a hba hne => hB.2.2.2 b a hba.2.1 hne⟩
  · intro b a hba
    have h := coTrainOptVal_le_coTrainObj (L := L) (U := U) (by norm_num : (0 : ℚ) < 1 / 2) hba.2.1
    unfold coTrainOptVal at h
    rw [min_self] at h
    linarith
  · intro r hr0 hrU
    have hval : ValidInterval (m - r) (m + r) :=
      ⟨by dsimp [m]; linarith, by linarith, by dsimp [m]; linarith⟩
    refine ⟨hval, (coTrainObj_critical_iff hval.2.1).mpr ⟨r, hr0, hrU, rfl, rfl⟩⟩
  · intro b a hba
    exact coTrainObj_critical_iff hba.2.1

/-- **Quantitative Stability in Regime A (`0 < lam < 1 / 2`)**:
Any `δ`-suboptimal Bid-Ask quote `(b, a)` (`coTrainObj L U lam b a ≤ lam * (U - L) + δ`)
tracks the exact Walley credal envelope `(L, U)` linearly in `δ`:
`worstArb L U b a ≤ δ / (1 / 2 - lam)`, `|b - L| ≤ δ / lam + δ / (1 / 2 - lam)`, and
`|a - U| ≤ δ / lam + δ / (1 / 2 - lam)`! -/
theorem coTrainObj_subopt_knightian_bounds {L U lam b a δ : ℚ}
    (hlam0 : 0 < lam) (hlam_lt : lam < 1 / 2)
    (hsub : coTrainObj L U lam b a ≤ lam * (U - L) + δ) :
    worstArb L U b a ≤ δ / (1 / 2 - lam) ∧
    |b - L| ≤ δ / lam + δ / (1 / 2 - lam) ∧
    |a - U| ≤ δ / lam + δ / (1 / 2 - lam) := by
  have hgap_pos : 0 < 1 / 2 - lam := by linarith
  have hd := coTrainObj_fundamental_decomp L U lam b a
  dsimp only at hd
  set dU := max (U - a) 0
  set dL := max (b - L) 0
  have hdU : 0 ≤ dU := le_max_right _ _
  have hdL : 0 ≤ dL := le_max_right _ _
  have hsum_le : (1 / 2 - lam) * (dU + dL) ≤ δ := by
    have h1 : lam * (U - L) ≤ lam * ((a - b) + (dU + dL)) :=
      mul_le_mul_of_nonneg_left hd.1 hlam0.le
    linarith [hd.2.1, hd.2.2]
  have hdSum_div : dU + dL ≤ δ / (1 / 2 - lam) := (le_div_iff₀' hgap_pos).mpr hsum_le
  have hwa_le : worstArb L U b a ≤ dU + dL :=
    max_le (by linarith) (by linarith)
  have hwa_div : worstArb L U b a ≤ δ / (1 / 2 - lam) := le_trans hwa_le hdSum_div
  have hsp_le : (a - b) - (U - L) ≤ δ / lam := by
    have hw_nn : 0 ≤ worstArb L U b a := worstArb_nonneg L U b a
    have h1 : lam * ((a - b) - (U - L)) ≤ δ := by
      unfold coTrainObj at hsub; linarith
    exact (le_div_iff₀' hlam0).mpr h1
  have hbL_le : b - L ≤ dL := le_max_left _ _
  have hUa_le : U - a ≤ dU := le_max_left _ _
  refine ⟨hwa_div, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · -- `-(δ / lam + δ / (1/2 - lam)) ≤ b - L`, i.e., `L - b ≤ δ / lam + δ / (1/2 - lam)`
      linarith
    · -- `b - L ≤ δ / lam + δ / (1/2 - lam)`
      have hδ_nn : 0 ≤ δ := by nlinarith
      have hdiv_nn : 0 ≤ δ / lam := div_nonneg hδ_nn hlam0.le
      linarith
  · rw [abs_le]
    constructor
    · -- `-(δ / lam + δ / (1/2 - lam)) ≤ a - U`, i.e., `U - a ≤ δ / lam + δ / (1/2 - lam)`
      have hδ_nn : 0 ≤ δ := by nlinarith
      have hdiv_nn : 0 ≤ δ / lam := div_nonneg hδ_nn hlam0.le
      linarith
    · -- `a - U ≤ δ / lam + δ / (1/2 - lam)`
      linarith

/-- **Quantitative Spread-Collapse Bound in Regime B (`1 / 2 < lam`)**:
Any `δ`-suboptimal Bid-Ask quote `(b, a)` (`coTrainObj L U lam b a ≤ (U - L) / 2 + δ`) has
collapsed spread `0 ≤ a - b ≤ δ / (lam - 1 / 2)`! -/
theorem coTrainObj_subopt_collapse_spread_bound {L U lam b a δ : ℚ}
    (hlam_gt : 1 / 2 < lam) (hba : b ≤ a)
    (hsub : coTrainObj L U lam b a ≤ (U - L) / 2 + δ) :
    0 ≤ a - b ∧ a - b ≤ δ / (lam - 1 / 2) := by
  have hgap_pos : 0 < lam - 1 / 2 := by linarith
  have hd := coTrainObj_fundamental_decomp L U lam b a
  dsimp only at hd
  refine ⟨sub_nonneg.mpr hba, (le_div_iff₀' hgap_pos).mpr ?_⟩
  linarith [hd.1, hd.2.1, hd.2.2]

end BidAskMinimaxPhaseTransition

/-! ## §3 Computable `ℚ`-Exact Minimax Co-Training Loop (`coTrainMWU`) -/

section ComputableCoTrainMWU

/-- Valid discrete Bid-Ask grid interval at step size `1 / (G + 1)`:
pairs `(i, j) : Fin (G + 2) × Fin (G + 2)` with `i ≤ j`, representing `[i / (G + 1), j / (G + 1)]`.
Nonempty and finite for every `G : ℕ`! -/
abbrev GridInterval (G : ℕ) :=
  { p : Fin (G + 2) × Fin (G + 2) // p.1.val ≤ p.2.val }

instance instNonemptyGridInterval (G : ℕ) : Nonempty (GridInterval G) :=
  ⟨⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩), le_rfl⟩⟩

/-- Bid endpoint `i / (G + 1)` of a grid interval. -/
def gridBid {G : ℕ} (g : GridInterval G) : ℚ :=
  (g.1.1.val : ℚ) / ((G : ℚ) + 1)

/-- Ask endpoint `j / (G + 1)` of a grid interval. -/
def gridAsk {G : ℕ} (g : GridInterval G) : ℚ :=
  (g.1.2.val : ℚ) / ((G : ℚ) + 1)

theorem gridInterval_valid {G : ℕ} (g : GridInterval G) :
    ValidInterval (gridBid g) (gridAsk g) := by
  have hden : (0 : ℚ) < (G : ℚ) + 1 := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr g.2) hden.le, ?_⟩
  unfold gridAsk
  rw [div_le_one hden]
  have hlt : g.1.2.val ≤ G + 1 := Nat.le_of_lt_succ g.1.2.isLt
  exact_mod_cast hlt

/-- Computable binary-log upper bound on `Fintype.card (GridInterval G)`. -/
def gridLogBound (G : ℕ) : ℕ :=
  Nat.log 2 ((G + 2) * (G + 2)) + 1

theorem card_gridInterval_le_two_pow (G : ℕ) :
    Fintype.card (GridInterval G) ≤ 2 ^ gridLogBound G := by
  have h1 : Fintype.card (GridInterval G) ≤ Fintype.card (Fin (G + 2) × Fin (G + 2)) :=
    Fintype.card_subtype_le _
  have h2 : Fintype.card (Fin (G + 2) × Fin (G + 2)) = (G + 2) * (G + 2) := by
    simp [Fintype.card_prod]
  have h3 : (G + 2) * (G + 2) < 2 ^ gridLogBound G :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((G + 2) * (G + 2))
  omega

/-- Finite bank of 3 extremal adversarial traders realizing `worstArb L U b a` identically:
* `buyAtU`: buy `+1` share in world `U` (payoff `U - a`)
* `sellAtL`: sell `-1` share in world `L` (payoff `b - L`)
* `hold`: take `0` shares in world `L` (payoff `0`) -/
inductive CoTrainTrader where
  | buyAtU
  | sellAtL
  | hold
  deriving DecidableEq, Repr

instance instFintypeCoTrainTrader : Fintype CoTrainTrader where
  elems := {.buyAtU, .sellAtL, .hold}
  complete x := by cases x <;> simp

instance instNonemptyCoTrainTrader : Nonempty CoTrainTrader :=
  ⟨.hold⟩

theorem card_coTrainTrader_le_four : Fintype.card CoTrainTrader ≤ 2 ^ 2 := by
  decide

/-- Trader position `q ∈ {-1, 0, +1}`. -/
def traderPos : CoTrainTrader → ℚ
  | .buyAtU => 1
  | .sellAtL => -1
  | .hold => 0

/-- Adversarial plausible outcome `w ∈ {L, U}` chosen by trader `j`. -/
def traderWorld (L U : ℚ) : CoTrainTrader → ℚ
  | .buyAtU => U
  | .sellAtL => L
  | .hold => L

theorem traderPos_abs_le_one (j : CoTrainTrader) : |traderPos j| ≤ 1 := by
  cases j <;> simp [traderPos]

theorem traderWorld_mem {L U : ℚ} (hLU : L ≤ U) (j : CoTrainTrader) :
    L ≤ traderWorld L U j ∧ traderWorld L U j ≤ U := by
  cases j <;> exact ⟨by first | exact hLU | exact le_rfl, by first | exact le_rfl | exact hLU⟩

/-- Co-training zero-sum payoff matrix `u j g` (Player 1 = Trader maximizes, Player 2 = Bid-Ask
Predictor minimizes): `bidAskPayoff (gridBid g) (gridAsk g) w_j q_j + lam * (ask - bid)`. -/
def coTrainPayoff (L U lam : ℚ) {G : ℕ} (j : CoTrainTrader) (g : GridInterval G) : ℚ :=
  bidAskPayoff (gridBid g) (gridAsk g) (traderWorld L U j) (traderPos j) +
    lam * (gridAsk g - gridBid g)

/-- Exact formula for `coTrainPayoff` on each of the 3 traders. -/
theorem coTrainPayoff_cases (L U lam : ℚ) {G : ℕ} (g : GridInterval G) :
    coTrainPayoff L U lam .buyAtU g = (U - gridAsk g) + lam * (gridAsk g - gridBid g) ∧
    coTrainPayoff L U lam .sellAtL g = (gridBid g - L) + lam * (gridAsk g - gridBid g) ∧
    coTrainPayoff L U lam .hold g = lam * (gridAsk g - gridBid g) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold coTrainPayoff bidAskPayoff traderWorld traderPos
    have h1 : (0 : ℚ) ≤ 1 := zero_le_one
    simp only [h1, ↓reduceIte]; ring
  · unfold coTrainPayoff bidAskPayoff traderWorld traderPos
    have hneg : ¬ (0 : ℚ) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte]; ring
  · unfold coTrainPayoff bidAskPayoff traderWorld traderPos
    simp

/-- Every trader `j` satisfies `coTrainPayoff L U lam j g ≤ coTrainObj L U lam b a`. -/
theorem coTrainPayoff_le_coTrainObj {L U lam : ℚ} (hLU : L ≤ U) {G : ℕ}
    (j : CoTrainTrader) (g : GridInterval G) :
    coTrainPayoff L U lam j g ≤ coTrainObj L U lam (gridBid g) (gridAsk g) := by
  unfold coTrainPayoff coTrainObj
  have hsup := (worstArb_eq_sup hLU (gridInterval_valid g).2.1).1
    (traderWorld L U j) (traderPos j) (traderWorld_mem hLU j).1 (traderWorld_mem hLU j).2
    (traderPos_abs_le_one j)
  linarith

/-- Point-mass mixed strategy placing probability `1` on a single action `a`. -/
def pointDist {α : Type*} [DecidableEq α] (a : α) : α → ℚ :=
  fun x => if x = a then 1 else 0

theorem pointDist_isMixed {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    IsMixed (pointDist a) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold pointDist; split_ifs <;> norm_num
  · unfold pointDist; simp

theorem eu₁_pointDist_left {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (u : A → B → ℚ) (a : A) (σ₂ : B → ℚ) :
    eu₁ (zeroSumGame u) (pointDist a) σ₂ = ∑ b : B, σ₂ b * u a b := by
  unfold eu₁ eu₁Pure zeroSumGame pointDist
  simp

theorem eu₁_pointDist_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (u : A → B → ℚ) (σ₁ : A → ℚ) (b : B) :
    eu₁ (zeroSumGame u) σ₁ (pointDist b) = ∑ a : A, σ₁ a * u a b := by
  unfold eu₁ eu₁Pure zeroSumGame pointDist
  simp

/-- Expected Bid-Ask quote `(b̄, ā) = (∑ g, σ g * gridBid g, ∑ g, σ g * gridAsk g)` extracted
from a mixed grid strategy `σ : GridInterval G → ℚ`. -/
def avgGridQuote {G : ℕ} (σ : GridInterval G → ℚ) : ℚ × ℚ :=
  (∑ g : GridInterval G, σ g * gridBid g, ∑ g : GridInterval G, σ g * gridAsk g)

theorem avgGridQuote_valid {G : ℕ} {σ : GridInterval G → ℚ} (hσ : IsMixed σ) :
    ValidInterval (avgGridQuote σ).1 (avgGridQuote σ).2 := by
  unfold avgGridQuote
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun g _ =>
      mul_nonneg (hσ.1 g) (gridInterval_valid g).1
  · exact Finset.sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left (gridInterval_valid g).2.1 (hσ.1 g)
  · calc ∑ g : GridInterval G, σ g * gridAsk g
        ≤ ∑ g : GridInterval G, σ g * 1 :=
          Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_left (gridInterval_valid g).2.2 (hσ.1 g)
      _ = 1 := by simp [hσ.2]

/-- **Exact Affine Collapse**: Because `coTrainPayoff` is affine in `(b, a)` for each fixed
trader `j`, a mixed grid strategy `σ` earns the EXACT same payoff against every trader `j`
as its single deterministic averaged Bid-Ask quote `avgGridQuote σ`! -/
theorem eu₁_coTrain_eq_avgGridQuote (L U lam : ℚ) {G : ℕ}
    {σ : GridInterval G → ℚ} (hσ : IsMixed σ) (j : CoTrainTrader) :
    eu₁ (zeroSumGame (coTrainPayoff L U lam (G := G))) (pointDist j) σ =
      bidAskPayoff (avgGridQuote σ).1 (avgGridQuote σ).2 (traderWorld L U j) (traderPos j) +
        lam * ((avgGridQuote σ).2 - (avgGridQuote σ).1) := by
  rw [eu₁_pointDist_left]
  cases j
  · have hcases : ∀ g : GridInterval G,
        coTrainPayoff L U lam .buyAtU g = (U - gridAsk g) + lam * (gridAsk g - gridBid g) :=
      fun g => (coTrainPayoff_cases L U lam g).1
    simp_rw [hcases]
    unfold bidAskPayoff traderWorld traderPos avgGridQuote
    have h1 : (0 : ℚ) ≤ 1 := zero_le_one
    simp only [h1, ↓reduceIte, one_mul]
    have hexp :
        ∑ g : GridInterval G, σ g * ((U - gridAsk g) + lam * (gridAsk g - gridBid g)) =
        (∑ g : GridInterval G, σ g) * U - (∑ g : GridInterval G, σ g * gridAsk g) +
          lam * ((∑ g : GridInterval G, σ g * gridAsk g) -
            (∑ g : GridInterval G, σ g * gridBid g)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hexp, hσ.2, one_mul]
  · have hcases : ∀ g : GridInterval G,
        coTrainPayoff L U lam .sellAtL g = (gridBid g - L) + lam * (gridAsk g - gridBid g) :=
      fun g => (coTrainPayoff_cases L U lam g).2.1
    simp_rw [hcases]
    unfold bidAskPayoff traderWorld traderPos avgGridQuote
    have hneg : ¬ (0 : ℚ) ≤ -1 := by norm_num
    simp only [hneg, ↓reduceIte]
    have hexp :
        ∑ g : GridInterval G, σ g * ((gridBid g - L) + lam * (gridAsk g - gridBid g)) =
        (∑ g : GridInterval G, σ g * gridBid g) - (∑ g : GridInterval G, σ g) * L +
          lam * ((∑ g : GridInterval G, σ g * gridAsk g) -
            (∑ g : GridInterval G, σ g * gridBid g)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hexp, hσ.2, one_mul]; ring
  · have hcases : ∀ g : GridInterval G,
        coTrainPayoff L U lam .hold g = lam * (gridAsk g - gridBid g) :=
      fun g => (coTrainPayoff_cases L U lam g).2.2
    simp_rw [hcases]
    unfold bidAskPayoff traderWorld traderPos avgGridQuote
    simp only [le_refl, ↓reduceIte, zero_mul, zero_add]
    have hexp :
        ∑ g : GridInterval G, σ g * (lam * (gridAsk g - gridBid g)) =
        lam * ((∑ g : GridInterval G, σ g * gridAsk g) -
          (∑ g : GridInterval G, σ g * gridBid g)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    exact hexp

/-- **Exact Grid Discretization Bound (`exists_gridInterval_approx_opt`)**:
For EVERY valid credal interval `[L, U]`, EVERY `lam > 0`, and EVERY grid resolution `G : ℕ`,
there exists a discrete grid interval `g* : GridInterval G` whose objective is within
`1 / (G + 1)` of the exact continuous optimum `coTrainOptVal L U lam`! -/
theorem exists_gridInterval_approx_opt {L U lam : ℚ}
    (hLU : ValidInterval L U) (hlam : 0 < lam) (G : ℕ) :
    ∃ gStar : GridInterval G,
      coTrainObj L U lam (gridBid gStar) (gridAsk gStar) ≤
        coTrainOptVal L U lam + 1 / ((G : ℚ) + 1) := by
  rcases hLU with ⟨hL0, hLU_le, hU1⟩
  have hN_pos : (0 : ℚ) < (G : ℚ) + 1 := by positivity
  have hN_ne : (G : ℚ) + 1 ≠ 0 := ne_of_gt hN_pos
  rcases le_total lam (1 / 2) with hle | hge
  · -- Regime `0 < lam ≤ 1 / 2`: snap `L` down to `⌊L*(G+1)⌋₊` and `U` up to `⌈U*(G+1)⌉₊`!
    let kb : ℕ := ⌊L * ((G : ℚ) + 1)⌋₊
    let ka : ℕ := ⌈U * ((G : ℚ) + 1)⌉₊
    have hL_nn : 0 ≤ L * ((G : ℚ) + 1) := mul_nonneg hL0 hN_pos.le
    have hU_nn : 0 ≤ U * ((G : ℚ) + 1) := mul_nonneg (le_trans hL0 hLU_le) hN_pos.le
    have hkb_le_L : (kb : ℚ) ≤ L * ((G : ℚ) + 1) := Nat.floor_le hL_nn
    have hL_lt_kb : L * ((G : ℚ) + 1) < (kb : ℚ) + 1 := Nat.lt_floor_add_one _
    have hU_le_ka : U * ((G : ℚ) + 1) ≤ (ka : ℚ) := Nat.le_ceil _
    have hka_lt_U : (ka : ℚ) < U * ((G : ℚ) + 1) + 1 := Nat.ceil_lt_add_one hU_nn
    have hkb_le_ka : kb ≤ ka := by
      have hq : (kb : ℚ) ≤ (ka : ℚ) := by
        have : L * ((G : ℚ) + 1) ≤ U * ((G : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right hLU_le hN_pos.le
        linarith
      exact_mod_cast hq
    have hka_le_N : ka ≤ G + 1 := by
      refine Nat.ceil_le.mpr ?_
      have : U * ((G : ℚ) + 1) ≤ 1 * ((G : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right hU1 hN_pos.le
      push_cast; linarith
    have hkb_lt : kb < G + 2 := by omega
    have hka_lt : ka < G + 2 := by omega
    let gStar : GridInterval G := ⟨(⟨kb, hkb_lt⟩, ⟨ka, hka_lt⟩), hkb_le_ka⟩
    refine ⟨gStar, ?_⟩
    have hb_le : gridBid gStar ≤ L := by
      unfold gridBid
      exact (div_le_iff₀ hN_pos).mpr hkb_le_L
    have ha_ge : U ≤ gridAsk gStar := by
      unfold gridAsk
      exact (le_div_iff₀ hN_pos).mpr hU_le_ka
    have hwa0 : worstArb L U (gridBid gStar) (gridAsk gStar) = 0 :=
      worstArb_eq_zero_of_encloses hb_le ha_ge
    have hdiff_le : gridAsk gStar - gridBid gStar ≤ (U - L) + 2 / ((G : ℚ) + 1) := by
      unfold gridAsk gridBid
      have hnum : (ka : ℚ) - (kb : ℚ) ≤ (U - L) * ((G : ℚ) + 1) + 2 := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum hN_pos.le
      have hrew1 : ((ka : ℚ) - (kb : ℚ)) / ((G : ℚ) + 1) =
          (ka : ℚ) / ((G : ℚ) + 1) - (kb : ℚ) / ((G : ℚ) + 1) := sub_div _ _ _
      have hrew2 : ((U - L) * ((G : ℚ) + 1) + 2) / ((G : ℚ) + 1) =
          (U - L) + 2 / ((G : ℚ) + 1) := by field_simp [hN_ne]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hlam.le
    have h2lam : lam * (2 / ((G : ℚ) + 1)) ≤ 1 / ((G : ℚ) + 1) := by
      have : lam * 2 ≤ 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right this hN_pos.le
      linarith [show lam * (2 / ((G : ℚ) + 1)) = (lam * 2) / ((G : ℚ) + 1) by ring]
    unfold coTrainObj coTrainOptVal
    rw [hwa0, zero_add, min_eq_left hle]
    linarith
  · -- Regime `1 / 2 ≤ lam`: snap sharp midpoint `m = (L + U) / 2` to `⌊m*(G+1)⌋₊ / (G+1)`!
    let m : ℚ := (L + U) / 2
    have hm0 : 0 ≤ m := by dsimp [m]; linarith
    have hm1 : m ≤ 1 := by dsimp [m]; linarith
    let km : ℕ := ⌊m * ((G : ℚ) + 1)⌋₊
    have hm_nn : 0 ≤ m * ((G : ℚ) + 1) := mul_nonneg hm0 hN_pos.le
    have hkm_le_m : (km : ℚ) ≤ m * ((G : ℚ) + 1) := Nat.floor_le hm_nn
    have hm_lt_km : m * ((G : ℚ) + 1) < (km : ℚ) + 1 := Nat.lt_floor_add_one _
    have hkm_le_N : km ≤ G + 1 := by
      have hq : (km : ℚ) ≤ ((G + 1 : ℕ) : ℚ) := by
        have : m * ((G : ℚ) + 1) ≤ 1 * ((G : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right hm1 hN_pos.le
        push_cast; linarith
      exact_mod_cast hq
    have hkm_lt : km < G + 2 := by omega
    let gStar : GridInterval G := ⟨(⟨km, hkm_lt⟩, ⟨km, hkm_lt⟩), le_rfl⟩
    refine ⟨gStar, ?_⟩
    have hmg_eq : gridBid gStar = gridAsk gStar := rfl
    have hmg_le_m : gridBid gStar ≤ m := (div_le_iff₀ hN_pos).mpr hkm_le_m
    have hm_sub_mg : m - gridBid gStar ≤ 1 / ((G : ℚ) + 1) := by
      unfold gridBid
      have h1 : m * ((G : ℚ) + 1) - (km : ℚ) ≤ 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right h1 hN_pos.le
      have hrew : (m * ((G : ℚ) + 1) - (km : ℚ)) / ((G : ℚ) + 1) =
          m - (km : ℚ) / ((G : ℚ) + 1) := by field_simp [hN_ne]
      linarith
    have hUa : U - gridAsk gStar ≤ (U - L) / 2 + 1 / ((G : ℚ) + 1) := by
      rw [← hmg_eq]; dsimp [m] at hm_sub_mg; linarith
    have hbL : gridBid gStar - L ≤ (U - L) / 2 + 1 / ((G : ℚ) + 1) := by
      have hinv_nn : 0 ≤ 1 / ((G : ℚ) + 1) := div_nonneg zero_le_one hN_pos.le
      dsimp [m] at hmg_le_m; linarith
    have hrhs_nn : 0 ≤ (U - L) / 2 + 1 / ((G : ℚ) + 1) := by
      have hinv_nn : 0 ≤ 1 / ((G : ℚ) + 1) := div_nonneg zero_le_one hN_pos.le
      linarith
    have hwa : worstArb L U (gridBid gStar) (gridAsk gStar) ≤
        (U - L) / 2 + 1 / ((G : ℚ) + 1) :=
      max_le (max_le hUa hrhs_nn) (max_le hbL hrhs_nn)
    unfold coTrainObj coTrainOptVal
    have hsp : gridAsk gStar - gridBid gStar = 0 := by rw [hmg_eq, sub_self]
    rw [hsp, mul_zero, add_zero, min_eq_right hge]
    linarith

/-- Generic reduction: ANY `α`-minimax saddle point `(τ, σ)` of the discrete Bid-Ask vs. Trader
game extracts a valid deterministic Bid-Ask interval `avgGridQuote σ` within
`2 * α + 1 / (G + 1)` of the exact continuous minimax optimum `coTrainOptVal L U lam`! -/
theorem coTrainSaddle_bounds {L U lam α : ℚ} {G : ℕ}
    (hLU : ValidInterval L U) (hlam : 0 < lam)
    {τ : CoTrainTrader → ℚ} {σ : GridInterval G → ℚ}
    (hτ : IsMixed τ) (hσ : IsMixed σ)
    (hbr1 : ∀ τ' : CoTrainTrader → ℚ, IsMixed τ' →
      eu₁ (zeroSumGame (coTrainPayoff L U lam (G := G))) τ' σ ≤
        eu₁ (zeroSumGame (coTrainPayoff L U lam (G := G))) τ σ + α)
    (hbr2 : ∀ σ' : GridInterval G → ℚ, IsMixed σ' →
      eu₁ (zeroSumGame (coTrainPayoff L U lam (G := G))) τ σ - α ≤
        eu₁ (zeroSumGame (coTrainPayoff L U lam (G := G))) τ σ') :
    let ba := avgGridQuote σ
    ValidInterval ba.1 ba.2 ∧
    coTrainOptVal L U lam ≤ coTrainObj L U lam ba.1 ba.2 ∧
    coTrainObj L U lam ba.1 ba.2 ≤ coTrainOptVal L U lam + 2 * α + 1 / ((G : ℚ) + 1) := by
  intro ba
  set game := zeroSumGame (coTrainPayoff L U lam (G := G))
  have hba_val : ValidInterval ba.1 ba.2 := avgGridQuote_valid hσ
  have hlow : coTrainOptVal L U lam ≤ coTrainObj L U lam ba.1 ba.2 :=
    coTrainOptVal_le_coTrainObj hlam hba_val.2.1
  have hobj_le_val : coTrainObj L U lam ba.1 ba.2 ≤ eu₁ game τ σ + α := by
    have hbuy : (U - ba.2) + lam * (ba.2 - ba.1) ≤ eu₁ game τ σ + α := by
      have h1 := hbr1 (pointDist CoTrainTrader.buyAtU) (pointDist_isMixed CoTrainTrader.buyAtU)
      rw [eu₁_coTrain_eq_avgGridQuote L U lam hσ CoTrainTrader.buyAtU] at h1
      unfold bidAskPayoff traderWorld traderPos at h1
      have hpos1 : (0 : ℚ) ≤ 1 := zero_le_one
      simp only [hpos1, ↓reduceIte, one_mul] at h1
      exact h1
    have hsell : (ba.1 - L) + lam * (ba.2 - ba.1) ≤ eu₁ game τ σ + α := by
      have h1 := hbr1 (pointDist CoTrainTrader.sellAtL) (pointDist_isMixed CoTrainTrader.sellAtL)
      rw [eu₁_coTrain_eq_avgGridQuote L U lam hσ CoTrainTrader.sellAtL] at h1
      unfold bidAskPayoff traderWorld traderPos at h1
      have hneg : ¬ (0 : ℚ) ≤ -1 := by norm_num
      simp only [hneg, ↓reduceIte] at h1
      linarith
    have hhold : lam * (ba.2 - ba.1) ≤ eu₁ game τ σ + α := by
      have h1 := hbr1 (pointDist CoTrainTrader.hold) (pointDist_isMixed CoTrainTrader.hold)
      rw [eu₁_coTrain_eq_avgGridQuote L U lam hσ CoTrainTrader.hold] at h1
      unfold bidAskPayoff traderWorld traderPos at h1
      simp only [le_refl, ↓reduceIte, zero_mul, zero_add] at h1
      exact h1
    unfold coTrainObj worstArb
    have hwa : max (max (U - ba.2) 0) (max (ba.1 - L) 0) ≤
        eu₁ game τ σ + α - lam * (ba.2 - ba.1) :=
      max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    linarith
  obtain ⟨gStar, hgStar⟩ := exists_gridInterval_approx_opt hLU hlam G
  have hval_le_opt : eu₁ game τ σ - α ≤ coTrainOptVal L U lam + 1 / ((G : ℚ) + 1) := by
    have h1 := hbr2 (pointDist gStar) (pointDist_isMixed gStar)
    rw [eu₁_pointDist_right] at h1
    have h2 : ∑ j : CoTrainTrader, τ j * coTrainPayoff L U lam j gStar ≤
        coTrainObj L U lam (gridBid gStar) (gridAsk gStar) := by
      calc ∑ j : CoTrainTrader, τ j * coTrainPayoff L U lam j gStar
          ≤ ∑ j : CoTrainTrader, τ j * coTrainObj L U lam (gridBid gStar) (gridAsk gStar) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (coTrainPayoff_le_coTrainObj hLU.2.1 j gStar) (hτ.1 j)
        _ = (∑ j : CoTrainTrader, τ j) * coTrainObj L U lam (gridBid gStar) (gridAsk gStar) :=
            (Finset.sum_mul _ _ _).symm
        _ = coTrainObj L U lam (gridBid gStar) (gridAsk gStar) := by rw [hτ.2, one_mul]
    linarith
  exact ⟨hba_val, hlow, by linarith⟩

/-- **100% Computable `ℚ`-Exact Minimax Co-Training Loop (`coTrainMWU`)**:
Runs log-free MWU self-play (`StochasticGames.mwuSolveZeroSum`, built directly on
`Online.mwuWeights` and `Online.mwu_additive_regret_bound`) on the zero-sum game between
the 3-action adversarial trader bank `CoTrainTrader` and the discrete Bid-Ask grid
`GridInterval G` with accuracy `ε / 2`. Zero `Classical.choose`, zero `ℝ`! -/
def coTrainMWU (L U lam : ℚ) (G : ℕ) (ε : ℚ) :
    (CoTrainTrader → ℚ) × (GridInterval G → ℚ) :=
  mwuSolveZeroSum (zeroSumGame (coTrainPayoff L U lam (G := G))) (ε / 2) 2 (gridLogBound G)

/-- Deterministic rational Bid-Ask interval `(b_MWU, a_MWU)` extracted from `coTrainMWU`
via exact affine expectation collapse. -/
def coTrainMWUQuote (L U lam : ℚ) (G : ℕ) (ε : ℚ) : ℚ × ℚ :=
  avgGridQuote (coTrainMWU L U lam G ε).2

/-- **FLAGSHIP CONVERGENCE THEOREM FOR COMPUTABLE MINIMAX CO-TRAINING
(`coTrainMWU_converges_to_eps_saddle_rat`)**:
For **EVERY** valid credal interval `[L, U]`, **EVERY** spread regularizer `lam > 0`, **EVERY**
grid resolution `G : ℕ`, and **EVERY** target tolerance `ε > 0`, the computable `ℚ`-exact MWU
co-training loop `coTrainMWU L U lam G ε` returns `(τ, σ)` and deterministic Bid-Ask quote
`(b, a) = coTrainMWUQuote L U lam G ε` satisfying:
1. `(τ, σ)` is an `(ε / 2)`-minimax saddle point of the discrete Bid-Ask vs. Trader zero-sum game.
2. `(b, a)` is a valid Bid-Ask interval (`0 ≤ b ≤ a ≤ 1`).
3. Its regularized Bid-Ask objective is sandwiched within `ε + 1 / (G + 1)` of the exact
   continuous minimax optimum `coTrainOptVal L U lam = min lam (1 / 2) * (U - L)`:
   `coTrainOptVal L U lam ≤ coTrainObj L U lam b a ≤ coTrainOptVal L U lam + ε + 1 / (G + 1)`!
4. Whenever `1 ≤ G`, this also satisfies the `ε + 1 / G` bound:
   `coTrainObj L U lam b a ≤ coTrainOptVal L U lam + ε + 1 / G`! -/
theorem coTrainMWU_converges_to_eps_saddle_rat {L U lam ε : ℚ}
    (hLU : ValidInterval L U) (hlam : 0 < lam) (hε : 0 < ε) (G : ℕ) :
    let game := zeroSumGame (coTrainPayoff L U lam (G := G))
    let p := coTrainMWU L U lam G ε
    let ba := coTrainMWUQuote L U lam G ε
    IsMixed p.1 ∧ IsMixed p.2 ∧
    (∀ τ' : CoTrainTrader → ℚ, IsMixed τ' → eu₁ game τ' p.2 ≤ eu₁ game p.1 p.2 + ε / 2) ∧
    (∀ σ' : GridInterval G → ℚ, IsMixed σ' → eu₁ game p.1 p.2 - ε / 2 ≤ eu₁ game p.1 σ') ∧
    ValidInterval ba.1 ba.2 ∧
    coTrainOptVal L U lam ≤ coTrainObj L U lam ba.1 ba.2 ∧
    coTrainObj L U lam ba.1 ba.2 ≤ coTrainOptVal L U lam + ε + 1 / ((G : ℚ) + 1) ∧
    (1 ≤ G → coTrainObj L U lam ba.1 ba.2 ≤ coTrainOptVal L U lam + ε + 1 / (G : ℚ)) := by
  intro game p ba
  have hε2 : 0 < ε / 2 := by positivity
  have hsad := mwuSolveZeroSum_is_eps_saddle (coTrainPayoff L U lam (G := G)) hε2
    card_coTrainTrader_le_four (card_gridInterval_le_two_pow G)
  rcases hsad with ⟨hτ_mix, hσ_mix, hbr1, hbr2⟩
  have hbounds := coTrainSaddle_bounds hLU hlam hτ_mix hσ_mix hbr1 hbr2
  have h2eps : 2 * (ε / 2) = ε := by ring
  have hupper : coTrainObj L U lam ba.1 ba.2 ≤ coTrainOptVal L U lam + ε + 1 / ((G : ℚ) + 1) := by
    have h := hbounds.2.2
    rw [h2eps] at h
    exact h
  refine ⟨hτ_mix, hσ_mix, hbr1, hbr2, hbounds.1, hbounds.2.1, hupper, fun hG1 => ?_⟩
  have hGpos : (0 : ℚ) < (G : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hG1
  have hinv : 1 / ((G : ℚ) + 1) ≤ 1 / (G : ℚ) :=
    div_le_div_of_nonneg_left zero_le_one hGpos (by linarith)
  linarith

/-- **Regime-A Corollary (`coTrainMWU_recovers_walley_envelope`)**:
When `0 < lam < 1 / 2`, `coTrainMWUQuote L U lam G ε` explicitly converges to the exact
Walley credal envelope `(L, U)` with `O(ε + 1 / (G + 1))` arbitrage and endpoint error! -/
theorem coTrainMWU_recovers_walley_envelope {L U lam ε : ℚ}
    (hLU : ValidInterval L U) (hlam0 : 0 < lam) (hlam_lt : lam < 1 / 2) (hε : 0 < ε) (G : ℕ) :
    let ba := coTrainMWUQuote L U lam G ε
    let δ := ε + 1 / ((G : ℚ) + 1)
    ValidInterval ba.1 ba.2 ∧
    worstArb L U ba.1 ba.2 ≤ δ / (1 / 2 - lam) ∧
    |ba.1 - L| ≤ δ / lam + δ / (1 / 2 - lam) ∧
    |ba.2 - U| ≤ δ / lam + δ / (1 / 2 - lam) := by
  intro ba δ
  have hconv := coTrainMWU_converges_to_eps_saddle_rat hLU hlam0 hε G
  have hsub : coTrainObj L U lam ba.1 ba.2 ≤ lam * (U - L) + δ := by
    have h := hconv.2.2.2.2.2.2.1
    unfold coTrainOptVal at h
    rw [min_eq_left hlam_lt.le] at h
    dsimp only [δ]; linarith
  have hstab := coTrainObj_subopt_knightian_bounds hlam0 hlam_lt hsub
  exact ⟨hconv.2.2.2.2.1, hstab.1, hstab.2.1, hstab.2.2⟩

/-- **Regime-B Corollary (`coTrainMWU_collapses_spread_above_half`)**:
When `1 / 2 < lam`, `coTrainMWUQuote L U lam G ε` collapses its Bid-Ask spread to
`≤ (ε + 1 / (G + 1)) / (lam - 1 / 2)`! -/
theorem coTrainMWU_collapses_spread_above_half {L U lam ε : ℚ}
    (hLU : ValidInterval L U) (hlam_gt : 1 / 2 < lam) (hε : 0 < ε) (G : ℕ) :
    let ba := coTrainMWUQuote L U lam G ε
    ValidInterval ba.1 ba.2 ∧
    ba.2 - ba.1 ≤ (ε + 1 / ((G : ℚ) + 1)) / (lam - 1 / 2) := by
  intro ba
  have hlam0 : 0 < lam := by linarith
  have hconv := coTrainMWU_converges_to_eps_saddle_rat hLU hlam0 hε G
  have hsub : coTrainObj L U lam ba.1 ba.2 ≤ (U - L) / 2 + (ε + 1 / ((G : ℚ) + 1)) := by
    have h := hconv.2.2.2.2.2.2.1
    unfold coTrainOptVal at h
    rw [min_eq_right hlam_gt.le] at h
    linarith
  have hcol := coTrainObj_subopt_collapse_spread_bound hlam_gt hconv.2.2.2.2.1.2.1 hsub
  exact ⟨hconv.2.2.2.2.1, hcol.2⟩

end ComputableCoTrainMWU

/-! ## §4 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- Concrete inconsistent Modus Ponens prices `(pA = 4/5, pImp = 9/10, pB = 3/10)` violating
`pA + pImp - 1 > pB` (`7/10 > 3/10`, gap `2/5`). -/
def benchMPPrices : MPClaim → ℚ
  | .A => 4 / 5
  | .imp => 9 / 10
  | .B => 3 / 10

/-- **Kernel-Verified Benchmark 1 (`bench_modusPonens_dutchBook`)**:
The inconsistent prices `(4/5, 9/10, 3/10)` are exploited by the label-free portfolio `(-1, -1, +1)`
for exact profits `(2/5, 7/5, 2/5, 2/5)` — earning guaranteed profit `≥ 2/5 > 0` across ALL 4
consistent Boolean worlds simultaneously without any ground-truth labels! -/
theorem bench_modusPonens_dutchBook :
    execProfit benchMPPrices mpEval mpDutchBookOrders (false, false) = 2 / 5 ∧
    execProfit benchMPPrices mpEval mpDutchBookOrders (false, true) = 7 / 5 ∧
    execProfit benchMPPrices mpEval mpDutchBookOrders (true, false) = 2 / 5 ∧
    execProfit benchMPPrices mpEval mpDutchBookOrders (true, true) = 2 / 5 ∧
    ∀ w : Bool × Bool, (2 / 5 : ℚ) ≤ execProfit benchMPPrices mpEval mpDutchBookOrders w := by
  refine ⟨by norm_num [execProfit, benchMPPrices, mpEval, mpDutchBookOrders],
    by norm_num [execProfit, benchMPPrices, mpEval, mpDutchBookOrders],
    by norm_num [execProfit, benchMPPrices, mpEval, mpDutchBookOrders],
    by norm_num [execProfit, benchMPPrices, mpEval, mpDutchBookOrders], ?_⟩
  intro w
  have hviol : benchMPPrices .B < benchMPPrices .A + benchMPPrices .imp - 1 := by
    norm_num [benchMPPrices]
  have h := (modusPonens_dutchBook_exec benchMPPrices hviol w).2
  norm_num [benchMPPrices] at h
  exact h

/-- **Kernel-Verified Benchmark 2 (`bench_coTrain_phase_transition`)**:
On the unresolved credal interval `[L, U] = [1/4, 3/4]` (midpoint `1/2`, width `1/2`):
* At `lam = 1/4 < 1/2` (Knightian regime): the Walley envelope `(1/4, 3/4)` achieves `1/8`
  (zero arbitrage), strictly beating midpoint `(1/2, 1/2)` at `1/4` (`1/8 < 1/4`), and uniquely
  minimizing `coTrainObj` over all valid intervals!
* At `lam = 3/4 > 1/2` (sharp-collapse regime): midpoint `(1/2, 1/2)` achieves `1/4`
  (arbitrage `1/4`), strictly beating `(1/4, 3/4)` at `3/8` (`1/4 < 3/8`), and uniquely
  minimizing `coTrainObj` over all valid intervals!
* At critical `lam = 1/2`: `(1/4, 3/4)`, `(3/8, 5/8)`, and `(1/2, 1/2)` all tie at `1/4`! -/
theorem bench_coTrain_phase_transition :
    -- Regime A (`lam = 1/4 < 1/2`)
    coTrainObj (1 / 4) (3 / 4) (1 / 4) (1 / 4) (3 / 4) = 1 / 8 ∧
    coTrainObj (1 / 4) (3 / 4) (1 / 4) (1 / 2) (1 / 2) = 1 / 4 ∧
    coTrainObj (1 / 4) (3 / 4) (1 / 4) (1 / 4) (3 / 4) <
      coTrainObj (1 / 4) (3 / 4) (1 / 4) (1 / 2) (1 / 2) ∧
    (∀ b a : ℚ, ValidInterval b a → (b, a) ≠ (1 / 4, 3 / 4) →
      1 / 8 < coTrainObj (1 / 4) (3 / 4) (1 / 4) b a) ∧
    -- Regime B (`lam = 3/4 > 1/2`)
    coTrainObj (1 / 4) (3 / 4) (3 / 4) (1 / 2) (1 / 2) = 1 / 4 ∧
    coTrainObj (1 / 4) (3 / 4) (3 / 4) (1 / 4) (3 / 4) = 3 / 8 ∧
    coTrainObj (1 / 4) (3 / 4) (3 / 4) (1 / 2) (1 / 2) <
      coTrainObj (1 / 4) (3 / 4) (3 / 4) (1 / 4) (3 / 4) ∧
    (∀ b a : ℚ, ValidInterval b a → (b, a) ≠ (1 / 2, 1 / 2) →
      1 / 4 < coTrainObj (1 / 4) (3 / 4) (3 / 4) b a) ∧
    -- Critical (`lam = 1/2`)
    coTrainObj (1 / 4) (3 / 4) (1 / 2) (1 / 4) (3 / 4) = 1 / 4 ∧
    coTrainObj (1 / 4) (3 / 4) (1 / 2) (3 / 8) (5 / 8) = 1 / 4 ∧
    coTrainObj (1 / 4) (3 / 4) (1 / 2) (1 / 2) (1 / 2) = 1 / 4 := by
  have hLU : ValidInterval (1 / 4) (3 / 4) := by unfold ValidInterval; norm_num
  have hpt := coTrainObj_phase_transition hLU
  have hA := hpt.1 (1 / 4) (by norm_num) (by norm_num)
  have hB := hpt.2.1 (3 / 4) (by norm_num)
  refine ⟨by norm_num [coTrainObj, worstArb],
    by norm_num [coTrainObj, worstArb],
    by norm_num [coTrainObj, worstArb], ?_,
    by norm_num [coTrainObj, worstArb],
    by norm_num [coTrainObj, worstArb],
    by norm_num [coTrainObj, worstArb], ?_,
    by norm_num [coTrainObj, worstArb],
    by norm_num [coTrainObj, worstArb],
    by norm_num [coTrainObj, worstArb]⟩
  · intro b a hba hne
    have hlt := hA.2.2.2 b a hba hne
    norm_num [coTrainObj, worstArb] at hlt
    exact hlt
  · intro b a hba hne
    have hne' : (b, a) ≠ (((1 / 4 : ℚ) + 3 / 4) / 2, ((1 / 4 : ℚ) + 3 / 4) / 2) := by
      convert hne using 1; norm_num
    have hlt := hB.2.2.2 b a hba hne'
    norm_num [coTrainObj, worstArb] at hlt
    exact hlt

/-- **Kernel-Verified Benchmark 3 (`bench_selfTrust_brier_distillation`)**:
Concrete 2-round fast-vs-slow trajectory (`pFast = [1/4, 1/4]`, `pSlow = [1/2, 1/2]`,
`y = [1, 0]`): `pSlow` is unbiased along the drift direction (`0`), label-free self-trust
arbitrage equals `1/8`, fast Brier loss is `5/8`, slow Brier loss is `1/2`, and
`5/8 = 1/2 + 1/8` identically! -/
theorem bench_selfTrust_brier_distillation :
    let pFast : ℕ → ℚ := fun _ => 1 / 4
    let pSlow : ℕ → ℚ := fun _ => 1 / 2
    let y : ℕ → ℚ := fun t => if t = 0 then 1 else 0
    selfTrustArbProfit pFast pSlow (fun t => pSlow t - pFast t) 2 = 1 / 8 ∧
    brierLossSum pFast y 2 = 5 / 8 ∧
    brierLossSum pSlow y 2 = 1 / 2 ∧
    brierLossSum pFast y 2 =
      brierLossSum pSlow y 2 + selfTrustArbProfit pFast pSlow (fun t => pSlow t - pFast t) 2 := by
  intro pFast pSlow y
  have hunb : ∑ t ∈ Finset.range 2, (pSlow t - pFast t) * (y t - pSlow t) = 0 := by
    norm_num [Finset.sum_range_succ, pFast, pSlow, y]
  have hid := selfTrust_brier_distillation_identity pFast pSlow y 2 hunb
  refine ⟨by norm_num [selfTrustArbProfit, Finset.sum_range_succ, pFast, pSlow],
    by norm_num [brierLossSum, Finset.sum_range_succ, pFast, y],
    by norm_num [brierLossSum, Finset.sum_range_succ, pSlow, y], ?_⟩
  linarith [hid.1, hid.2.2]

end Benchmarks

end Rati.LogicalInduction.CoTrainedLIA
