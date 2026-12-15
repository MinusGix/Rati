/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.AdaptiveBanditOmniprediction

/-!
# Performative / Reflexive Defensive Omniprediction & Constructive Stability (`ℚ`)

This module develops **100% `ℝ`-free, `log`-free, `exp`-free, `Real.sqrt`-free** performative
(reflexive) online multicalibration, performative omniprediction, and constructive performative
stability purely over `ℚ` — resolving self-fulfilling prophecies, Liar oscillation, and Goodhart
retraining spirals:

## Architecture & Main Results

1. **§1 Naive Follow-the-Leader / Greedy ERM Failure Under Performative Feedback**:
   * Defines the canonical anti-inductive performative environment `antiInductiveMap p := 1 - p`
     (predicting high causes low outcomes; predicting low causes high outcomes), the naive greedy
     performative ERM forecaster `greedyPerfPred`, and canonical 0-1 classification loss
     `zeroOneLoss` with Bayes best response `zeroOneBR`.
   * Proves **`greedy_erm_fails_performative_linear_regret`**: on `antiInductiveMap`, greedy
     performative ERM oscillates `0, 1, 0, 1, ...`, suffering:
     - Exact linear total calibration error `∑_{t < T} |Y(p_t) - p_t| = T`,
     - Exact zero aggregate signed error on even horizons (`∑_{t < 2k} (Y(p_t) - p_t) = 0`)
       masking exact linear bin-conditioned calibration errors `⌈T / 2⌉` at bin `0` and
       `-⌊T / 2⌋` at bin `1`,
     - Exact linear decision regret `T / 2` on `zeroOneLoss` and exact linear Brier regret `T`
       against the performative equilibrium `p* = 1 / 2`!

2. **§2 Performative Defensive Multicalibration (Deterministic & Stochastic `1 - δ` Over `ℚ`)**:
   * Instantiates the tent-kernel defensive forecaster (`perfMultiCalState`,
     `perfMultiCalForecast`) on arbitrary `[0, 1]`-valued performative environments
     `Y : ℕ → ℚ → ℚ` (with **ZERO** Lipschitz assumption on `Y`!) and group indicators
     `g : ι → ℕ → ℚ`, where the round-`t` outcome fed back is `y_t := Y t (p_t)`.
   * Proves **`performative_defensive_multicalibration_rat`**: sharp `m`-independent squared
     multicalibration potential bound `≤ (2 + |ι|) * T` and per-group `L1` calibration bound
     `≤ ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`.
   * Models stochastic binary performative feedback `b_t ~ Bernoulli(Y t h_t (p_t(h_t)))` via
     `perfPathProb` (where the predictor only observes realized binary outcomes `h_t`!) and proves
     exact martingale `L²` orthogonality (`perfStoch_martingale_mean_zero`,
     `perfStoch_vec_martingale_second_moment_le`) + single scalar Markov inequality to obtain
     **`performative_stoch_multical_high_prob_rat`**: with probability `≥ 1 - δ` (zero
     union-bound blowup in `m` or `|ι|`!), simultaneously BOTH realized binary multicalibration
     error and latent performative-mean multicalibration error satisfy
     `L² ≤ (4 * (1 + |ι|) * T) / δ` and per-group
     `L1 ≤ ratCeilSqrt ((m + 2) * ((4 * (1 + |ι|) * T) / δ))`.

3. **§3 Flagship Performative Omniprediction & Constructive Performative Stability**:
   * **`performative_omniprediction_rat`**: simultaneously for EVERY performative environment `Y`
     (zero Lipschitz assumption!), EVERY finite action set `A`, EVERY `[0, L]`-bounded loss `ℓ`,
     EVERY grid Bayes rule `br`, EVERY group `i : ι`, EVERY comparator action `a : A`, and EVERY
     represented hypothesis `hyp : ℕ → A`, tent-randomized Bayes post-processing achieves
     `≤ (2 * L / (m + 1)) * T + 2 * L * |A| * ratCeilSqrt ((m + 2) * (2 + |ι|) * T)` (and the
     sharper `2 * L * ratCeilSqrt (...)` bound for fixed subgroup actions!), plus the vanishing
     average regret corollary **`performative_eps_omnipredictor_rat`** and stochastic `1 - δ`
     omniprediction **`performative_stoch_omniprediction_high_prob_rat`**.
   * **`performative_fixed_point_exists_rat`**: constructive `ℚ`-exact 1D bisection equilibrium
     `perfFixedPoint Y N` for ANY `K`-Lipschitz `[0, 1] → [0, 1]` performative map `Y`, proving
     `|Y(p*) - p*| ≤ (K + 1) / 2^N` and explicit computable `ε`-performative equilibrium
     `perfFixedPointFor Y K ε` with ZERO `ℝ` and ZERO non-constructive Brouwer!
   * **`performative_stable_no_goodhart_spiral`** & **`constructive_performative_stability_rat`**:
     at any `ε`-performative equilibrium `p*`, for EVERY `[0, L]`-bounded loss `ℓ` and EVERY
     retraining candidate action `a`, the Bayes decision `a*` at `p*` satisfies
     `affLoss ℓ a* (Y p*) ≤ affLoss ℓ a (Y p*) + 2 * L * ε` — stopping Goodhart retraining spirals!

4. **§4 Kernel-Verified Concrete Rational Benchmark (`bench_performative_liar_vs_defensive`)**:
   * End-to-end kernel verification on `antiInductiveMap p = 1 - p` contrasting greedy ERM
     oscillation (`0, 1, 0, 1`), performative defensive multicalibration & omniprediction bounds,
     1-step bisection convergence to `p* = 1 / 2`, and zero Goodhart retraining gap for every loss.
-/

namespace Rati.LogicalInduction.PerformativeOmniprediction

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.Online Rati.LogicalInduction.OnlineCalibration
  Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
  Rati.LogicalInduction.BanditDefensiveLI Rati.LogicalInduction.ContextualBanditLI
  Rati.LogicalInduction.BanditOmniprediction Rati.LogicalInduction.AdaptiveBanditOmniprediction

/-! ## §1 Naive Follow-the-Leader / Greedy ERM Failure Under Performative Feedback -/

section GreedyPerformativeFailure

/-- Canonical anti-inductive performative environment: predicting `p ∈ [0, 1]` induces outcome
`1 - p` (predict high → outcome is low; predict low → outcome is high). -/
def antiInductiveMap (p : ℚ) : ℚ :=
  1 - p

theorem antiInductiveMap_in_unit {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ antiInductiveMap p ∧ antiInductiveMap p ≤ 1 := by
  unfold antiInductiveMap
  constructor <;> linarith

theorem antiInductiveMap_lip : IsLipschitzOnUnit antiInductiveMap 1 := by
  intro x y _ _ _ _
  unfold antiInductiveMap
  have h : (1 - x) - (1 - y) = -(x - y) := by ring
  rw [h, abs_neg, one_mul]

theorem antiInductiveMap_fixed_point : antiInductiveMap (1 / 2) = 1 / 2 := by
  norm_num [antiInductiveMap]

/-- Naive greedy performative ERM / threshold-response predictor: starts at `0`, and after
observing performative outcome `Y(p_t)` predicts `1` if `Y(p_t) > p_t` and `0` otherwise. -/
def greedyPerfPred (Y : ℚ → ℚ) : ℕ → ℚ
  | 0 => 0
  | t + 1 =>
    let p := greedyPerfPred Y t
    if p < Y p then 1 else 0

/-- Canonical binary 0-1 classification loss `ℓ(a, b) = 0` if `a = b`, else `1`. -/
def zeroOneLoss (a b : Bool) : ℚ :=
  if a = b then 0 else 1

/-- Canonical threshold Bayes best response for `zeroOneLoss`: predicts `true` iff `1 / 2 ≤ p`. -/
def zeroOneBR (p : ℚ) : Bool :=
  decide (1 / 2 ≤ p)

theorem zeroOneLoss_bounds (a b : Bool) :
    0 ≤ zeroOneLoss a b ∧ zeroOneLoss a b ≤ 1 := by
  cases a <;> cases b <;> norm_num [zeroOneLoss]

theorem zeroOneBR_isBayesAct (p : ℚ) : IsBayesAct zeroOneLoss p (zeroOneBR p) := by
  intro a
  unfold zeroOneBR affLoss zeroOneLoss
  by_cases hp : (1 / 2 : ℚ) ≤ p
  · simp only [hp, decide_true]
    cases a
    · simp; linarith
    · simp
  · simp only [hp, decide_false]
    cases a
    · simp
    · simp; linarith

/-- Exact period-2 oscillation of greedy performative ERM on `antiInductiveMap`:
`0, 1, 0, 1, ...`. -/
theorem greedyPerfPred_antiInductive (t : ℕ) :
    greedyPerfPred antiInductiveMap t = if t % 2 = 0 then 0 else 1 := by
  induction t with
  | zero => simp [greedyPerfPred]
  | succ t ih =>
    unfold greedyPerfPred
    rw [ih]
    by_cases hpar : t % 2 = 0
    · have hsucc : (t + 1) % 2 ≠ 0 := by omega
      simp [hpar, hsucc, antiInductiveMap]
    · have hsucc : (t + 1) % 2 = 0 := by omega
      simp [hpar, hsucc, antiInductiveMap]

theorem greedyPerfPred_antiInductive_diff (t : ℕ) :
    antiInductiveMap (greedyPerfPred antiInductiveMap t) -
        greedyPerfPred antiInductiveMap t =
      if t % 2 = 0 then 1 else -1 := by
  rw [greedyPerfPred_antiInductive]
  split_ifs <;> norm_num [antiInductiveMap]

/-- **NAIVE PERFORMATIVE ERM FAILURE THEOREM (`greedy_erm_fails_performative_linear_regret`)**:
On the anti-inductive performative map `antiInductiveMap p = 1 - p`, greedy performative ERM
`p_t = greedyPerfPred antiInductiveMap t` oscillates `0, 1, 0, 1, ...` and suffers:
1. Exact linear total absolute calibration error: `∑_{t < T} |Y(p_t) - p_t| = T`,
2. Exact aggregate signed cancellation: `∑_{t < T} (Y(p_t) - p_t) = if T % 2 = 0 then 0 else 1`
   (in particular `= 0` for every even horizon `T = 2 * k`!),
3. Exact linear bin-conditioned calibration error at bin `0` (`= ⌈T / 2⌉ = (T + 1) / 2`) and at
   bin `1` (`= -⌊T / 2⌋ = -(T / 2)`), whose absolute values sum to `T`,
4. Exact linear decision regret `T / 2` on `zeroOneLoss` against the performative equilibrium
   `p* = 1 / 2`, AND
5. Exact linear Brier regret `T` against the performative equilibrium `p* = 1 / 2`! -/
theorem greedy_erm_fails_performative_linear_regret (T : ℕ) :
    let p := greedyPerfPred antiInductiveMap
    (∀ t, p t = if t % 2 = 0 then 0 else 1) ∧
    (∑ t : Fin T, |antiInductiveMap (p t.1) - p t.1| = (T : ℚ)) ∧
    (∑ t : Fin T, (antiInductiveMap (p t.1) - p t.1) = if T % 2 = 0 then 0 else 1) ∧
    (∑ t : Fin T, (if p t.1 = 0 then (1 : ℚ) else 0) * (antiInductiveMap (p t.1) - p t.1) =
      (((T + 1) / 2 : ℕ) : ℚ)) ∧
    (∑ t : Fin T, (if p t.1 = 1 then (1 : ℚ) else 0) * (antiInductiveMap (p t.1) - p t.1) =
      -((T / 2 : ℕ) : ℚ)) ∧
    (∑ t : Fin T,
        (affLoss zeroOneLoss (zeroOneBR (p t.1)) (antiInductiveMap (p t.1)) -
          affLoss zeroOneLoss (zeroOneBR (1 / 2)) (antiInductiveMap (1 / 2))) =
      (T : ℚ) / 2) ∧
    (∑ t : Fin T,
        (brierScore (p t.1) (antiInductiveMap (p t.1)) -
          brierScore (1 / 2) (antiInductiveMap (1 / 2))) =
      (T : ℚ)) := by
  intro p
  refine ⟨greedyPerfPred_antiInductive, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Total absolute calibration error = T
    have hterm : ∀ t : Fin T, |antiInductiveMap (p t.1) - p t.1| = 1 := fun t => by
      rw [greedyPerfPred_antiInductive_diff]
      split_ifs <;> norm_num
    simp_rw [hterm]
    simp
  · -- 2. Aggregate signed calibration error = 0 (even T) or 1 (odd T)
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      dsimp only [p]
      rw [greedyPerfPred_antiInductive_diff]
      by_cases hpar : T % 2 = 0
      · have hsucc : (T + 1) % 2 ≠ 0 := by omega
        simp [hpar, hsucc]
      · have hsucc : (T + 1) % 2 = 0 := by omega
        simp [hpar, hsucc]
  · -- 3a. Bin-0 calibration error = (T + 1) / 2
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      dsimp only [p]
      rw [greedyPerfPred_antiInductive_diff]
      simp only [greedyPerfPred_antiInductive]
      by_cases hpar : T % 2 = 0
      · have hdiv : (T + 1 + 1) / 2 = (T + 1) / 2 + 1 := by omega
        rw [hdiv]
        simp only [hpar, ↓reduceIte, mul_one]
        push_cast
        ring
      · have hdiv : (T + 1 + 1) / 2 = (T + 1) / 2 := by omega
        rw [hdiv]
        simp [hpar]
  · -- 3b. Bin-1 calibration error = -(T / 2)
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      dsimp only [p]
      rw [greedyPerfPred_antiInductive_diff]
      simp only [greedyPerfPred_antiInductive]
      by_cases hpar : T % 2 = 0
      · have hdiv : (T + 1) / 2 = T / 2 := by omega
        rw [hdiv]
        simp [hpar]
      · have hdiv : (T + 1) / 2 = T / 2 + 1 := by omega
        rw [hdiv]
        simp only [hpar, ↓reduceIte, mul_neg, mul_one]
        push_cast
        ring
  · -- 4. Decision regret on zeroOneLoss against p* = 1 / 2 is exact T / 2
    have hterm : ∀ t : Fin T,
        affLoss zeroOneLoss (zeroOneBR (p t.1)) (antiInductiveMap (p t.1)) -
          affLoss zeroOneLoss (zeroOneBR (1 / 2)) (antiInductiveMap (1 / 2)) = 1 / 2 :=
      fun t => by
        dsimp only [p]
        rw [greedyPerfPred_antiInductive]
        split_ifs <;> norm_num [affLoss, zeroOneLoss, zeroOneBR, antiInductiveMap]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · -- 5. Brier regret against p* = 1 / 2 is exact T
    have hterm : ∀ t : Fin T,
        brierScore (p t.1) (antiInductiveMap (p t.1)) -
          brierScore (1 / 2) (antiInductiveMap (1 / 2)) = 1 :=
      fun t => by
        dsimp only [p]
        rw [greedyPerfPred_antiInductive]
        split_ifs <;> norm_num [brierScore, antiInductiveMap]
    simp_rw [hterm]
    simp

/-- On every even horizon `2 * k`, greedy performative ERM has exact zero aggregate signed
calibration error while suffering exact linear bin-conditioned error `k` at bin `0`, `-k` at bin
`1`, total absolute error `2 * k`, and decision regret `k`! -/
theorem greedy_erm_even_horizon_cancel (k : ℕ) :
    let p := greedyPerfPred antiInductiveMap
    (∑ t : Fin (2 * k), (antiInductiveMap (p t.1) - p t.1) = 0) ∧
    (∑ t : Fin (2 * k), |antiInductiveMap (p t.1) - p t.1| = (2 * k : ℚ)) ∧
    (∑ t : Fin (2 * k),
        (if p t.1 = 0 then (1 : ℚ) else 0) * (antiInductiveMap (p t.1) - p t.1) = (k : ℚ)) ∧
    (∑ t : Fin (2 * k),
        (if p t.1 = 1 then (1 : ℚ) else 0) * (antiInductiveMap (p t.1) - p t.1) = -(k : ℚ)) := by
  intro p
  have h := greedy_erm_fails_performative_linear_regret (2 * k)
  rcases h with ⟨_, habs, hsgn, hbin0, hbin1, _, _⟩
  have heven : (2 * k) % 2 = 0 := by omega
  have hdiv0 : (2 * k + 1) / 2 = k := by omega
  have hdiv1 : (2 * k) / 2 = k := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [heven] using hsgn
  · simpa [Nat.cast_mul, Nat.cast_ofNat] using habs
  · simpa [hdiv0] using hbin0
  · simpa [hdiv1] using hbin1

end GreedyPerformativeFailure

/-! ## §2 Performative Defensive Multicalibration (Deterministic & Stochastic `1 - δ`) -/

section DeterministicPerformativeMulticalibration

variable {ι : Type*} [Fintype ι]

/-- Tent-weighted multicalibration critic bank for performative defensive forecasting:
`perfMultiCalCritic g m (i, k) t p = g i t * tentWeight m k p`. -/
def perfMultiCalCritic (g : ι → ℕ → ℚ) (m : ℕ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (p : ℚ) : ℚ :=
  g ik.1 t * tentWeight m ik.2 p

omit [Fintype ι] in
theorem perfMultiCalCritic_lip {g : ι → ℕ → ℚ}
    (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) (m : ℕ)
    (ik : ι × Fin (m + 2)) (t : ℕ) :
    IsLipschitzOnUnit (perfMultiCalCritic g m ik t) (m + 1 : ℚ) :=
  banditMultiCalCritic_lip hg m ik t

/-- Cumulative signed multicalibration error state of the performative defensive forecaster
against an arbitrary performative environment `Y : ℕ → ℚ → ℚ` (zero Lipschitz assumption on `Y`!),
feeding back the performative reaction `y_t := Y t (p_t)` at every round. -/
def perfMultiCalState (g : ι → ℕ → ℚ) (m : ℕ) (Y : ℕ → ℚ → ℚ) :
    ℕ → ι × Fin (m + 2) → ℚ :=
  defensiveState (perfMultiCalCritic g m) (m + 1 : ℚ) Y

/-- Round-`t` forecast `p_t ∈ [0, 1]` published by the performative defensive forecaster. -/
def perfMultiCalForecast (g : ι → ℕ → ℚ) (m : ℕ) (Y : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  defensiveForecastSeq (perfMultiCalCritic g m) (m + 1 : ℚ) Y t

theorem perfMultiCalForecast_in_unit (g : ι → ℕ → ℚ) (m : ℕ) (Y : ℕ → ℚ → ℚ) (t : ℕ) :
    0 ≤ perfMultiCalForecast g m Y t ∧ perfMultiCalForecast g m Y t ≤ 1 :=
  defensiveForecastSeq_in_unit (perfMultiCalCritic g m) (m + 1 : ℚ) Y t

/-- Exact `Fin T` cumulative-sum characterization of `perfMultiCalState`. -/
theorem perfMultiCalState_eq_sum (g : ι → ℕ → ℚ) (m : ℕ) (Y : ℕ → ℚ → ℚ)
    (T : ℕ) (i : ι) (k : Fin (m + 2)) :
    perfMultiCalState g m Y T (i, k) =
      ∑ t : Fin T,
        g i t.1 * tentWeight m k (perfMultiCalForecast g m Y t.1) *
          (Y t.1 (perfMultiCalForecast g m Y t.1) - perfMultiCalForecast g m Y t.1) := by
  unfold perfMultiCalState perfMultiCalForecast
  rw [defensiveState_eq_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => rfl

/-- Sharp `m`-independent single-step potential increment `≤ 2 + |ι|` via
`tentWeight_sq_sum_le_one`. -/
theorem perfMultiCal_potential_step_le {g : ι → ℕ → ℚ}
    (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) (m : ℕ)
    (G : ι × Fin (m + 2) → ℚ) (t : ℕ) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let p := defensiveAction (perfMultiCalCritic g m) (m + 1 : ℚ) G t
    defensivePot (fun ik => G ik + perfMultiCalCritic g m ik t p * (y - p)) ≤
      defensivePot G + (2 + (Fintype.card ι : ℚ)) := by
  intro p
  have hp := defensiveAction_in_unit (perfMultiCalCritic g m) (m + 1 : ℚ) G t
  have hD_lip :
      IsLipschitzOnUnit (defensiveDir (perfMultiCalCritic g m) G t)
        ((∑ ik : ι × Fin (m + 2), |G ik|) * (m + 1 : ℚ)) :=
    IsLipschitzOnUnit.sum_mul G (fun ik => perfMultiCalCritic g m ik t)
      (fun ik => perfMultiCalCritic_lip hg m ik t)
  have hsteer : defensiveDir (perfMultiCalCritic g m) G t p * (y - p) ≤ 1 :=
    le_trans
      (defensiveForecast_steering_bound (defensiveDir (perfMultiCalCritic g m) G t) hD_lip
        (defensivePrecision (m + 1 : ℚ) G) hy0 hy1)
      (div_two_pow_bisectSteps_le_one _)
  have hexpand :
      defensivePot (fun ik => G ik + perfMultiCalCritic g m ik t p * (y - p)) =
        defensivePot G + 2 * (defensiveDir (perfMultiCalCritic g m) G t p * (y - p)) +
          ∑ ik : ι × Fin (m + 2), (perfMultiCalCritic g m ik t p * (y - p)) ^ 2 := by
    unfold defensivePot defensiveDir
    calc ∑ ik : ι × Fin (m + 2), (G ik + perfMultiCalCritic g m ik t p * (y - p)) ^ 2
        = ∑ ik : ι × Fin (m + 2),
            (G ik ^ 2 + 2 * (G ik * perfMultiCalCritic g m ik t p * (y - p)) +
              (perfMultiCalCritic g m ik t p * (y - p)) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ ik : ι × Fin (m + 2), G ik ^ 2) +
            2 * (∑ ik : ι × Fin (m + 2), G ik * perfMultiCalCritic g m ik t p * (y - p)) +
            ∑ ik : ι × Fin (m + 2), (perfMultiCalCritic g m ik t p * (y - p)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ ik : ι × Fin (m + 2), G ik ^ 2) +
            2 * ((∑ ik : ι × Fin (m + 2), G ik * perfMultiCalCritic g m ik t p) * (y - p)) +
            ∑ ik : ι × Fin (m + 2), (perfMultiCalCritic g m ik t p * (y - p)) ^ 2 := by
          rw [Finset.sum_mul]
  have hnorm :
      ∑ ik : ι × Fin (m + 2), (perfMultiCalCritic g m ik t p * (y - p)) ^ 2 ≤
        (Fintype.card ι : ℚ) := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : ι, ∑ k : Fin (m + 2), (perfMultiCalCritic g m (i, k) t p * (y - p)) ^ 2
        ≤ ∑ _i : ι, (1 : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ∑ k : Fin (m + 2), (perfMultiCalCritic g m (i, k) t p * (y - p)) ^ 2
              ≤ ∑ k : Fin (m + 2), tentWeight m k p ^ 2 := by
                refine Finset.sum_le_sum fun k _ => ?_
                unfold perfMultiCalCritic
                have hg2 : (g i t) ^ 2 ≤ 1 := by nlinarith [(hg i t).1, (hg i t).2]
                have hy2 : (y - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
                have heq :
                    (g i t * tentWeight m k p * (y - p)) ^ 2 =
                      (g i t) ^ 2 * (y - p) ^ 2 * tentWeight m k p ^ 2 := by ring
                rw [heq]
                have h1 : (g i t) ^ 2 * (y - p) ^ 2 ≤ 1 := by
                  nlinarith [sq_nonneg (g i t), sq_nonneg (y - p)]
                nlinarith [sq_nonneg (tentWeight m k p)]
            _ ≤ 1 := tentWeight_sq_sum_le_one m hp.1 hp.2
      _ = (Fintype.card ι : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- Sharp `m`-independent anytime potential bound `defensivePot (perfMultiCalState g m Y T) ≤
(2 + |ι|) * T` for ANY performative environment `Y` (zero Lipschitz assumption!). -/
theorem perfMultiCal_potential_bound_rat {g : ι → ℕ → ℚ}
    (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) (m : ℕ)
    {Y : ℕ → ℚ → ℚ} (hY : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) (T : ℕ) :
    defensivePot (perfMultiCalState g m Y T) ≤ (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
  induction T with
  | zero =>
    change defensivePot (fun _ : ι × Fin (m + 2) => (0 : ℚ)) ≤ _
    rw [defensivePot_zero]
    simp
  | succ T ih =>
    set G := perfMultiCalState g m Y T
    set p := defensiveAction (perfMultiCalCritic g m) (m + 1 : ℚ) G T
    have hp := defensiveAction_in_unit (perfMultiCalCritic g m) (m + 1 : ℚ) G T
    have hy := hY T p hp.1 hp.2
    have hstep := perfMultiCal_potential_step_le hg m G T hy.1 hy.2
    dsimp only at hstep
    change defensivePot (fun ik => G ik + perfMultiCalCritic g m ik T p * (Y T p - p)) ≤ _
    push_cast
    linarith

/-- **FLAGSHIP DETERMINISTIC PERFORMATIVE DEFENSIVE MULTICALIBRATION THEOREM
(`performative_defensive_multicalibration_rat`)**:
For **EVERY** performative environment `Y : ℕ → ℚ → ℚ` mapping `[0, 1] → [0, 1]` (with **ZERO**
Lipschitz or continuity assumption on `Y`!), **EVERY** bounded group family `g : ι → ℕ → ℚ`,
**EVERY** tent grid size `m : ℕ`, and **EVERY** horizon `T : ℕ`:
1. Sharp `m`-independent aggregate squared multicalibration bound:
   `∑ i : ι, ∑ k : Fin (m + 2), (∑ t : Fin T, g i t * tentWeight m k (p_t) * (Y t (p_t) - p_t))^2`
   `  ≤ (2 + |ι|) * T`,
2. Simultaneously for **EVERY** group `i : ι`, exact squared `L1` multicalibration bound:
   `(∑ k : Fin (m + 2), |∑ t : Fin T, g i t * tentWeight m k (p_t) * (Y t (p_t) - p_t)|)^2`
   `  ≤ (m + 2) * (2 + |ι|) * T`, AND
3. Simultaneously for **EVERY** group `i : ι`, computable rational `L1` bound:
   `∑ k : Fin (m + 2), |∑ t : Fin T, g i t * tentWeight m k (p_t) * (Y t (p_t) - p_t)|`
   `  ≤ ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`! -/
theorem performative_defensive_multicalibration_rat {g : ι → ℕ → ℚ}
    (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) (m : ℕ)
    {Y : ℕ → ℚ → ℚ} (hY : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) (T : ℕ) :
    let p := perfMultiCalForecast g m Y
    (∑ i : ι, ∑ k : Fin (m + 2),
        (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) ^ 2 ≤
      (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) ∧
    (∀ i : ι,
      (∑ k : Fin (m + 2),
          |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ^ 2 ≤
        ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) ∧
    (∀ i : ι,
      ∑ k : Fin (m + 2),
          |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| ≤
        ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ))) := by
  intro p
  have hl2 :
      ∑ i : ι, ∑ k : Fin (m + 2),
          (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) ^ 2 ≤
        (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
    have hpot := perfMultiCal_potential_bound_rat hg m hY T
    unfold defensivePot at hpot
    rw [Fintype.sum_prod_type] at hpot
    have heq :
        ∑ i : ι, ∑ k : Fin (m + 2), (perfMultiCalState g m Y T (i, k)) ^ 2 =
        ∑ i : ι, ∑ k : Fin (m + 2),
          (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [perfMultiCalState_eq_sum]
    linarith
  have hl1_sq :
      ∀ i : ι,
        (∑ k : Fin (m + 2),
            |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ^ 2 ≤
          ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := fun i => by
    have hsingle :
        ∑ k : Fin (m + 2),
            (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) ^ 2 ≤
          (2 + (Fintype.card ι : ℚ)) * (T : ℚ) :=
      le_trans
        (Finset.single_le_sum
          (f := fun i' => ∑ k : Fin (m + 2),
            (∑ t : Fin T, g i' t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
        hl2
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2)))
      (fun k => |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have habs_sq :
        ∑ k : Fin (m + 2),
            |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| ^ 2 =
        ∑ k : Fin (m + 2),
            (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) ^ 2 :=
      Finset.sum_congr rfl fun k _ => sq_abs _
    rw [habs_sq] at hcs
    calc (∑ k : Fin (m + 2),
            |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ^ 2
        ≤ ((m + 2 : ℕ) : ℚ) *
            ∑ k : Fin (m + 2),
              (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) ^ 2 := hcs
      _ ≤ ((m + 2 : ℕ) : ℚ) * ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)
      _ = ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := by ring
  refine ⟨hl2, hl1_sq, fun i => ?_⟩
  set V : ℚ := ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)
  have hV_le : V ≤ (ratCeilSqrt V) ^ 2 := le_ratCeilSqrt_sq V
  have hsum_nn :
      0 ≤ ∑ k : Fin (m + 2),
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr_pos : 0 < ratCeilSqrt V := ratCeilSqrt_pos V
  have hsq := hl1_sq i
  nlinarith

end DeterministicPerformativeMulticalibration

/-! ### §2.2 Stochastic Performative `1 - δ` High-Probability Multicalibration Over `ℚ` -/

section StochasticPerformativeMulticalibration

variable {ι : Type*} [Fintype ι]

/-- Rational indicator `1` for `true` and `0` for `false`. -/
def boolToRat (b : Bool) : ℚ :=
  if b then 1 else 0

theorem boolToRat_in_unit (b : Bool) : 0 ≤ boolToRat b ∧ boolToRat b ≤ 1 := by
  cases b <;> norm_num [boolToRat]

/-- Online binary-feedback performative defensive multicalibration state: observes ONLY the
realized binary outcomes `h : Fin t → Bool` (never the latent performative probability kernel `Y`!)
and updates `G_{t+1}(i, k) = G_t(i, k) + g i t h₀ * tentWeight m k p_t * (boolToRat b_t - p_t)`. -/
def perfStochState (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ) :
    (t : ℕ) → (Fin t → Bool) → ι × Fin (m + 2) → ℚ
  | 0, _ => fun _ => 0
  | t + 1, h =>
    let h₀ := Fin.init h
    let G := perfStochState g m t h₀
    let p := adaptMultiCalAction g m G t h₀
    fun ik => G ik + g ik.1 t h₀ * tentWeight m ik.2 p * (boolToRat (h (Fin.last t)) - p)

theorem perfStochState_snoc (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) (ik : ι × Fin (m + 2)) :
    perfStochState g m (t + 1) (Fin.snoc h₀ b) ik =
      perfStochState g m t h₀ ik +
        g ik.1 t h₀ * tentWeight m ik.2
            (adaptMultiCalAction g m (perfStochState g m t h₀) t h₀) *
          (boolToRat b - adaptMultiCalAction g m (perfStochState g m t h₀) t h₀) := by
  conv_lhs => unfold perfStochState
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Round-`t` forecast `p_t(h) ∈ [0, 1]` of the stochastic performative defensive forecaster given
prior realized binary outcomes `h : Fin t → Bool`. -/
def perfStochForecast (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (t : ℕ) (h : Fin t → Bool) : ℚ :=
  adaptMultiCalAction g m (perfStochState g m t h) t h

theorem perfStochForecast_in_unit (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (t : ℕ) (h : Fin t → Bool) :
    0 ≤ perfStochForecast g m t h ∧ perfStochForecast g m t h ≤ 1 :=
  adaptMultiCalAction_in_unit g m (perfStochState g m t h) t h

/-- Exact performative trajectory distribution `perfPathProb`: at round `t`, given prior binary
outcomes `h₀ : Fin t → Bool`, the forecaster publishes `p_t = perfStochForecast g m t h₀` and
nature draws `b_t ~ Bernoulli(Y t h₀ p_t)` (depending on BOTH `h₀` and `p_t`!). -/
def perfPathProb (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ) :
    (T : ℕ) → (Fin T → Bool) → ℚ
  | 0, _ => 1
  | T + 1, h =>
    let h₀ := Fin.init h
    let prob := Y T h₀ (perfStochForecast g m T h₀)
    perfPathProb g m Y T h₀ * (if h (Fin.last T) then prob else 1 - prob)

theorem perfPathProb_snoc (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ) (T : ℕ) (h₀ : Fin T → Bool) (b : Bool) :
    perfPathProb g m Y (T + 1) (Fin.snoc h₀ b) =
      perfPathProb g m Y T h₀ *
        (if b then Y T h₀ (perfStochForecast g m T h₀)
         else 1 - Y T h₀ (perfStochForecast g m T h₀)) := by
  conv_lhs => unfold perfPathProb
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem perfPathProb_nonneg (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (T : ℕ) (h : Fin T → Bool) :
    0 ≤ perfPathProb g m Y T h := by
  induction T with
  | zero => simp [perfPathProb]
  | succ T ih =>
    unfold perfPathProb
    have hp := perfStochForecast_in_unit g m T (Fin.init h)
    have hy := hY T (Fin.init h) (perfStochForecast g m T (Fin.init h)) hp.1 hp.2
    refine mul_nonneg (ih (Fin.init h)) ?_
    split_ifs <;> linarith

theorem perfPathProb_sum_one (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ) (T : ℕ) :
    ∑ h : Fin T → Bool, perfPathProb g m Y T h = 1 := by
  induction T with
  | zero => simp [perfPathProb]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ h₀ : Fin T → Bool,
        ∑ b : Bool, perfPathProb g m Y (T + 1) (Fin.snoc h₀ b) = perfPathProb g m Y T h₀ :=
      fun h₀ => by
        rw [Fintype.sum_bool, perfPathProb_snoc, perfPathProb_snoc]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
    simp_rw [hstep]
    exact ih

/-- **Exact Performative Martingale Zero-Mean (`perfStoch_martingale_mean_zero`)**:
For any increment `D` with conditional mean `0` under `Y t h₀ (p_t(h₀))`,
`E_{perfPathProb}[adaptQueryMartSum D T h] = 0`. -/
theorem perfStoch_martingale_mean_zero (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ)
    {D : (t : ℕ) → (Fin t → Bool) → Bool → ℚ}
    (hmean : ∀ t (h₀ : Fin t → Bool),
      let prob := Y t h₀ (perfStochForecast g m t h₀)
      prob * D t h₀ true + (1 - prob) * D t h₀ false = 0)
    (T : ℕ) :
    ∑ h : Fin T → Bool, perfPathProb g m Y T h * adaptQueryMartSum D T h = 0 := by
  induction T with
  | zero => simp [adaptQueryMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ h₀ : Fin T → Bool,
        ∑ b : Bool,
          perfPathProb g m Y (T + 1) (Fin.snoc h₀ b) *
            adaptQueryMartSum D (T + 1) (Fin.snoc h₀ b) =
        perfPathProb g m Y T h₀ * adaptQueryMartSum D T h₀ := fun h₀ => by
      rw [Fintype.sum_bool, perfPathProb_snoc, perfPathProb_snoc,
        adaptQueryMartSum_snoc, adaptQueryMartSum_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      set prob := Y T h₀ (perfStochForecast g m T h₀)
      have hm := hmean T h₀
      have halg :
          perfPathProb g m Y T h₀ * prob * (adaptQueryMartSum D T h₀ + D T h₀ true) +
            perfPathProb g m Y T h₀ * (1 - prob) * (adaptQueryMartSum D T h₀ + D T h₀ false) =
          perfPathProb g m Y T h₀ * adaptQueryMartSum D T h₀ +
            perfPathProb g m Y T h₀ * (prob * D T h₀ true + (1 - prob) * D T h₀ false) := by
        ring
      rw [halg, hm]
      ring
    simp_rw [hstep]
    exact ih

/-- **Vector-Valued Performative Martingale `L²` Orthogonality
(`perfStoch_vec_martingale_second_moment_le`)**:
Under the performative trajectory law `perfPathProb g m Y T`, if every coordinate `a : α` of `D`
has conditional mean `0` and aggregate conditional variance `≤ σSq`, then
`E_{perfPathProb}[∑ a, (adaptQueryMartSum (D a) T h)^2] ≤ σSq * T`. -/
theorem perfStoch_vec_martingale_second_moment_le {α : Type*} [Fintype α]
    (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {D : α → (t : ℕ) → (Fin t → Bool) → Bool → ℚ}
    (hmean : ∀ a t (h₀ : Fin t → Bool),
      let prob := Y t h₀ (perfStochForecast g m t h₀)
      prob * D a t h₀ true + (1 - prob) * D a t h₀ false = 0)
    {σSq : ℚ}
    (hvar : ∀ t (h₀ : Fin t → Bool),
      let prob := Y t h₀ (perfStochForecast g m t h₀)
      ∑ a : α, (prob * (D a t h₀ true) ^ 2 + (1 - prob) * (D a t h₀ false) ^ 2) ≤ σSq)
    (T : ℕ) :
    ∑ h : Fin T → Bool,
        perfPathProb g m Y T h * (∑ a : α, (adaptQueryMartSum (D a) T h) ^ 2) ≤
      σSq * (T : ℚ) := by
  induction T with
  | zero => simp [adaptQueryMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ h₀ : Fin T → Bool,
        ∑ b : Bool,
          perfPathProb g m Y (T + 1) (Fin.snoc h₀ b) *
            (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ b)) ^ 2) ≤
        perfPathProb g m Y T h₀ *
          ((∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2) + σSq) := fun h₀ => by
      rw [Fintype.sum_bool, perfPathProb_snoc, perfPathProb_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      set prob := Y T h₀ (perfStochForecast g m T h₀)
      have hfac :
          perfPathProb g m Y T h₀ * prob *
              (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ true)) ^ 2) +
            perfPathProb g m Y T h₀ * (1 - prob) *
              (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ false)) ^ 2) =
          perfPathProb g m Y T h₀ *
            (prob * (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ true)) ^ 2) +
              (1 - prob) *
                (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ false)) ^ 2)) := by
        ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (perfPathProb_nonneg g m hY T h₀)
      have hexp :
          prob * (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ true)) ^ 2) +
            (1 - prob) *
              (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ false)) ^ 2) =
          (∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2) +
            (∑ a : α, 2 * adaptQueryMartSum (D a) T h₀ *
              (prob * D a T h₀ true + (1 - prob) * D a T h₀ false)) +
            ∑ a : α, (prob * (D a T h₀ true) ^ 2 + (1 - prob) * (D a T h₀ false) ^ 2) := by
        simp_rw [adaptQueryMartSum_snoc]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hexp]
      have hcross :
          ∑ a : α, 2 * adaptQueryMartSum (D a) T h₀ *
              (prob * D a T h₀ true + (1 - prob) * D a T h₀ false) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hmean a T h₀, mul_zero]
      rw [hcross, add_zero]
      linarith [hvar T h₀]
    calc ∑ h₀ : Fin T → Bool, ∑ b : Bool,
          perfPathProb g m Y (T + 1) (Fin.snoc h₀ b) *
            (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ b)) ^ 2)
        ≤ ∑ h₀ : Fin T → Bool,
            perfPathProb g m Y T h₀ *
              ((∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2) + σSq) :=
          Finset.sum_le_sum fun h₀ _ => hstep h₀
      _ = (∑ h₀ : Fin T → Bool,
            perfPathProb g m Y T h₀ * (∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2)) + σSq := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, perfPathProb_sum_one g m Y T, one_mul]
      _ ≤ σSq * ((T + 1 : ℕ) : ℚ) := by
          push_cast; linarith

/-- Realized binary-outcome multicalibration error along trajectory `h : Fin T → Bool`:
`∑_{t < T} g i t h_t * tentWeight m k (p_t(h_t)) * (boolToRat (h t) - p_t(h_t))`. -/
def perfStochRealizedErr (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) : ℚ :=
  ∑ t : Fin T,
    let pref := pathPrefix (Nat.le_of_lt t.2) h
    let p := perfStochForecast g m t.1 pref
    g i t.1 pref * tentWeight m k p * (boolToRat (h t) - p)

/-- Latent performative-mean multicalibration error along trajectory `h : Fin T → Bool`:
`∑_{t < T} g i t h_t * tentWeight m k (p_t(h_t)) * (Y t h_t (p_t(h_t)) - p_t(h_t))`. -/
def perfStochMeanErr (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) : ℚ :=
  ∑ t : Fin T,
    let pref := pathPrefix (Nat.le_of_lt t.2) h
    let p := perfStochForecast g m t.1 pref
    g i t.1 pref * tentWeight m k p * (Y t.1 pref p - p)

/-- Per-round performative Bernoulli sampling martingale difference:
`g i t h₀ * tentWeight m k (p_t(h₀)) * (boolToRat b - Y t h₀ (p_t(h₀)))`. -/
def perfStochMartDiff (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) : ℚ :=
  let p := perfStochForecast g m t h₀
  g ik.1 t h₀ * tentWeight m ik.2 p * (boolToRat b - Y t h₀ p)

/-- Cumulative performative Bernoulli sampling martingale error along `h : Fin T → Bool`. -/
def perfStochMartErr (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) : ℚ :=
  adaptQueryMartSum (perfStochMartDiff g m Y (i, k)) T h

theorem perfStochState_eq_realizedErr (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) :
    perfStochState g m T h (i, k) = perfStochRealizedErr g m T h i k := by
  induction T with
  | zero => simp [perfStochState, perfStochRealizedErr]
  | succ T ih =>
    have hsplit : h = Fin.snoc (Fin.init h) (h (Fin.last T)) := (Fin.snoc_init_self h).symm
    rw [hsplit, perfStochState_snoc, ih (Fin.init h)]
    unfold perfStochRealizedErr
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hp := pathPrefix_snoc_of_le (Nat.le_of_lt t.2) (Fin.init h) (h (Fin.last T))
      have hv : Fin.snoc (α := fun _ => Bool) (Fin.init h) (h (Fin.last T)) (Fin.castSucc t) =
          Fin.init h t := by simp
      dsimp only
      rw [hp, hv]
      rfl
    · have hp : pathPrefix (Nat.le_of_lt (Fin.last T).2)
          (Fin.snoc (Fin.init h) (h (Fin.last T))) = Fin.init h := by
        have h' := pathPrefix_snoc_of_le (le_refl T) (Fin.init h) (h (Fin.last T))
        rwa [pathPrefix_refl] at h'
      have hv : Fin.snoc (α := fun _ => Bool) (Fin.init h) (h (Fin.last T)) (Fin.last T) =
          h (Fin.last T) := by simp
      dsimp only
      rw [hp, hv]
      rfl

theorem perfStochMeanErr_eq_realized_sub_mart (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) :
    perfStochMeanErr g m Y T h i k =
      perfStochRealizedErr g m T h i k - perfStochMartErr g m Y T h i k := by
  unfold perfStochMeanErr perfStochRealizedErr perfStochMartErr adaptQueryMartSum perfStochMartDiff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => by dsimp only; ring

/-- Exact pathwise `m`-independent squared potential bound for the online binary-feedback
performative defensive forecaster: for EVERY trajectory `h : Fin T → Bool`,
`∑ i, ∑ k, (perfStochRealizedErr g m T h i k)^2 ≤ (2 + |ι|) * T`! -/
theorem perfStochRealizedErr_pathwise_l2_le
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) (T : ℕ) (h : Fin T → Bool) :
    ∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2 ≤
      (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
  have hrew :
      ∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2 =
        defensivePot (perfStochState g m T h) := by
    unfold defensivePot
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [perfStochState_eq_realizedErr]
  rw [hrew]
  clear hrew
  induction T with
  | zero =>
    change defensivePot (fun _ : ι × Fin (m + 2) => (0 : ℚ)) ≤ _
    rw [defensivePot_zero]
    simp
  | succ T ih =>
    set h₀ := Fin.init h
    set b := h (Fin.last T)
    set G := perfStochState g m T h₀
    set p := adaptMultiCalAction g m G T h₀
    have hp := adaptMultiCalAction_in_unit g m G T h₀
    have hb := boolToRat_in_unit b
    have hD_lip := adaptMultiCalDir_lip hg m G T h₀
    have hsteer : adaptMultiCalDir g m G T h₀ p * (boolToRat b - p) ≤ 1 :=
      le_trans
        (defensiveForecast_steering_bound (adaptMultiCalDir g m G T h₀) hD_lip
          (defensivePrecision (m + 1 : ℚ) G) hb.1 hb.2)
        (div_two_pow_bisectSteps_le_one _)
    have hexpand :
        defensivePot (perfStochState g m (T + 1) h) =
          defensivePot G + 2 * (adaptMultiCalDir g m G T h₀ p * (boolToRat b - p)) +
            ∑ ik : ι × Fin (m + 2),
              (g ik.1 T h₀ * tentWeight m ik.2 p * (boolToRat b - p)) ^ 2 := by
      have hupd : perfStochState g m (T + 1) h =
          fun ik => G ik + g ik.1 T h₀ * tentWeight m ik.2 p * (boolToRat b - p) := rfl
      rw [hupd]
      unfold defensivePot adaptMultiCalDir
      calc ∑ ik : ι × Fin (m + 2),
              (G ik + g ik.1 T h₀ * tentWeight m ik.2 p * (boolToRat b - p)) ^ 2
          = ∑ ik : ι × Fin (m + 2),
              (G ik ^ 2 +
                2 * (G ik * (g ik.1 T h₀ * tentWeight m ik.2 p) * (boolToRat b - p)) +
                (g ik.1 T h₀ * tentWeight m ik.2 p * (boolToRat b - p)) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ ik : ι × Fin (m + 2), G ik ^ 2) +
              2 * (∑ ik : ι × Fin (m + 2),
                G ik * (g ik.1 T h₀ * tentWeight m ik.2 p) * (boolToRat b - p)) +
              ∑ ik : ι × Fin (m + 2),
                (g ik.1 T h₀ * tentWeight m ik.2 p * (boolToRat b - p)) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ ik : ι × Fin (m + 2), G ik ^ 2) +
              2 * ((∑ ik : ι × Fin (m + 2),
                G ik * (g ik.1 T h₀ * tentWeight m ik.2 p)) * (boolToRat b - p)) +
              ∑ ik : ι × Fin (m + 2),
                (g ik.1 T h₀ * tentWeight m ik.2 p * (boolToRat b - p)) ^ 2 := by
            rw [Finset.sum_mul]
    have hnorm :
        ∑ ik : ι × Fin (m + 2), (g ik.1 T h₀ * tentWeight m ik.2 p * (boolToRat b - p)) ^ 2 ≤
          (Fintype.card ι : ℚ) := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : ι, ∑ k : Fin (m + 2),
              (g i T h₀ * tentWeight m k p * (boolToRat b - p)) ^ 2
          ≤ ∑ _i : ι, (1 : ℚ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ∑ k : Fin (m + 2),
                    (g i T h₀ * tentWeight m k p * (boolToRat b - p)) ^ 2
                ≤ ∑ k : Fin (m + 2), tentWeight m k p ^ 2 := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  have hg2 : (g i T h₀) ^ 2 ≤ 1 := by nlinarith [(hg i T h₀).1, (hg i T h₀).2]
                  have hb2 : (boolToRat b - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2, hb.1, hb.2]
                  have heq :
                      (g i T h₀ * tentWeight m k p * (boolToRat b - p)) ^ 2 =
                        (g i T h₀) ^ 2 * (boolToRat b - p) ^ 2 * tentWeight m k p ^ 2 := by ring
                  rw [heq]
                  have h1 : (g i T h₀) ^ 2 * (boolToRat b - p) ^ 2 ≤ 1 := by
                    nlinarith [sq_nonneg (g i T h₀), sq_nonneg (boolToRat b - p)]
                  nlinarith [sq_nonneg (tentWeight m k p)]
              _ ≤ 1 := tentWeight_sq_sum_le_one m hp.1 hp.2
        _ = (Fintype.card ι : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hprev := ih h₀
    push_cast
    linarith

/-- Exact zero-mean and sharp `m`-independent `L²` bound for the performative Bernoulli sampling
martingale error: `E[∑_{i, k} (perfStochMartErr h i k)^2] ≤ (1 / 4) * |ι| * T`. -/
theorem perfStochMartErr_l2_bound_rat
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (T : ℕ) :
    (∀ i k, ∑ h : Fin T → Bool, perfPathProb g m Y T h * perfStochMartErr g m Y T h i k = 0) ∧
    (∑ h : Fin T → Bool,
        perfPathProb g m Y T h *
          (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMartErr g m Y T h i k) ^ 2) ≤
      (1 / 4 : ℚ) * (Fintype.card ι : ℚ) * (T : ℚ)) := by
  have hmean : ∀ (ik : ι × Fin (m + 2)) (t : ℕ) (h₀ : Fin t → Bool),
      let prob := Y t h₀ (perfStochForecast g m t h₀)
      prob * perfStochMartDiff g m Y ik t h₀ true +
        (1 - prob) * perfStochMartDiff g m Y ik t h₀ false = 0 := fun ik t h₀ => by
    dsimp only [perfStochMartDiff, boolToRat]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨fun i k => perfStoch_martingale_mean_zero g m Y (hmean (i, k)) T, ?_⟩
  have hrew : ∀ h : Fin T → Bool,
      (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMartErr g m Y T h i k) ^ 2) =
      ∑ ik : ι × Fin (m + 2), (adaptQueryMartSum (perfStochMartDiff g m Y ik) T h) ^ 2 :=
    fun h => (Fintype.sum_prod_type
      (fun ik : ι × Fin (m + 2) =>
        (adaptQueryMartSum (perfStochMartDiff g m Y ik) T h) ^ 2)).symm
  simp_rw [hrew]
  refine perfStoch_vec_martingale_second_moment_le g m hY hmean ?_ T
  intro t h₀
  set p := perfStochForecast g m t h₀
  have hp := perfStochForecast_in_unit g m t h₀
  set prob := Y t h₀ p
  have hprob := hY t h₀ p hp.1 hp.2
  have hvar_bern : prob * (1 - prob) ≤ 1 / 4 := by nlinarith [sq_nonneg (prob - 1 / 2)]
  dsimp only
  rw [Fintype.sum_prod_type]
  calc ∑ i : ι, ∑ k : Fin (m + 2),
        (prob * (perfStochMartDiff g m Y (i, k) t h₀ true) ^ 2 +
          (1 - prob) * (perfStochMartDiff g m Y (i, k) t h₀ false) ^ 2)
      = ∑ i : ι, ∑ k : Fin (m + 2),
          (g i t h₀ * tentWeight m k p) ^ 2 * (prob * (1 - prob)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        dsimp only [perfStochMartDiff, boolToRat]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
    _ ≤ ∑ _i : ι, (1 / 4 : ℚ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ∑ k : Fin (m + 2), (g i t h₀ * tentWeight m k p) ^ 2 * (prob * (1 - prob))
            ≤ ∑ k : Fin (m + 2), tentWeight m k p ^ 2 * (1 / 4 : ℚ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hg2 : (g i t h₀) ^ 2 ≤ 1 := by nlinarith [(hg i t h₀).1, (hg i t h₀).2]
              have hprod : (g i t h₀ * tentWeight m k p) ^ 2 ≤ tentWeight m k p ^ 2 := by
                rw [mul_pow]
                nlinarith [sq_nonneg (tentWeight m k p)]
              exact mul_le_mul hprod hvar_bern (mul_nonneg hprob.1 (by linarith [hprob.2]))
                (sq_nonneg _)
          _ = (∑ k : Fin (m + 2), tentWeight m k p ^ 2) * (1 / 4 : ℚ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (1 / 4 : ℚ) :=
              mul_le_mul_of_nonneg_right (tentWeight_sq_sum_le_one m hp.1 hp.2) (by norm_num)
          _ = 1 / 4 := one_mul _
    _ = (1 / 4 : ℚ) * (Fintype.card ι : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Expected aggregate squared latent performative-mean multicalibration error bound:
`E_{perfPathProb}[∑_{i, k} (perfStochMeanErr h i k)^2] ≤ 4 * (1 + |ι|) * T`. -/
theorem perfStochMeanErr_expected_l2_bound_rat
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (T : ℕ) :
    ∑ h : Fin T → Bool,
        perfPathProb g m Y T h *
          (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMeanErr g m Y T h i k) ^ 2) ≤
      4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
  have hpt : ∀ h : Fin T → Bool,
      (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMeanErr g m Y T h i k) ^ 2) ≤
      2 * (∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2) +
      2 * (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMartErr g m Y T h i k) ^ 2) := fun h => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [perfStochMeanErr_eq_realized_sub_mart]
    nlinarith [sq_nonneg (perfStochRealizedErr g m T h i k + perfStochMartErr g m Y T h i k)]
  have hreal_exp :
      ∑ h : Fin T → Bool,
          perfPathProb g m Y T h *
            (∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2) ≤
        (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
    calc ∑ h : Fin T → Bool,
            perfPathProb g m Y T h *
              (∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2)
        ≤ ∑ h : Fin T → Bool,
            perfPathProb g m Y T h * ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
          Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left (perfStochRealizedErr_pathwise_l2_le hg m T h)
              (perfPathProb_nonneg g m hY T h)
      _ = (∑ h : Fin T → Bool, perfPathProb g m Y T h) * ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
          rw [perfPathProb_sum_one g m Y T, one_mul]
  have hmart := (perfStochMartErr_l2_bound_rat hg m hY T).2
  have hcardT_nn : (0 : ℚ) ≤ (Fintype.card ι : ℚ) * (T : ℚ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ∑ h : Fin T → Bool,
        perfPathProb g m Y T h *
          (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMeanErr g m Y T h i k) ^ 2)
      ≤ ∑ h : Fin T → Bool,
          perfPathProb g m Y T h *
            (2 * (∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2) +
              2 * (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMartErr g m Y T h i k) ^ 2)) :=
        Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hpt h) (perfPathProb_nonneg g m hY T h)
    _ = 2 * (∑ h : Fin T → Bool, perfPathProb g m Y T h *
              (∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2)) +
        2 * (∑ h : Fin T → Bool, perfPathProb g m Y T h *
              (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMartErr g m Y T h i k) ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => by ring
    _ ≤ 2 * ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) +
          2 * ((1 / 4 : ℚ) * (Fintype.card ι : ℚ) * (T : ℚ)) := by
        linarith
    _ ≤ 4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
        nlinarith

/-- Computable universal `1 - δ` high-probability good trajectory set for stochastic performative
defensive forecasting: trajectories `h : Fin T → Bool` where BOTH realized binary and latent
performative-mean aggregate squared multicalibration errors stay below
`(4 * (1 + |ι|) * T) / δ`. -/
def perfStochGoodTraj (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ) (δ : ℚ) (T : ℕ) : Finset (Fin T → Bool) :=
  Finset.univ.filter fun h : Fin T → Bool =>
    (∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2 ≤
      (4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)) / δ) ∧
    (∑ i : ι, ∑ k : Fin (m + 2), (perfStochMeanErr g m Y T h i k) ^ 2 ≤
      (4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)) / δ)

/-- **Single-Markov High-Probability Guarantee for `perfStochGoodTraj`**
(`perfStochGoodTraj_prob_ge`):
For EVERY `δ > 0` and EVERY horizon `T : ℕ`,
`1 - δ ≤ ∑ h ∈ perfStochGoodTraj g m Y δ T, perfPathProb g m Y T h`. -/
theorem perfStochGoodTraj_prob_ge
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {δ : ℚ} (hδ : 0 < δ) (T : ℕ) :
    1 - δ ≤ ∑ h ∈ perfStochGoodTraj g m Y δ T, perfPathProb g m Y T h := by
  by_cases hδ1 : δ ≤ 1
  · set E : ℚ := 4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)
    let Z : (Fin T → Bool) → ℚ := fun h =>
      ∑ i : ι, ∑ k : Fin (m + 2), (perfStochMeanErr g m Y T h i k) ^ 2
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · have hall : perfStochGoodTraj g m Y δ 0 = Finset.univ := by
        ext h
        simp [perfStochGoodTraj, perfStochRealizedErr, perfStochMeanErr]
      rw [hall, perfPathProb_sum_one g m Y 0]
      linarith
    · have hE_pos : 0 < E := by
        dsimp only [E]
        have hT : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hTpos
        have hcard : (0 : ℚ) ≤ (Fintype.card ι : ℚ) := Nat.cast_nonneg _
        nlinarith
      set lam : ℚ := E / δ
      have hlam_pos : 0 < lam := div_pos hE_pos hδ
      have hZ_nn : ∀ h : Fin T → Bool, 0 ≤ Z h := fun h =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsub_bad :
          Finset.univ.filter (fun h : Fin T → Bool => ¬ (Z h ≤ lam)) ⊆
            Finset.univ.filter (fun h : Fin T → Bool => lam ≤ Z h) := by
        intro h hh
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ h, le_of_lt (not_le.mp (Finset.mem_filter.mp hh).2)⟩
      have hbad_le :
          ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool => ¬ (Z h ≤ lam)),
            perfPathProb g m Y T h ≤ δ := by
        calc ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool => ¬ (Z h ≤ lam)),
                perfPathProb g m Y T h
            ≤ ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool => lam ≤ Z h),
                perfPathProb g m Y T h :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun h _ _ =>
                perfPathProb_nonneg g m hY T h
          _ ≤ (∑ h : Fin T → Bool, perfPathProb g m Y T h * Z h) / lam :=
              rat_markov_ineq (perfPathProb_nonneg g m hY T) hZ_nn hlam_pos
          _ ≤ E / lam :=
              div_le_div_of_nonneg_right
                (perfStochMeanErr_expected_l2_bound_rat hg m hY T) hlam_pos.le
          _ = δ := by
              dsimp only [lam]
              have hEne : E ≠ 0 := ne_of_gt hE_pos
              have hδne : δ ≠ 0 := ne_of_gt hδ
              field_simp [hEne, hδne]
      have hcomp := rat_complement_prob (perfPathProb_sum_one g m Y T) (fun h => Z h ≤ lam)
      have hsub_good :
          Finset.univ.filter (fun h : Fin T → Bool => Z h ≤ lam) ⊆
            perfStochGoodTraj g m Y δ T := by
        intro h hh
        have hZle : Z h ≤ lam := (Finset.mem_filter.mp hh).2
        have hreal :
            ∑ i : ι, ∑ k : Fin (m + 2), (perfStochRealizedErr g m T h i k) ^ 2 ≤ lam := by
          have hdet := perfStochRealizedErr_pathwise_l2_le hg m T h
          have hcard : (0 : ℚ) ≤ (Fintype.card ι : ℚ) := Nat.cast_nonneg _
          have hT : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg _
          have hleE : (2 + (Fintype.card ι : ℚ)) * (T : ℚ) ≤ E := by
            dsimp only [E]; nlinarith
          have hEle : E ≤ lam := by
            dsimp only [lam]
            rw [le_div_iff₀ hδ]
            nlinarith
          exact le_trans hdet (le_trans hleE hEle)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hreal, hZle⟩
      have hsum_le :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_good fun h _ _ => perfPathProb_nonneg g m hY T h
      linarith
  · -- `δ > 1`: `1 - δ < 0 ≤ ∑ perfPathProb` trivially
    have hnn : 0 ≤ ∑ h ∈ perfStochGoodTraj g m Y δ T, perfPathProb g m Y T h :=
      Finset.sum_nonneg fun h _ => perfPathProb_nonneg g m hY T h
    linarith

/-- Deterministic extraction of simultaneous per-group `L1` bounds from `perfStochGoodTraj`. -/
theorem perfStochGoodTraj_group_l1_bounds
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} {m : ℕ}
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ} {δ : ℚ} {T : ℕ} {h : Fin T → Bool}
    (hh : h ∈ perfStochGoodTraj g m Y δ T) (i : ι) :
    let B : ℚ := (4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)) / δ
    (∑ k : Fin (m + 2), |perfStochRealizedErr g m T h i k| ≤
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B)) ∧
    (∑ k : Fin (m + 2), |perfStochMeanErr g m Y T h i k| ≤
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B)) := by
  intro B
  rcases (Finset.mem_filter.mp hh).2 with ⟨hl2_real, hl2_mean⟩
  have extract : ∀ (E : ι → Fin (m + 2) → ℚ),
      (∑ i' : ι, ∑ k : Fin (m + 2), (E i' k) ^ 2 ≤ B) →
      ∑ k : Fin (m + 2), |E i k| ≤ ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B) := fun E hE => by
    have hsingle : ∑ k : Fin (m + 2), (E i k) ^ 2 ≤ B :=
      le_trans
        (Finset.single_le_sum
          (f := fun i' => ∑ k : Fin (m + 2), (E i' k) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
        hE
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2))) (fun k => |E i k|)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have habs_sq : ∑ k : Fin (m + 2), |E i k| ^ 2 = ∑ k : Fin (m + 2), (E i k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => sq_abs _
    rw [habs_sq] at hcs
    have hsq : (∑ k : Fin (m + 2), |E i k|) ^ 2 ≤ ((m + 2 : ℕ) : ℚ) * B :=
      le_trans hcs (mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _))
    have hV_le := le_ratCeilSqrt_sq (((m + 2 : ℕ) : ℚ) * B)
    have hsum_nn : 0 ≤ ∑ k : Fin (m + 2), |E i k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hr_pos : 0 < ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B) := ratCeilSqrt_pos _
    nlinarith
  exact ⟨extract (perfStochRealizedErr g m T h) hl2_real,
    extract (perfStochMeanErr g m Y T h) hl2_mean⟩

/-- **FLAGSHIP STOCHASTIC PERFORMATIVE `1 - δ` HIGH-PROBABILITY MULTICALIBRATION THEOREM
(`performative_stoch_multical_high_prob_rat`)**:
When binary outcomes `b_t ∈ Bool` are drawn from an arbitrary history-and-forecast-dependent
performative Bernoulli kernel `Y t h_t (p_t(h_t)) ∈ [0, 1]` (zero Lipschitz assumption on `Y`!),
the online binary-feedback defensive forecaster `perfStochForecast` achieves via exact martingale
`L²` orthogonality over `perfPathProb` and a single scalar Markov inequality (ZERO union-bound
blowup in `m` or `|ι|`!): with probability **at least `1 - δ`**, simultaneously:
1. Realized binary `L²` multicalibration error:
   `∑ i, ∑ k, (∑ t, g i t h_t * tentWeight m k (p_t) * (boolToRat (h t) - p_t))^2`
   `  ≤ (4 * (1 + |ι|) * T) / δ`,
2. Latent performative-mean `L²` multicalibration error:
   `∑ i, ∑ k, (∑ t, g i t h_t * tentWeight m k (p_t) * (Y t h_t (p_t) - p_t))^2`
   `  ≤ (4 * (1 + |ι|) * T) / δ`, AND
3. Simultaneously for **EVERY** group `i : ι`, both `L1` multicalibration errors are at most
   `ratCeilSqrt ((m + 2) * ((4 * (1 + |ι|) * T) / δ))`! -/
theorem performative_stoch_multical_high_prob_rat
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {δ : ℚ} (hδ : 0 < δ) (T : ℕ) :
    let B : ℚ := (4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)) / δ
    1 - δ ≤
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool =>
          (∑ i : ι, ∑ k : Fin (m + 2),
              (∑ t : Fin T,
                let pref := pathPrefix (Nat.le_of_lt t.2) h
                let p := perfStochForecast g m t.1 pref
                g i t.1 pref * tentWeight m k p * (boolToRat (h t) - p)) ^ 2 ≤ B) ∧
          (∑ i : ι, ∑ k : Fin (m + 2),
              (∑ t : Fin T,
                let pref := pathPrefix (Nat.le_of_lt t.2) h
                let p := perfStochForecast g m t.1 pref
                g i t.1 pref * tentWeight m k p * (Y t.1 pref p - p)) ^ 2 ≤ B) ∧
          (∀ i : ι,
            ∑ k : Fin (m + 2), |perfStochRealizedErr g m T h i k| ≤
              ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B)) ∧
          (∀ i : ι,
            ∑ k : Fin (m + 2), |perfStochMeanErr g m Y T h i k| ≤
              ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B))),
        perfPathProb g m Y T h := by
  intro B
  have hsub :
      perfStochGoodTraj g m Y δ T ⊆
        Finset.univ.filter (fun h : Fin T → Bool =>
          (∑ i : ι, ∑ k : Fin (m + 2),
              (∑ t : Fin T,
                let pref := pathPrefix (Nat.le_of_lt t.2) h
                let p := perfStochForecast g m t.1 pref
                g i t.1 pref * tentWeight m k p * (boolToRat (h t) - p)) ^ 2 ≤ B) ∧
          (∑ i : ι, ∑ k : Fin (m + 2),
              (∑ t : Fin T,
                let pref := pathPrefix (Nat.le_of_lt t.2) h
                let p := perfStochForecast g m t.1 pref
                g i t.1 pref * tentWeight m k p * (Y t.1 pref p - p)) ^ 2 ≤ B) ∧
          (∀ i : ι,
            ∑ k : Fin (m + 2), |perfStochRealizedErr g m T h i k| ≤
              ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B)) ∧
          (∀ i : ι,
            ∑ k : Fin (m + 2), |perfStochMeanErr g m Y T h i k| ≤
              ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B))) := by
    intro h hh
    rcases (Finset.mem_filter.mp hh).2 with ⟨hreal, hmean⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, hreal, hmean,
      fun i => (perfStochGoodTraj_group_l1_bounds hh i).1,
      fun i => (perfStochGoodTraj_group_l1_bounds hh i).2⟩
  exact le_trans
    (perfStochGoodTraj_prob_ge hg m hY hδ T)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => perfPathProb_nonneg g m hY T h)

end StochasticPerformativeMulticalibration

/-! ## §3 Flagship Performative Omniprediction & Constructive Performative Stability -/

section PerformativeOmniprediction

variable {ι : Type*} [Fintype ι]

/-- General pointwise tent-randomized Bayes regret decomposition for any forecast sequence `p`,
any `[0, 1]` outcome sequence `y`, and any group weight sequence `w ∈ [0, 1]`. -/
theorem tentBayes_group_regret_le_l1 {A : Type*} (m : ℕ) (T : ℕ)
    (w : Fin T → ℚ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (p y : Fin T → ℚ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k)))
    (a : A) :
    ∑ t : Fin T, w t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t)) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        2 * L * ∑ k : Fin (m + 2), |∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t)| := by
  let Δ : A → ℚ := fun a' => ℓ a' true - ℓ a' false
  have hΔ_abs : ∀ a', |Δ a'| ≤ L := fun a' => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a' true).1, (hL a' true).2, (hL a' false).1, (hL a' false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  have hpt : ∀ t : Fin T,
      w t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t)) ≤
        (2 * L / (m + 1 : ℚ)) +
        ∑ k : Fin (m + 2),
          (Δ (br (gridPt m k)) - Δ a) * (w t * tentWeight m k (p t) * (y t - p t)) := fun t => by
    have haff : affLoss ℓ a (y t) =
        ∑ k : Fin (m + 2), tentWeight m k (p t) * affLoss ℓ a (y t) := by
      rw [← Finset.sum_mul, tentWeight_sum_one m (hp t).1 (hp t).2, one_mul]
    have hsub_eq :
        w t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t)) =
        ∑ k : Fin (m + 2),
          w t * tentWeight m k (p t) * (affLoss ℓ (br (gridPt m k)) (y t) - affLoss ℓ a (y t)) := by
      unfold tentBayesLoss
      conv_lhs => rw [haff]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub_eq]
    have hdisc : (2 * L / (m + 1 : ℚ)) =
        ∑ k : Fin (m + 2), (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) := by
      have h1 :
          ∑ k : Fin (m + 2), (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) =
          (∑ k : Fin (m + 2), tentWeight m k (p t)) * (2 * L / (m + 1 : ℚ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, tentWeight_sum_one m (hp t).1 (hp t).2, one_mul]
    rw [hdisc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hopt : affLoss ℓ (br (gridPt m k)) (gridPt m k) ≤ affLoss ℓ a (gridPt m k) := hbr k a
    have h1 := affLoss_sub ℓ (br (gridPt m k)) (y t) (gridPt m k)
    have h2 := affLoss_sub ℓ a (y t) (gridPt m k)
    have hsplit_loss :
        affLoss ℓ (br (gridPt m k)) (y t) - affLoss ℓ a (y t) ≤
          (y t - p t) * (Δ (br (gridPt m k)) - Δ a) +
          (p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a) := by
      dsimp only [Δ]; linarith
    have hgw_nn : 0 ≤ w t * tentWeight m k (p t) :=
      mul_nonneg (hw t).1 (tentWeight_nonneg m k (p t))
    have hmul := mul_le_mul_of_nonneg_left hsplit_loss hgw_nn
    have hsnap :
        w t * tentWeight m k (p t) * ((p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a)) ≤
          (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) := by
      calc w t * tentWeight m k (p t) * ((p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a))
          ≤ |w t * tentWeight m k (p t) * ((p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a))| :=
            le_abs_self _
        _ = w t * (tentWeight m k (p t) * |p t - gridPt m k|) * |Δ (br (gridPt m k)) - Δ a| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw t).1,
              abs_of_nonneg (tentWeight_nonneg m k (p t))]
            ring
        _ ≤ 1 * (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) := by
            have hpart1 :
                w t * (tentWeight m k (p t) * |p t - gridPt m k|) ≤
                  1 * (tentWeight m k (p t) / (m + 1 : ℚ)) :=
              mul_le_mul (hw t).2 (tentWeight_mul_abs_sub_gridPt_le m k (p t))
                (mul_nonneg (tentWeight_nonneg m k (p t)) (abs_nonneg _)) zero_le_one
            exact mul_le_mul hpart1 (hΔ_diff _ _) (abs_nonneg _)
              (mul_nonneg zero_le_one (div_nonneg (tentWeight_nonneg m k (p t)) (by positivity)))
        _ = (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) := by ring
    linarith
  calc ∑ t : Fin T, w t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t))
      ≤ ∑ t : Fin T,
          ((2 * L / (m + 1 : ℚ)) +
            ∑ k : Fin (m + 2),
              (Δ (br (gridPt m k)) - Δ a) * (w t * tentWeight m k (p t) * (y t - p t))) :=
        Finset.sum_le_sum fun t _ => hpt t
    _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) *
              (∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm (T : ℚ), Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          2 * L * ∑ k : Fin (m + 2), |∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t)| := by
        have herr :
            ∑ k : Fin (m + 2),
              (Δ (br (gridPt m k)) - Δ a) *
                (∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t)) ≤
            2 * L * ∑ k : Fin (m + 2), |∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          calc (Δ (br (gridPt m k)) - Δ a) *
                  (∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t))
              ≤ |(Δ (br (gridPt m k)) - Δ a) *
                  (∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t))| := le_abs_self _
            _ = |Δ (br (gridPt m k)) - Δ a| *
                  |∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t)| := abs_mul _ _
            _ ≤ (2 * L) * |∑ t : Fin T, w t * tentWeight m k (p t) * (y t - p t)| :=
                mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
        linarith

/-- General pointwise tent-randomized Bayes hypothesis-class regret decomposition:
for any forecast sequence `p ∈ [0, 1]`, any outcome sequence `y`, any finite action set `A`, any
hypothesis `hyp : Fin T → A`, and any `[0, L]`-bounded loss `ℓ` with grid Bayes rule `br`,
regret against `hyp` is bounded by the discretization floor `(2 * L / (m + 1)) * T` plus
`2 * L * ∑ a, ∑ k, |∑ t, (if hyp t = a then 1 else 0) * tentWeight m k (p t) * (y t - p t)|`. -/
theorem tentBayes_hyp_regret_le_l1 {A : Type*} [Fintype A] [DecidableEq A] (m : ℕ) (T : ℕ)
    (p y : Fin T → ℚ) (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1)
    (hyp : Fin T → A)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    ∑ t : Fin T, (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (hyp t) (y t)) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        2 * L * ∑ a : A, ∑ k : Fin (m + 2),
          |∑ t : Fin T,
            (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)| := by
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ L := fun a => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a true).1, (hL a true).2, (hL a false).1, (hL a false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  have hpt : ∀ t : Fin T,
      tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (hyp t) (y t) ≤
        (2 * L / (m + 1 : ℚ)) +
        ∑ k : Fin (m + 2),
          tentWeight m k (p t) * (y t - p t) * (Δ (br (gridPt m k)) - Δ (hyp t)) := fun t => by
    have haff : affLoss ℓ (hyp t) (y t) =
        ∑ k : Fin (m + 2), tentWeight m k (p t) * affLoss ℓ (hyp t) (y t) := by
      rw [← Finset.sum_mul, tentWeight_sum_one m (hp t).1 (hp t).2, one_mul]
    unfold tentBayesLoss
    rw [haff, ← Finset.sum_sub_distrib]
    have hdisc : (2 * L / (m + 1 : ℚ)) =
        ∑ k : Fin (m + 2), (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) := by
      have h1 :
          ∑ k : Fin (m + 2), (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) =
          (∑ k : Fin (m + 2), tentWeight m k (p t)) * (2 * L / (m + 1 : ℚ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, tentWeight_sum_one m (hp t).1 (hp t).2, one_mul]
    rw [hdisc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hopt : affLoss ℓ (br (gridPt m k)) (gridPt m k) ≤
        affLoss ℓ (hyp t) (gridPt m k) := hbr k (hyp t)
    have h1 := affLoss_sub ℓ (br (gridPt m k)) (y t) (gridPt m k)
    have h2 := affLoss_sub ℓ (hyp t) (y t) (gridPt m k)
    have hsplit_loss :
        affLoss ℓ (br (gridPt m k)) (y t) - affLoss ℓ (hyp t) (y t) ≤
          (y t - p t) * (Δ (br (gridPt m k)) - Δ (hyp t)) +
          (p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hyp t)) := by
      dsimp only [Δ]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsplit_loss (tentWeight_nonneg m k (p t))
    have hsnap :
        tentWeight m k (p t) * ((p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hyp t))) ≤
          (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) := by
      calc tentWeight m k (p t) * ((p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hyp t)))
          ≤ |tentWeight m k (p t) * ((p t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hyp t)))| :=
            le_abs_self _
        _ = tentWeight m k (p t) * |p t - gridPt m k| * |Δ (br (gridPt m k)) - Δ (hyp t)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (tentWeight_nonneg m k (p t)), mul_assoc]
        _ ≤ (tentWeight m k (p t) / (m + 1 : ℚ)) * (2 * L) :=
            mul_le_mul (tentWeight_mul_abs_sub_gridPt_le m k (p t)) (hΔ_diff _ _)
              (abs_nonneg _) (div_nonneg (tentWeight_nonneg m k (p t)) (by positivity))
    linarith
  have hreorg :
      ∑ t : Fin T, ∑ k : Fin (m + 2),
          tentWeight m k (p t) * (y t - p t) * (Δ (br (gridPt m k)) - Δ (hyp t)) =
      ∑ a : A, ∑ k : Fin (m + 2),
          (Δ (br (gridPt m k)) - Δ a) *
            (∑ t : Fin T,
              (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) := by
    have hinner :
        ∑ t : Fin T, ∑ k : Fin (m + 2),
            tentWeight m k (p t) * (y t - p t) * (Δ (br (gridPt m k)) - Δ (hyp t)) =
        ∑ t : Fin T, ∑ k : Fin (m + 2), ∑ a : A,
            (Δ (br (gridPt m k)) - Δ a) *
              ((if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
      have hite :
          ∑ a : A,
              (Δ (br (gridPt m k)) - Δ a) *
                ((if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) =
          ∑ a : A, if a = hyp t then
            (Δ (br (gridPt m k)) - Δ a) * (tentWeight m k (p t) * (y t - p t)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = hyp t
        · subst ha; simp
        · have ha' : hyp t ≠ a := Ne.symm ha
          simp [ha, ha']
      rw [hite, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hinner]
    calc ∑ t : Fin T, ∑ k : Fin (m + 2), ∑ a : A,
            (Δ (br (gridPt m k)) - Δ a) *
              ((if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t))
        = ∑ t : Fin T, ∑ a : A, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) *
              ((if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : A, ∑ t : Fin T, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) *
              ((if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) :=
          Finset.sum_comm
      _ = ∑ a : A, ∑ k : Fin (m + 2), ∑ t : Fin T,
            (Δ (br (gridPt m k)) - Δ a) *
              ((if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  calc ∑ t : Fin T, (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (hyp t) (y t))
      ≤ ∑ t : Fin T,
          ((2 * L / (m + 1 : ℚ)) +
            ∑ k : Fin (m + 2),
              tentWeight m k (p t) * (y t - p t) * (Δ (br (gridPt m k)) - Δ (hyp t))) :=
        Finset.sum_le_sum fun t _ => hpt t
    _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ a : A, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) *
              (∑ t : Fin T,
                (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm (T : ℚ), hreorg]
    _ ≤ (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          2 * L * ∑ a : A, ∑ k : Fin (m + 2),
            |∑ t : Fin T,
              (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)| := by
        have herr :
            ∑ a : A, ∑ k : Fin (m + 2),
                (Δ (br (gridPt m k)) - Δ a) *
                  (∑ t : Fin T,
                    (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)) ≤
            2 * L * ∑ a : A, ∑ k : Fin (m + 2),
                |∑ t : Fin T,
                  (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          calc (Δ (br (gridPt m k)) - Δ a) *
                  (∑ t : Fin T,
                    (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t))
              ≤ |(Δ (br (gridPt m k)) - Δ a) *
                  (∑ t : Fin T,
                    (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t))| :=
                le_abs_self _
            _ = |Δ (br (gridPt m k)) - Δ a| *
                  |∑ t : Fin T,
                    (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)| :=
                abs_mul _ _
            _ ≤ (2 * L) *
                  |∑ t : Fin T,
                    (if hyp t = a then (1 : ℚ) else 0) * tentWeight m k (p t) * (y t - p t)| :=
                mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
        linarith

/-- **FLAGSHIP PERFORMATIVE OMNIPREDICTION THEOREM (`performative_omniprediction_rat`)**:
For **EVERY** performative environment `Y : ℕ → ℚ → ℚ` (zero Lipschitz assumption!), **EVERY**
bounded group family `g : ι → ℕ → ℚ`, **EVERY** finite action set `A`, **EVERY** `[0, L]`-bounded
loss `ℓ : A → Bool → ℚ`, and **EVERY** grid Bayes rule `br`, the tent-randomized Bayes decision
under `p_t = perfMultiCalForecast g m Y t` achieves simultaneously:
1. **Sharp Subgroup Fixed-Action Performative Regret** (for every group `i : ι` and every
   comparator action `a : A`):
   `∑ t : Fin T, g i t * (tentBayesLoss m ℓ br (p_t) (Y t (p_t)) - affLoss ℓ a (Y t (p_t)))`
   `  ≤ (2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`
   (and hence also `≤ (2 * L / (m + 1)) * T + 2 * L * |A| * ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`),
2. **Hypothesis-Class Performative Regret** (for every hypothesis `hyp : ℕ → A` whose action
   indicators lie in `g` via `idx : A → ι`):
   `∑ t : Fin T, (tentBayesLoss m ℓ br (p_t) (Y t (p_t)) - affLoss ℓ (hyp t) (Y t (p_t)))`
   `  ≤ (2 * L / (m + 1)) * T + 2 * L * |A| * ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`! -/
theorem performative_omniprediction_rat
    {A : Type*} [Fintype A] [DecidableEq A]
    {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    (m : ℕ)
    {Y : ℕ → ℚ → ℚ} (hY : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1)
    (T : ℕ)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    let p := perfMultiCalForecast g m Y
    let R := ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ))
    (∀ (i : ι) (a : A),
      ∑ t : Fin T,
          g i t.1 * (tentBayesLoss m ℓ br (p t.1) (Y t.1 (p t.1)) - affLoss ℓ a (Y t.1 (p t.1))) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R) ∧
    (∀ (i : ι) (a : A),
      ∑ t : Fin T,
          g i t.1 * (tentBayesLoss m ℓ br (p t.1) (Y t.1 (p t.1)) - affLoss ℓ a (Y t.1 (p t.1))) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * (Fintype.card A : ℚ) * R) ∧
    (∀ (hyp : ℕ → A) (idx : A → ι),
      (∀ a t, g (idx a) t = hypIndicator hyp a t) →
      ∑ t : Fin T,
          (tentBayesLoss m ℓ br (p t.1) (Y t.1 (p t.1)) - affLoss ℓ (hyp t.1) (Y t.1 (p t.1))) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * (Fintype.card A : ℚ) * R) := by
  intro p R
  have hmc := (performative_defensive_multicalibration_rat hg m hY T).2.2
  have hgrp : ∀ (i : ι) (a : A),
      ∑ t : Fin T,
          g i t.1 * (tentBayesLoss m ℓ br (p t.1) (Y t.1 (p t.1)) - affLoss ℓ a (Y t.1 (p t.1))) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R := fun i a => by
    have hL0 : 0 ≤ L := le_trans (hL a true).1 (hL a true).2
    have hred := tentBayes_group_regret_le_l1 m T
      (fun t => g i t.1) (fun t => hg i t.1)
      (fun t => p t.1) (fun t => Y t.1 (p t.1))
      (fun t => perfMultiCalForecast_in_unit g m Y t.1)
      ℓ hL br hbr a
    have hl1 := hmc i
    have hmul :
        2 * L * (∑ k : Fin (m + 2),
          |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ≤
        2 * L * R :=
      mul_le_mul_of_nonneg_left hl1 (by linarith)
    linarith
  refine ⟨hgrp, fun i a => ?_, fun hyp idx hidx => ?_⟩
  · have hL0 : 0 ≤ L := le_trans (hL a true).1 (hL a true).2
    have hR0 : 0 ≤ R := (ratCeilSqrt_pos _).le
    have hcard_ge : (1 : ℚ) ≤ (Fintype.card A : ℚ) := by
      have : Nonempty A := ⟨a⟩
      exact_mod_cast Fintype.card_pos (α := A)
    have h1 := hgrp i a
    have hscale : 2 * L * R ≤ 2 * L * (Fintype.card A : ℚ) * R := by
      have : 2 * L * R * 1 ≤ 2 * L * R * (Fintype.card A : ℚ) :=
        mul_le_mul_of_nonneg_left hcard_ge (by nlinarith)
      linarith
    linarith
  · rcases isEmpty_or_nonempty A with hEmpty | hNE
    · have hT0 : T = 0 := by
        by_contra hne
        exact hEmpty.false (hyp 0)
      subst hT0
      simp
    · obtain ⟨a₀⟩ := hNE
      have hL0 : 0 ≤ L := le_trans (hL a₀ true).1 (hL a₀ true).2
      have hred := tentBayes_hyp_regret_le_l1 m T
        (fun t => p t.1) (fun t => Y t.1 (p t.1))
        (fun t => perfMultiCalForecast_in_unit g m Y t.1)
        (fun t => hyp t.1) ℓ hL br hbr
      have hsum :
          ∑ a : A, ∑ k : Fin (m + 2),
              |∑ t : Fin T,
                (if hyp t.1 = a then (1 : ℚ) else 0) * tentWeight m k (p t.1) *
                  (Y t.1 (p t.1) - p t.1)| ≤
            (Fintype.card A : ℚ) * R := by
        calc ∑ a : A, ∑ k : Fin (m + 2),
                |∑ t : Fin T,
                  (if hyp t.1 = a then (1 : ℚ) else 0) * tentWeight m k (p t.1) *
                    (Y t.1 (p t.1) - p t.1)|
            = ∑ a : A, ∑ k : Fin (m + 2),
                |∑ t : Fin T,
                  g (idx a) t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [hidx a t.1]; rfl
          _ ≤ ∑ _a : A, R := Finset.sum_le_sum fun a _ => hmc (idx a)
          _ = (Fintype.card A : ℚ) * R := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 2 * L)
      linarith

/-- **Explicit Finite-`T` Vanishing Average Performative Omniprediction Corollary
(`performative_eps_omnipredictor_rat`)**:
Given ANY finite hypothesis class `ℋ : H → ℕ → A`, ANY loss bound `L`, and ANY target accuracy
`ε > 0`, there exist explicit rational grid size `m` and horizon `T₀ > 0` such that for **EVERY**
performative environment `Y` (zero Lipschitz assumption!), **EVERY** `T ≥ T₀`, **EVERY**
`hHyp : H`, **EVERY** `[0, L]`-bounded loss `ℓ`, and **EVERY** grid Bayes rule `br`, average
performative omniprediction regret is at most `ε`! -/
theorem performative_eps_omnipredictor_rat
    {H A : Type*} [Fintype H] [Fintype A] [DecidableEq A]
    (ℋ : H → ℕ → A) {L ε : ℚ} (hε : 0 < ε) :
    let g : H × A → ℕ → ℚ := fun ha t => hypIndicator (ℋ ha.1) ha.2 t
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (Y : ℕ → ℚ → ℚ), (∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) →
        ∀ T ≥ T₀, ∀ (hHyp : H) (ℓ : A → Bool → ℚ),
          (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
          ∀ (br : ℚ → A),
            (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
            (∑ t : Fin T,
              (tentBayesLoss m ℓ br (perfMultiCalForecast g m Y t.1)
                  (Y t.1 (perfMultiCalForecast g m Y t.1)) -
                affLoss ℓ (ℋ hHyp t.1) (Y t.1 (perfMultiCalForecast g m Y t.1)))) / (T : ℚ) ≤
              ε := by
  intro g
  have hg : ∀ ha t, 0 ≤ g ha t ∧ g ha t ≤ 1 := fun ha t => hypIndicator_bounds (ℋ ha.1) ha.2 t
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * L / ε)
  have hm_disc : 2 * L / (m + 1 : ℚ) ≤ ε / 2 := by
    have h1 : 4 * L < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let C : ℚ := (2 * L * (Fintype.card A : ℚ)) ^ 2 *
    (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ)))
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (4 * C / ε ^ 2)
  refine ⟨m, T₀ + 1, Nat.succ_pos T₀, fun Y hY T hT hHyp ℓ hL br hbr => ?_⟩
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 ≤ L := le_trans (hL (ℋ hHyp 0) true).1 (hL (ℋ hHyp 0) true).2
  have hmc_sq := (performative_defensive_multicalibration_rat hg m hY T).2.1
  set p := perfMultiCalForecast g m Y
  have hred := tentBayes_hyp_regret_le_l1 m T
    (fun t => p t.1) (fun t => Y t.1 (p t.1))
    (fun t => perfMultiCalForecast_in_unit g m Y t.1)
    (fun t => ℋ hHyp t.1) ℓ hL br hbr
  set S : ℚ := 2 * L * ∑ a : A, ∑ k : Fin (m + 2),
    |∑ t : Fin T, g (hHyp, a) t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|
  have hred_eq :
      ∑ t : Fin T, (tentBayesLoss m ℓ br (p t.1) (Y t.1 (p t.1)) -
          affLoss ℓ (ℋ hHyp t.1) (Y t.1 (p t.1))) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) + S := by
    simpa only [S, g, hypIndicator] using hred
  have hS_nn : 0 ≤ S :=
    mul_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hS_sq : S ^ 2 ≤ C * (T : ℚ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset A)
      (fun a => ∑ k : Fin (m + 2),
        |∑ t : Fin T, g (hHyp, a) t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|)
    rw [Finset.card_univ] at hcs
    have hsum_sq :
        ∑ a : A, (∑ k : Fin (m + 2),
          |∑ t : Fin T, g (hHyp, a) t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ^ 2 ≤
        (Fintype.card A : ℚ) *
          (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ)) * (T : ℚ)) := by
      calc _ ≤ ∑ _a : A, (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ)) * (T : ℚ)) :=
            Finset.sum_le_sum fun a _ => hmc_sq (hHyp, a)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 :
        (∑ a : A, ∑ k : Fin (m + 2),
          |∑ t : Fin T, g (hHyp, a) t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ^ 2 ≤
        (Fintype.card A : ℚ) ^ 2 *
          (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ)) * (T : ℚ)) := by
      calc _ ≤ (Fintype.card A : ℚ) *
              ((Fintype.card A : ℚ) *
                (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ)) * (T : ℚ))) :=
            le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
        _ = _ := by ring
    dsimp only [S, C]
    rw [mul_pow]
    calc (2 * L) ^ 2 *
            (∑ a : A, ∑ k : Fin (m + 2),
              |∑ t : Fin T,
                g (hHyp, a) t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ^ 2
        ≤ (2 * L) ^ 2 *
            ((Fintype.card A : ℚ) ^ 2 *
              (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ)) * (T : ℚ))) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := by ring
  have hT_gt : 4 * C / ε ^ 2 < (T : ℚ) := by
    have hlt : (T₀ : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : T₀ < T)
    linarith
  have hC_le : C * (T : ℚ) ≤ (ε / 2 * (T : ℚ)) ^ 2 := by
    have h1 : 4 * C < (T : ℚ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hT_gt
    nlinarith
  have hεT_nn : 0 ≤ ε / 2 * (T : ℚ) := by positivity
  have hS_le : S ≤ ε / 2 * (T : ℚ) := by nlinarith
  rw [div_le_iff₀ hTpos]
  have hdiscT : (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤ ε / 2 * (T : ℚ) :=
    mul_le_mul_of_nonneg_right hm_disc hTpos.le
  linarith

/-- **Stochastic Performative `1 - δ` High-Probability Omniprediction Theorem
(`performative_stoch_omniprediction_high_prob_rat`)**:
On the single universal `1 - δ` trajectory event `perfStochGoodTraj g m Y δ T`, simultaneously for
EVERY action set `A`, EVERY `[0, L]`-bounded loss `ℓ`, EVERY grid Bayes rule `br`, EVERY group
`i : ι`, and EVERY comparator action `a : A`, BOTH realized binary performative regret AND latent
performative-mean regret are bounded by
`(2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * ((4 * (1 + |ι|) * T) / δ))`! -/
theorem performative_stoch_omniprediction_high_prob_rat.{u, v}
    {ι : Type u} [Fintype ι]
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {δ : ℚ} (hδ : 0 < δ) (T : ℕ) :
    let R : ℚ :=
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)) / δ))
    (1 - δ ≤ ∑ h ∈ perfStochGoodTraj g m Y δ T, perfPathProb g m Y T h) ∧
    (∀ h ∈ perfStochGoodTraj g m Y δ T,
      ∀ {A : Type v} (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
        ∀ (br : ℚ → A), (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
        ∀ (i : ι) (a : A),
          ((∑ t : Fin T,
              let pref := pathPrefix (Nat.le_of_lt t.2) h
              let p := perfStochForecast g m t.1 pref
              g i t.1 pref * (tentBayesLoss m ℓ br p (boolToRat (h t)) -
                affLoss ℓ a (boolToRat (h t)))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R) ∧
          ((∑ t : Fin T,
              let pref := pathPrefix (Nat.le_of_lt t.2) h
              let p := perfStochForecast g m t.1 pref
              g i t.1 pref * (tentBayesLoss m ℓ br p (Y t.1 pref p) -
                affLoss ℓ a (Y t.1 pref p))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R)) := by
  intro R
  refine ⟨perfStochGoodTraj_prob_ge hg m hY hδ T, fun h hh A ℓ L hL br hbr i a => ?_⟩
  have hL0 : 0 ≤ L := le_trans (hL a true).1 (hL a true).2
  rcases perfStochGoodTraj_group_l1_bounds hh i with ⟨hl1_real, hl1_mean⟩
  constructor
  · have hred := tentBayes_group_regret_le_l1 m T
      (fun t => g i t.1 (pathPrefix (Nat.le_of_lt t.2) h))
      (fun t => hg i t.1 _)
      (fun t => perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h))
      (fun t => boolToRat (h t))
      (fun t => perfStochForecast_in_unit g m t.1 _)
      ℓ hL br hbr a
    have hmul : 2 * L * (∑ k : Fin (m + 2), |perfStochRealizedErr g m T h i k|) ≤ 2 * L * R :=
      mul_le_mul_of_nonneg_left hl1_real (by linarith)
    unfold perfStochRealizedErr at hmul
    dsimp only at hmul ⊢
    linarith
  · have hred := tentBayes_group_regret_le_l1 m T
      (fun t => g i t.1 (pathPrefix (Nat.le_of_lt t.2) h))
      (fun t => hg i t.1 _)
      (fun t => perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h))
      (fun t => Y t.1 (pathPrefix (Nat.le_of_lt t.2) h)
        (perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h)))
      (fun t => perfStochForecast_in_unit g m t.1 _)
      ℓ hL br hbr a
    have hmul : 2 * L * (∑ k : Fin (m + 2), |perfStochMeanErr g m Y T h i k|) ≤ 2 * L * R :=
      mul_le_mul_of_nonneg_left hl1_mean (by linarith)
    unfold perfStochMeanErr at hmul
    dsimp only at hmul ⊢
    linarith

/-! ### §3.2 Constructive `ℚ`-Exact Performative Equilibrium & Anti-Goodhart Stability -/

/-- `pStar ∈ [0, 1]` is an **`ε`-Performative Equilibrium** of performative map `Y : ℚ → ℚ` if
`|Y pStar - pStar| ≤ ε`. -/
def IsEpsPerfEquilibrium (Y : ℚ → ℚ) (ε pStar : ℚ) : Prop :=
  0 ≤ pStar ∧ pStar ≤ 1 ∧ |Y pStar - pStar| ≤ ε

/-- Computable `N`-step 1D rational bisection approximation to a performative fixed point of `Y`:
applies `DefensiveLI.bisectForecast` to `f(p) = Y(p) - p`. ZERO `ℝ`, ZERO Brouwer! -/
def perfFixedPoint (Y : ℚ → ℚ) (N : ℕ) : ℚ :=
  bisectForecast (fun p => Y p - p) N

/-- Computable rational `ε`-performative equilibrium witness for any `K`-Lipschitz performative
map `Y : [0, 1] → [0, 1]` and any `ε > 0`. -/
def perfFixedPointFor (Y : ℚ → ℚ) (K ε : ℚ) : ℚ :=
  perfFixedPoint Y (bisectStepsFor (K + 1) ε)

/-- If `Y` is `K`-Lipschitz on `[0, 1]`, then `f(p) = Y(p) - p` is `(K + 1)`-Lipschitz
on `[0, 1]`. -/
theorem perfEqMap_lip {Y : ℚ → ℚ} {K : ℚ} (hK : IsLipschitzOnUnit Y K) :
    IsLipschitzOnUnit (fun p => Y p - p) (K + 1) := by
  intro x y hx0 hx1 hy0 hy1
  have hYlip := hK x y hx0 hx1 hy0 hy1
  have hrew : (Y x - x) - (Y y - y) = (Y x - Y y) - (x - y) := by ring
  have htri := abs_sub (Y x - Y y) (x - y)
  rw [hrew]
  linarith

/-- **CONSTRUCTIVE `ℚ`-EXACT PERFORMATIVE EQUILIBRIUM THEOREM
(`performative_fixed_point_exists_rat`)**:
For **ANY** `K`-Lipschitz performative map `Y : ℚ → ℚ` mapping `[0, 1] → [0, 1]`:
1. After `N` bisection steps, the computable rational point `p_N = perfFixedPoint Y N` lies in
   `[0, 1]` and satisfies `|Y(p_N) - p_N| ≤ (K + 1) / 2^N`, AND
2. For **EVERY** `ε > 0`, the explicit computable witness `p* = perfFixedPointFor Y K ε` is an
   `ε`-performative equilibrium (`0 ≤ p* ≤ 1 ∧ |Y(p*) - p*| ≤ ε`) — ZERO `ℝ`, ZERO Brouwer! -/
theorem performative_fixed_point_exists_rat {Y : ℚ → ℚ} {K : ℚ}
    (hY : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y p ∧ Y p ≤ 1)
    (hK : IsLipschitzOnUnit Y K) :
    (∀ N : ℕ, IsEpsPerfEquilibrium Y ((K + 1) / (2 : ℚ) ^ N) (perfFixedPoint Y N)) ∧
    (∀ {ε : ℚ}, 0 < ε → IsEpsPerfEquilibrium Y ε (perfFixedPointFor Y K ε)) := by
  have h0 : 0 ≤ (fun p => Y p - p) 0 := by
    have hY0 := (hY 0 le_rfl (by norm_num)).1
    dsimp only; linarith
  have h1 : (fun p => Y p - p) 1 ≤ 0 := by
    have hY1 := (hY 1 (by norm_num) le_rfl).2
    dsimp only; linarith
  have hlip := perfEqMap_lip hK
  have hrate : ∀ N : ℕ, IsEpsPerfEquilibrium Y ((K + 1) / (2 : ℚ) ^ N) (perfFixedPoint Y N) :=
    fun N => by
      refine ⟨(bisectZero_in_unit _ N).1, (bisectZero_in_unit _ N).2, ?_⟩
      exact bisectZero_abs_le (fun p => Y p - p) hlip h0 h1 N
  refine ⟨hrate, fun {ε} hε => ?_⟩
  rcases hrate (bisectStepsFor (K + 1) ε) with ⟨hp0, hp1, habs⟩
  exact ⟨hp0, hp1, le_trans habs (div_two_pow_bisectStepsFor_le (K + 1) hε)⟩

/-- **PERFORMATIVE STABILITY / ANTI-GOODHART THEOREM (`performative_stable_no_goodhart_spiral`)**:
At **ANY** `ε`-performative equilibrium `p* ∈ [0, 1]` (`|Y(p*) - p*| ≤ ε`), for **EVERY** action
set `A`, **EVERY** `[0, L]`-bounded loss `ℓ : A → Bool → ℚ`, **EVERY** Bayes-optimal decision `a*`
at `p*` (`IsBayesAct ℓ p* a*`), and **EVERY** retraining candidate action `a : A`:
`affLoss ℓ a* (Y p*) ≤ affLoss ℓ a (Y p*) + 2 * L * ε`!
Retraining on the performative distribution `Y(p*)` induced by deploying `a*` cannot improve loss
by more than `2 * L * ε` (and `0` at an exact equilibrium `ε = 0`) — terminating Goodhart
retraining spirals! -/
theorem performative_stable_no_goodhart_spiral {A : Type*}
    {Y : ℚ → ℚ} {ε pStar : ℚ} (heq : IsEpsPerfEquilibrium Y ε pStar)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    {aStar : A} (hbayes : IsBayesAct ℓ pStar aStar) (a : A) :
    affLoss ℓ aStar (Y pStar) ≤ affLoss ℓ a (Y pStar) + 2 * L * ε := by
  have hopt : affLoss ℓ aStar pStar ≤ affLoss ℓ a pStar := hbayes a
  have h1 := affLoss_sub ℓ aStar (Y pStar) pStar
  have h2 := affLoss_sub ℓ a (Y pStar) pStar
  have hΔ_abs : ∀ a' : A, |ℓ a' true - ℓ a' false| ≤ L := fun a' => by
    rw [abs_le]
    constructor <;> linarith [(hL a' true).1, (hL a' true).2, (hL a' false).1, (hL a' false).2]
  have hΔ_diff : |(ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)| ≤ 2 * L := by
    calc |(ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)|
        ≤ |ℓ aStar true - ℓ aStar false| + |ℓ a true - ℓ a false| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs aStar) (hΔ_abs a)
      _ = 2 * L := by ring
  have hL0 : 0 ≤ L := le_trans (hL a true).1 (hL a true).2
  have herr :
      (Y pStar - pStar) * ((ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)) ≤
        2 * L * ε := by
    calc (Y pStar - pStar) * ((ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false))
        ≤ |(Y pStar - pStar) * ((ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false))| :=
          le_abs_self _
      _ = |Y pStar - pStar| * |(ℓ aStar true - ℓ aStar false) - (ℓ a true - ℓ a false)| :=
          abs_mul _ _
      _ ≤ ε * (2 * L) := mul_le_mul heq.2.2 hΔ_diff (abs_nonneg _) (le_trans (abs_nonneg _) heq.2.2)
      _ = 2 * L * ε := by ring
  linarith

/-- **End-to-End Constructive Performative Stability (`constructive_performative_stability_rat`)**:
Composes `performative_fixed_point_exists_rat` and `performative_stable_no_goodhart_spiral`:
for ANY `K`-Lipschitz performative map `Y : [0, 1] → [0, 1]` and ANY `ε > 0`, the computable
rational equilibrium `p* = perfFixedPointFor Y K ε` simultaneously stabilizes EVERY `[0, L]`-bounded
downstream decision problem against Goodhart retraining up to `2 * L * ε`! -/
theorem constructive_performative_stability_rat {Y : ℚ → ℚ} {K ε : ℚ}
    (hY : ∀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y p ∧ Y p ≤ 1)
    (hK : IsLipschitzOnUnit Y K) (hε : 0 < ε) :
    let pStar := perfFixedPointFor Y K ε
    IsEpsPerfEquilibrium Y ε pStar ∧
    ∀ {A : Type*} (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
      ∀ {aStar : A}, IsBayesAct ℓ pStar aStar →
      ∀ a : A, affLoss ℓ aStar (Y pStar) ≤ affLoss ℓ a (Y pStar) + 2 * L * ε := by
  intro pStar
  have heq := (performative_fixed_point_exists_rat hY hK).2 hε
  exact ⟨heq, fun ℓ _ hL _ hbayes a =>
    performative_stable_no_goodhart_spiral heq ℓ hL hbayes a⟩

end PerformativeOmniprediction

/-! ## §4 Kernel-Verified Concrete Rational Benchmark (`bench_performative_liar_vs_defensive`) -/

section Benchmarks

/-- **Kernel-Verified Performative Liar vs. Defensive Omniprediction Benchmark
(`bench_performative_liar_vs_defensive`)**:
On the canonical anti-inductive performative map `Y(p) = antiInductiveMap p = 1 - p` (`m = 1`,
grid `{0, 1/2, 1}`, constant group `g () t = 1`, horizon `T = 4`, `zeroOneLoss` with `L = 1`),
verifies directly in Lean's kernel:
1. **Greedy performative ERM failure**: oscillates `0, 1, 0, 1` with exact total absolute error
   `= 4`, zero aggregate signed error `= 0`, bin-0 error `= 2`, bin-1 error `= -2`, exact linear
   decision regret `= 2` against `p* = 1 / 2`, and Brier regret `= 4`,
2. **Performative Defensive Omnipredictor**: achieves exact squared multicalibration potential
   `≤ 12`, `L1` multicalibration error `≤ 7`, and performative omniprediction regret `≤ 18` against
   EVERY comparator action `a : Bool` on `zeroOneLoss`, AND
3. **Constructive Exact `0`-Performative Equilibrium & Zero Goodhart Retraining Gap**:
   1-step bisection computes `perfFixedPoint antiInductiveMap 1 = 1 / 2` exactly, satisfying
   `IsEpsPerfEquilibrium antiInductiveMap 0 (1 / 2)` with ZERO Goodhart retraining gap for EVERY
   `[0, L]`-bounded loss `ℓ` and EVERY comparator action `a`! -/
theorem bench_performative_liar_vs_defensive :
    let Y : ℕ → ℚ → ℚ := fun _ p => antiInductiveMap p
    let g : Unit → ℕ → ℚ := fun _ _ => 1
    let pERM := greedyPerfPred antiInductiveMap
    let pDef := perfMultiCalForecast g 1 Y
    -- 1. Greedy ERM oscillates 0, 1, 0, 1 with linear bin-calibration error & linear regret
    (pERM 0 = 0 ∧ pERM 1 = 1 ∧ pERM 2 = 0 ∧ pERM 3 = 1) ∧
    (∑ t : Fin 4, |antiInductiveMap (pERM t.1) - pERM t.1| = 4) ∧
    (∑ t : Fin 4, (antiInductiveMap (pERM t.1) - pERM t.1) = 0) ∧
    (∑ t : Fin 4, (if pERM t.1 = 0 then (1 : ℚ) else 0) *
      (antiInductiveMap (pERM t.1) - pERM t.1) = 2) ∧
    (∑ t : Fin 4, (if pERM t.1 = 1 then (1 : ℚ) else 0) *
      (antiInductiveMap (pERM t.1) - pERM t.1) = -2) ∧
    (∑ t : Fin 4,
        (affLoss zeroOneLoss (zeroOneBR (pERM t.1)) (antiInductiveMap (pERM t.1)) -
          affLoss zeroOneLoss (zeroOneBR (1 / 2)) (antiInductiveMap (1 / 2))) = 2) ∧
    -- 2. Performative Defensive Omnipredictor satisfies exact O(√T) multicalibration & regret
    (∑ i : Unit, ∑ k : Fin 3,
        (∑ t : Fin 4, g i t.1 * tentWeight 1 k (pDef t.1) *
          (Y t.1 (pDef t.1) - pDef t.1)) ^ 2 ≤ 12) ∧
    (∑ k : Fin 3,
        |∑ t : Fin 4, g () t.1 * tentWeight 1 k (pDef t.1) *
          (Y t.1 (pDef t.1) - pDef t.1)| ≤ 7) ∧
    (∀ a : Bool,
      ∑ t : Fin 4,
          g () t.1 * (tentBayesLoss 1 zeroOneLoss zeroOneBR (pDef t.1) (Y t.1 (pDef t.1)) -
            affLoss zeroOneLoss a (Y t.1 (pDef t.1))) ≤ 18) ∧
    -- 3. Constructive 1-step bisection equilibrium p* = 1/2 with ZERO Goodhart retraining gap
    (perfFixedPoint antiInductiveMap 1 = 1 / 2) ∧
    IsEpsPerfEquilibrium antiInductiveMap 0 (1 / 2) ∧
    (∀ {A : Type} (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
      ∀ {aStar : A}, IsBayesAct ℓ (1 / 2) aStar →
      ∀ a : A, affLoss ℓ aStar (antiInductiveMap (1 / 2)) ≤
        affLoss ℓ a (antiInductiveMap (1 / 2))) := by
  intro Y g pERM pDef
  have herm4 := greedy_erm_fails_performative_linear_regret 4
  rcases herm4 with ⟨_, habs, hsgn, hbin0, hbin1, hdec, _⟩
  have htraj : pERM 0 = 0 ∧ pERM 1 = 1 ∧ pERM 2 = 0 ∧ pERM 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [pERM, greedyPerfPred, antiInductiveMap]
  have hg : ∀ (i : Unit) (t : ℕ), 0 ≤ g i t ∧ g i t ≤ 1 := fun _ _ => by norm_num [g]
  have hY : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1 := fun _ _ hp0 hp1 =>
    antiInductiveMap_in_unit hp0 hp1
  have hmc := performative_defensive_multicalibration_rat hg 1 hY 4
  have hsqrt36 : ratCeilSqrt 36 = 7 := by
    unfold ratCeilSqrt
    have hceil : ⌈(36 : ℚ)⌉₊ = 36 := by norm_num
    have hsq : Nat.sqrt 36 = 6 := by
      have hlt : Nat.sqrt 36 < 7 := Nat.sqrt_lt.mpr (by norm_num)
      have hge : 6 ≤ Nat.sqrt 36 := Nat.le_sqrt.mpr (by norm_num)
      omega
    rw [hceil, hsq]
    norm_num
  have h36 : ((1 + 2 : ℕ) : ℚ) * (2 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ) = 36 := by
    norm_num
  have h12 : (2 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ) = 12 := by norm_num
  have hl2 :
      ∑ i : Unit, ∑ k : Fin 3,
          (∑ t : Fin 4, g i t.1 * tentWeight 1 k (pDef t.1) *
            (Y t.1 (pDef t.1) - pDef t.1)) ^ 2 ≤ 12 := by
    have h := hmc.1
    rw [h12] at h
    exact h
  have hl1 :
      ∑ k : Fin 3,
          |∑ t : Fin 4, g () t.1 * tentWeight 1 k (pDef t.1) *
            (Y t.1 (pDef t.1) - pDef t.1)| ≤ 7 := by
    have h := hmc.2.2 ()
    rw [h36, hsqrt36] at h
    exact h
  have homni : ∀ a : Bool,
      ∑ t : Fin 4,
          g () t.1 * (tentBayesLoss 1 zeroOneLoss zeroOneBR (pDef t.1) (Y t.1 (pDef t.1)) -
            affLoss zeroOneLoss a (Y t.1 (pDef t.1))) ≤ 18 := fun a => by
    have h := (performative_omniprediction_rat hg 1 hY 4 zeroOneLoss zeroOneLoss_bounds
      zeroOneBR (fun k => zeroOneBR_isBayesAct (gridPt 1 k))).1 () a
    rw [h36, hsqrt36] at h
    have hnum : (2 * (1 : ℚ) / ((1 : ℕ) + 1 : ℚ)) * ((4 : ℕ) : ℚ) + 2 * (1 : ℚ) * 7 = 18 := by
      norm_num
    linarith
  have hbisect : perfFixedPoint antiInductiveMap 1 = 1 / 2 := by
    norm_num [perfFixedPoint, bisectForecast, bisectIter, bisectStep, antiInductiveMap]
  have heq0 : IsEpsPerfEquilibrium antiInductiveMap 0 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    norm_num [antiInductiveMap]
  have hstable :
      ∀ {A : Type} (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
        ∀ {aStar : A}, IsBayesAct ℓ (1 / 2) aStar →
        ∀ a : A, affLoss ℓ aStar (antiInductiveMap (1 / 2)) ≤
          affLoss ℓ a (antiInductiveMap (1 / 2)) := fun ℓ _ hL _ hbayes a => by
    have h := performative_stable_no_goodhart_spiral heq0 ℓ hL hbayes a
    linarith
  refine ⟨htraj, ?_, ?_, ?_, ?_, ?_, hl2, hl1, homni, hbisect, heq0, hstable⟩
  · simpa using habs
  · simpa using hsgn
  · simpa using hbin0
  · simpa using hbin1
  · rw [hdec]; norm_num

end Benchmarks

end Rati.LogicalInduction.PerformativeOmniprediction
