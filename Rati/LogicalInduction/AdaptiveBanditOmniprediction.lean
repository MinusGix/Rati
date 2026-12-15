/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.BanditOmniprediction

/-!
# High-Probability `1 - δ` Adaptive Label-Efficient Online Multicalibration & Omniprediction (`ℚ`)

This module develops **100% `ℝ`-free, `log`-free, `exp`-free, `Real.sqrt`-free** high-probability
`1 - δ` label-efficient online multicalibration and omniprediction against **genuinely adaptive
adversaries** purely over `ℚ`, extending `BanditOmniprediction.lean`, `BanditDefensiveLI.lean`,
and `Omniprediction.lean`:

## Architecture & Main Results

1. **§1 Adaptive Partial-Feedback Defensive Forecasting & Martingale `L²` Engine**:
   * Models a **fully adaptive adversary** whose round-`t` outcome
     `y : (t : ℕ) → (Fin t → Bool) → ℚ` (`y t h₀ ∈ [0, 1]`) and adaptive group indicators
     `g : ι → (t : ℕ) → (Fin t → Bool) → ℚ` (`g i t h₀ ∈ [0, 1]`) may depend arbitrarily on the
     complete history of past query outcomes `h₀ : Fin t → Bool` under Bernoulli query sampling
     `queryPathProb q T` (`γ ≤ q t ≤ 1`).
   * Proves exact adaptive query martingale-difference orthogonality over `queryPathProb q T`:
     - **`adaptQuery_martingale_mean_zero`**,
     - **`adaptQuery_martingale_second_moment_le`**, and
     - **`adaptQuery_vec_martingale_second_moment_le`** (vector-valued `L²` orthogonality).
   * Defines the adaptive tent-weighted defensive forecaster (`adaptMultiCalState`,
     `adaptMultiCalForecast`) reusing `BanditOmniprediction.tentWeight` and
     `DefensiveLI.defensiveForecast`, and proves:
     - **`adaptMultiCal_expected_pot_bound_rat`** (sharp `m`-independent potential bound
       `E_h[∑_{i, k} G_T(h)(i, k)^2] ≤ (2 + |ι| / γ) * T` via `tentWeight_sq_sum_le_one`),
     - **`adaptMultiCal_queryErr_mean_zero`** and **`adaptMultiCal_queryErr_l2_bound_rat`**
       (sharp `m`-independent query-sampling martingale `L²` bound
       `E_h[∑_{i, k} M_T(h)(i, k)^2] ≤ ((1 - γ) / γ) * |ι| * T`).

2. **§2 Simultaneous `1 - δ` High-Probability Adaptive Multicalibration (Zero Union-Bound Blowup)**:
   * Defines the **true realized** multicalibration error `adaptRealizedMultiCalErr` over ALL
     rounds `t < T` (including unqueried rounds!) and proves the exact pathwise decomposition
     `adaptRealizedMultiCalErr = adaptMultiCalState + adaptMultiCalQueryErr`.
   * Combines the potential bound and query-error `L²` bound via `(a + b)^2 ≤ 2 a^2 + 2 b^2` to
     prove **`adaptRealizedMultiCalErr_expected_l2_bound_rat`**:
     `E_h[∑_{i, k} (adaptRealizedMultiCalErr h i k)^2] ≤ 4 * (1 + |ι| / γ) * T`.
   * Applies a **single** `ℚ`-exact Markov inequality to prove
     **`adapt_bandit_multicalibration_high_prob_rat`**: with probability `≥ 1 - δ` over the query
     trajectory `h : Fin T → Bool` (with **ZERO** union-bound blowup in `m` or `|ι|`!):
     1. `∑_{i, k} (adaptRealizedMultiCalErr h i k)^2 ≤ (4 * (1 + |ι| / γ) * T) / δ`, AND
     2. Simultaneously for **EVERY** group `i : ι`,
        `(∑_k |adaptRealizedMultiCalErr h i k|)^2 ≤ (m + 2) * (4 * (1 + |ι| / γ) * T) / δ`
        and `∑_k |adaptRealizedMultiCalErr h i k| ≤ ratCeilSqrt (...)`.

3. **§3 Flagship `1 - δ` High-Probability Adaptive Label-Efficient Online Omniprediction**:
   * Defines the tent-randomized Bayes post-processing loss `tentBayesLoss m ℓ br p y` and the
     computable universal high-probability trajectory set `adaptGoodTraj g m q y γ δ T`.
   * Proves **`adapt_bandit_omniprediction_high_prob_rat`**: with probability `≥ 1 - δ`,
     **SIMULTANEOUSLY** on the same event `adaptGoodTraj` for **EVERY** action space `A`, **EVERY**
     `[0, L]`-bounded loss `ℓ : A → Bool → ℚ` (whose affine extension `affLoss ℓ a` is
     `L`-Lipschitz in `y`), **EVERY** grid Bayes rule `br`, **EVERY** group `i : ι`, **EVERY**
     fixed action `a : A`, and **EVERY** adaptive hypothesis `hyp` represented in `g`:
     - Subgroup fixed-action regret:
       `≤ (2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * (4 * (1 + |ι| / γ) * T) / δ)`,
     - Adaptive hypothesis-class regret:
       `≤ (2 * L / (m + 1)) * T + 2 * L * |A| * ratCeilSqrt ((m + 2) * (4 * (1 + |ι| / γ) * T) / δ)`
       purely over `ℚ`.
   * Also proves the direct `Finset.univ.filter` forms (`adapt_bandit_omniprediction_filter_rat`,
     `adapt_bandit_hyp_omniprediction_filter_rat`) and the explicit finite-`T` vanishing average
     regret corollary **`adapt_bandit_eps_omnipredictor_high_prob_rat`**.

4. **§4 Kernel-Verified Concrete Rational Benchmark (`bench_adapt_bandit_omniprediction_hp`)**:
   * Concrete genuinely adaptive adversary on `T = 2`, `m = 1`, `γ = 1 / 2`, `δ = 1 / 2` where
     both `y_1(h)` and `g i 1 h` genuinely depend on the prior query bit `h 0`, verifying
     adaptivity, `queryPathProb` normalization, potential & martingale `L²` bounds, and both
     `adapt_bandit_multicalibration_high_prob_rat` and `adapt_bandit_omniprediction_high_prob_rat`
     directly in Lean's kernel.
-/

namespace Rati.LogicalInduction.AdaptiveBanditOmniprediction

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.Online Rati.LogicalInduction.OnlineCalibration
  Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
  Rati.LogicalInduction.BanditDefensiveLI Rati.LogicalInduction.ContextualBanditLI
  Rati.LogicalInduction.BanditOmniprediction

/-! ## §1 Adaptive Partial-Feedback Defensive Forecasting & Martingale `L²` Engine -/

section AdaptiveQueryMartingale

/-- Cumulative sum of an adaptive martingale-difference sequence `D` along a binary query
trajectory `h : Fin T → Bool`. -/
def adaptQueryMartSum (D : (t : ℕ) → (Fin t → Bool) → Bool → ℚ)
    (T : ℕ) (h : Fin T → Bool) : ℚ :=
  ∑ t : Fin T, D t.1 (pathPrefix (Nat.le_of_lt t.2) h) (h t)

theorem adaptQueryMartSum_zero (D : (t : ℕ) → (Fin t → Bool) → Bool → ℚ)
    (h : Fin 0 → Bool) :
    adaptQueryMartSum D 0 h = 0 := by
  simp [adaptQueryMartSum]

theorem adaptQueryMartSum_snoc (D : (t : ℕ) → (Fin t → Bool) → Bool → ℚ)
    (T : ℕ) (h₀ : Fin T → Bool) (b : Bool) :
    adaptQueryMartSum D (T + 1) (Fin.snoc h₀ b) =
      adaptQueryMartSum D T h₀ + D T h₀ b := by
  unfold adaptQueryMartSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hp : pathPrefix (Nat.le_of_lt (Fin.castSucc t).2) (Fin.snoc h₀ b) =
        pathPrefix (Nat.le_of_lt t.2) h₀ :=
      pathPrefix_snoc_of_le (Nat.le_of_lt t.2) h₀ b
    have hval : Fin.snoc (α := fun _ => Bool) h₀ b (Fin.castSucc t) = h₀ t := by simp
    rw [hp, hval]
    rfl
  · have hp : pathPrefix (Nat.le_of_lt (Fin.last T).2) (Fin.snoc h₀ b) = h₀ := by
      have h := pathPrefix_snoc_of_le (le_refl T) h₀ b
      rwa [pathPrefix_refl] at h
    have hval : Fin.snoc (α := fun _ => Bool) h₀ b (Fin.last T) = b := by simp
    rw [hp, hval]
    rfl

/-- **Exact Adaptive Query Martingale Zero-Mean (`adaptQuery_martingale_mean_zero`)**:
For any Bernoulli query schedule `q : ℕ → ℚ` and any adaptive increment `D` with conditional mean
`0` at every round and every prefix `h₀ : Fin t → Bool`, `E_h[adaptQueryMartSum D T h] = 0`. -/
theorem adaptQuery_martingale_mean_zero (q : ℕ → ℚ)
    {D : (t : ℕ) → (Fin t → Bool) → Bool → ℚ}
    (hmean : ∀ t (h₀ : Fin t → Bool), q t * D t h₀ true + (1 - q t) * D t h₀ false = 0)
    (T : ℕ) :
    ∑ h : Fin T → Bool, queryPathProb q T h * adaptQueryMartSum D T h = 0 := by
  induction T with
  | zero => simp [adaptQueryMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ h₀ : Fin T → Bool,
        ∑ b : Bool,
          queryPathProb q (T + 1) (Fin.snoc h₀ b) * adaptQueryMartSum D (T + 1) (Fin.snoc h₀ b) =
        queryPathProb q T h₀ * adaptQueryMartSum D T h₀ := fun h₀ => by
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc,
        adaptQueryMartSum_snoc, adaptQueryMartSum_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hm := hmean T h₀
      have halg :
          queryPathProb q T h₀ * q T * (adaptQueryMartSum D T h₀ + D T h₀ true) +
            queryPathProb q T h₀ * (1 - q T) * (adaptQueryMartSum D T h₀ + D T h₀ false) =
          queryPathProb q T h₀ * adaptQueryMartSum D T h₀ +
            queryPathProb q T h₀ * (q T * D T h₀ true + (1 - q T) * D T h₀ false) := by
        ring
      rw [halg, hm]
      ring
    simp_rw [hstep]
    exact ih

/-- **Adaptive Query Martingale `L²` Orthogonality (`adaptQuery_martingale_second_moment_le`)**:
If `D` is a conditional-mean-zero adaptive query martingale difference whose conditional second
moment is bounded by `σSq` at every round and prefix `h₀`, then
`E_h[(adaptQueryMartSum D T h)^2] ≤ σSq * T`. -/
theorem adaptQuery_martingale_second_moment_le {q : ℕ → ℚ}
    (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {D : (t : ℕ) → (Fin t → Bool) → Bool → ℚ}
    (hmean : ∀ t (h₀ : Fin t → Bool), q t * D t h₀ true + (1 - q t) * D t h₀ false = 0)
    {σSq : ℚ}
    (hvar : ∀ t (h₀ : Fin t → Bool),
      q t * (D t h₀ true) ^ 2 + (1 - q t) * (D t h₀ false) ^ 2 ≤ σSq)
    (T : ℕ) :
    ∑ h : Fin T → Bool, queryPathProb q T h * (adaptQueryMartSum D T h) ^ 2 ≤
      σSq * (T : ℚ) := by
  induction T with
  | zero => simp [adaptQueryMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ h₀ : Fin T → Bool,
        ∑ b : Bool,
          queryPathProb q (T + 1) (Fin.snoc h₀ b) *
            (adaptQueryMartSum D (T + 1) (Fin.snoc h₀ b)) ^ 2 ≤
        queryPathProb q T h₀ * ((adaptQueryMartSum D T h₀) ^ 2 + σSq) := fun h₀ => by
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc,
        adaptQueryMartSum_snoc, adaptQueryMartSum_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hexp :
          queryPathProb q T h₀ * q T * (adaptQueryMartSum D T h₀ + D T h₀ true) ^ 2 +
            queryPathProb q T h₀ * (1 - q T) * (adaptQueryMartSum D T h₀ + D T h₀ false) ^ 2 =
          queryPathProb q T h₀ *
            ((adaptQueryMartSum D T h₀) ^ 2 +
              2 * adaptQueryMartSum D T h₀ * (q T * D T h₀ true + (1 - q T) * D T h₀ false) +
              (q T * (D T h₀ true) ^ 2 + (1 - q T) * (D T h₀ false) ^ 2)) := by
        ring
      rw [hexp, hmean T h₀]
      refine mul_le_mul_of_nonneg_left ?_ (queryPathProb_nonneg hq01 T h₀)
      linarith [hvar T h₀]
    calc ∑ h₀ : Fin T → Bool, ∑ b : Bool,
          queryPathProb q (T + 1) (Fin.snoc h₀ b) *
            (adaptQueryMartSum D (T + 1) (Fin.snoc h₀ b)) ^ 2
        ≤ ∑ h₀ : Fin T → Bool, queryPathProb q T h₀ * ((adaptQueryMartSum D T h₀) ^ 2 + σSq) :=
          Finset.sum_le_sum fun h₀ _ => hstep h₀
      _ = (∑ h₀ : Fin T → Bool, queryPathProb q T h₀ * (adaptQueryMartSum D T h₀) ^ 2) + σSq := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, queryPathProb_sum_one q T, one_mul]
      _ ≤ σSq * ((T + 1 : ℕ) : ℚ) := by
          push_cast; linarith

/-- **Vector-Valued Adaptive Query Martingale `L²` Orthogonality
(`adaptQuery_vec_martingale_second_moment_le`)**:
If every coordinate `a : α` of `D` has conditional mean `0` and the aggregate conditional second
moment `∑ a, (q t * D(a, true)^2 + (1 - q t) * D(a, false)^2)` is bounded by `σSq`, then
`E_h[∑ a, (adaptQueryMartSum (D a) T h)^2] ≤ σSq * T`. -/
theorem adaptQuery_vec_martingale_second_moment_le {α : Type*} [Fintype α]
    {q : ℕ → ℚ} (hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    {D : α → (t : ℕ) → (Fin t → Bool) → Bool → ℚ}
    (hmean : ∀ a t (h₀ : Fin t → Bool), q t * D a t h₀ true + (1 - q t) * D a t h₀ false = 0)
    {σSq : ℚ}
    (hvar : ∀ t (h₀ : Fin t → Bool),
      ∑ a : α, (q t * (D a t h₀ true) ^ 2 + (1 - q t) * (D a t h₀ false) ^ 2) ≤ σSq)
    (T : ℕ) :
    ∑ h : Fin T → Bool,
        queryPathProb q T h * (∑ a : α, (adaptQueryMartSum (D a) T h) ^ 2) ≤
      σSq * (T : ℚ) := by
  induction T with
  | zero => simp [adaptQueryMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ h₀ : Fin T → Bool,
        ∑ b : Bool,
          queryPathProb q (T + 1) (Fin.snoc h₀ b) *
            (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ b)) ^ 2) ≤
        queryPathProb q T h₀ *
          ((∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2) + σSq) := fun h₀ => by
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hfac :
          queryPathProb q T h₀ * q T *
              (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ true)) ^ 2) +
            queryPathProb q T h₀ * (1 - q T) *
              (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ false)) ^ 2) =
          queryPathProb q T h₀ *
            (q T * (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ true)) ^ 2) +
              (1 - q T) *
                (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ false)) ^ 2)) := by
        ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (queryPathProb_nonneg hq01 T h₀)
      have hexp :
          q T * (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ true)) ^ 2) +
            (1 - q T) *
              (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ false)) ^ 2) =
          (∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2) +
            (∑ a : α, 2 * adaptQueryMartSum (D a) T h₀ *
              (q T * D a T h₀ true + (1 - q T) * D a T h₀ false)) +
            ∑ a : α, (q T * (D a T h₀ true) ^ 2 + (1 - q T) * (D a T h₀ false) ^ 2) := by
        simp_rw [adaptQueryMartSum_snoc]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hexp]
      have hcross :
          ∑ a : α, 2 * adaptQueryMartSum (D a) T h₀ *
              (q T * D a T h₀ true + (1 - q T) * D a T h₀ false) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hmean a T h₀, mul_zero]
      rw [hcross, add_zero]
      linarith [hvar T h₀]
    calc ∑ h₀ : Fin T → Bool, ∑ b : Bool,
          queryPathProb q (T + 1) (Fin.snoc h₀ b) *
            (∑ a : α, (adaptQueryMartSum (D a) (T + 1) (Fin.snoc h₀ b)) ^ 2)
        ≤ ∑ h₀ : Fin T → Bool,
            queryPathProb q T h₀ * ((∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2) + σSq) :=
          Finset.sum_le_sum fun h₀ _ => hstep h₀
      _ = (∑ h₀ : Fin T → Bool,
            queryPathProb q T h₀ * (∑ a : α, (adaptQueryMartSum (D a) T h₀) ^ 2)) + σSq := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, queryPathProb_sum_one q T, one_mul]
      _ ≤ σSq * ((T + 1 : ℕ) : ℚ) := by
          push_cast; linarith

end AdaptiveQueryMartingale

/-! ### §1.2 Adaptive Partial-Feedback Multicalibration Forecaster & Sharp `L²` Bounds -/

section AdaptiveMultiCalibration

variable {ι : Type*} [Fintype ι]

/-- Aggregate Shafer–Vovk steering direction at round `t` given adaptive group indicators `g`,
past query trajectory `h : Fin t → Bool`, and cumulative state `G : ι × Fin (m + 2) → ℚ`. -/
def adaptMultiCalDir (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (G : ι × Fin (m + 2) → ℚ) (t : ℕ) (h : Fin t → Bool) (p : ℚ) : ℚ :=
  ∑ ik : ι × Fin (m + 2), G ik * (g ik.1 t h * tentWeight m ik.2 p)

/-- Single-step defensive forecast at round `t` driven by `DefensiveLI.defensiveForecast` on the
`(m + 1)`-Lipschitz tent-weighted adaptive group bank. -/
def adaptMultiCalAction (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (G : ι × Fin (m + 2) → ℚ) (t : ℕ) (h : Fin t → Bool) : ℚ :=
  defensiveForecast (adaptMultiCalDir g m G t h) (defensivePrecision (m + 1 : ℚ) G)

/-- Cumulative importance-weighted multicalibration state along query trajectory `h : Fin t → Bool`
against adaptive group indicators `g` and adaptive outcomes `y`. -/
def adaptMultiCalState (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ) :
    (t : ℕ) → (Fin t → Bool) → ι × Fin (m + 2) → ℚ
  | 0, _ => fun _ => 0
  | t + 1, h =>
    let h₀ := Fin.init h
    let G := adaptMultiCalState g m q y t h₀
    let p := adaptMultiCalAction g m G t h₀
    fun ik =>
      G ik + iwCriticGain (g ik.1 t h₀ * tentWeight m ik.2 p) (q t) p (y t h₀) (h (Fin.last t))

theorem adaptMultiCalState_snoc (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) (ik : ι × Fin (m + 2)) :
    adaptMultiCalState g m q y (t + 1) (Fin.snoc h₀ b) ik =
      adaptMultiCalState g m q y t h₀ ik +
        iwCriticGain
          (g ik.1 t h₀ * tentWeight m ik.2
            (adaptMultiCalAction g m (adaptMultiCalState g m q y t h₀) t h₀))
          (q t)
          (adaptMultiCalAction g m (adaptMultiCalState g m q y t h₀) t h₀)
          (y t h₀) b := by
  conv_lhs => unfold adaptMultiCalState
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Round-`t` forecast `p_t(h) ∈ [0, 1]` of the adaptive label-efficient multicalibration
forecaster given observed query history `h : Fin t → Bool`. -/
def adaptMultiCalForecast (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (t : ℕ) (h : Fin t → Bool) : ℚ :=
  adaptMultiCalAction g m (adaptMultiCalState g m q y t h) t h

theorem adaptMultiCalAction_in_unit (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (G : ι × Fin (m + 2) → ℚ) (t : ℕ) (h : Fin t → Bool) :
    0 ≤ adaptMultiCalAction g m G t h ∧ adaptMultiCalAction g m G t h ≤ 1 :=
  defensiveForecast_in_unit _ _

theorem adaptMultiCalForecast_in_unit (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (t : ℕ) (h : Fin t → Bool) :
    0 ≤ adaptMultiCalForecast g m q y t h ∧ adaptMultiCalForecast g m q y t h ≤ 1 :=
  adaptMultiCalAction_in_unit g m (adaptMultiCalState g m q y t h) t h

/-- Lipschitz continuity of the adaptive steering direction `adaptMultiCalDir` on `[0, 1]`. -/
theorem adaptMultiCalDir_lip {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ}
    (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1) (m : ℕ)
    (G : ι × Fin (m + 2) → ℚ) (t : ℕ) (h : Fin t → Bool) :
    IsLipschitzOnUnit (adaptMultiCalDir g m G t h)
      ((∑ ik : ι × Fin (m + 2), |G ik|) * (m + 1 : ℚ)) := by
  refine IsLipschitzOnUnit.sum_mul G (fun ik p => g ik.1 t h * tentWeight m ik.2 p) fun ik => ?_
  intro x y hx0 hx1 hy0 hy1
  have hlip := tentWeight_lip m ik.2 x y hx0 hx1 hy0 hy1
  calc |g ik.1 t h * tentWeight m ik.2 x - g ik.1 t h * tentWeight m ik.2 y|
      = |g ik.1 t h * (tentWeight m ik.2 x - tentWeight m ik.2 y)| := by congr 1; ring
    _ = |g ik.1 t h| * |tentWeight m ik.2 x - tentWeight m ik.2 y| := abs_mul _ _
    _ = g ik.1 t h * |tentWeight m ik.2 x - tentWeight m ik.2 y| := by
        rw [abs_of_nonneg (hg ik.1 t h).1]
    _ ≤ 1 * ((m + 1 : ℚ) * |x - y|) :=
        mul_le_mul (hg ik.1 t h).2 hlip (abs_nonneg _) zero_le_one
    _ = (m + 1 : ℚ) * |x - y| := one_mul _

/-- Exact cumulative-sum characterization of `adaptMultiCalState`. -/
theorem adaptMultiCalState_eq_sum (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (T : ℕ) (h : Fin T → Bool) (ik : ι × Fin (m + 2)) :
    adaptMultiCalState g m q y T h ik =
      ∑ t : Fin T,
        let pref := pathPrefix (Nat.le_of_lt t.2) h
        let p := adaptMultiCalForecast g m q y t.1 pref
        iwCriticGain (g ik.1 t.1 pref * tentWeight m ik.2 p) (q t.1) p (y t.1 pref) (h t) := by
  induction T with
  | zero => simp [adaptMultiCalState]
  | succ T ih =>
    have hsplit : h = Fin.snoc (Fin.init h) (h (Fin.last T)) := (Fin.snoc_init_self h).symm
    rw [hsplit, adaptMultiCalState_snoc, ih (Fin.init h), Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hp : pathPrefix (Nat.le_of_lt (Fin.castSucc t).2)
            (Fin.snoc (Fin.init h) (h (Fin.last T))) =
          pathPrefix (Nat.le_of_lt t.2) (Fin.init h) :=
        pathPrefix_snoc_of_le (Nat.le_of_lt t.2) (Fin.init h) (h (Fin.last T))
      have hv : Fin.snoc (α := fun _ => Bool) (Fin.init h) (h (Fin.last T)) (Fin.castSucc t) =
          Fin.init h t := by simp
      dsimp only
      rw [hp, hv]
      rfl
    · have hp : pathPrefix (Nat.le_of_lt (Fin.last T).2)
            (Fin.snoc (Fin.init h) (h (Fin.last T))) =
          Fin.init h := by
        have h' := pathPrefix_snoc_of_le (le_refl T) (Fin.init h) (h (Fin.last T))
        rwa [pathPrefix_refl] at h'
      have hv : Fin.snoc (α := fun _ => Bool) (Fin.init h) (h (Fin.last T)) (Fin.last T) =
          h (Fin.last T) := by simp
      dsimp only
      rw [hp, hv]
      rfl

/-- **Sharp `m`-Independent Adaptive Potential Bound (`adaptMultiCal_expected_pot_bound_rat`)**:
Against ANY adaptive group indicators `g` and ANY adaptive outcomes `y` in `[0, 1]` under
query probabilities `q t ∈ [γ, 1]`, `tentWeight_sq_sum_le_one` yields the `m`-independent bound:
`E_h[∑ i, ∑ k, (adaptMultiCalState g m q y T h (i, k))^2] ≤ (2 + |ι| / γ) * T`! -/
theorem adaptMultiCal_expected_pot_bound_rat
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ) :
    ∑ h : Fin T → Bool,
        queryPathProb q T h *
          (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalState g m q y T h (i, k)) ^ 2) ≤
      (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  have hpot_eq : ∀ (k : ℕ) (h : Fin k → Bool),
      (∑ i : ι, ∑ j : Fin (m + 2), (adaptMultiCalState g m q y k h (i, j)) ^ 2) =
        defensivePot (adaptMultiCalState g m q y k h) := fun k h => by
    unfold defensivePot
    exact (Fintype.sum_prod_type
      (fun ik : ι × Fin (m + 2) => (adaptMultiCalState g m q y k h ik) ^ 2)).symm
  simp_rw [hpot_eq]
  set C : ℚ := 2 + (Fintype.card ι : ℚ) / γ
  induction T with
  | zero => simp [adaptMultiCalState, defensivePot]
  | succ k ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ h₀ : Fin k → Bool,
        ∑ b : Bool,
          queryPathProb q (k + 1) (Fin.snoc h₀ b) *
            defensivePot (adaptMultiCalState g m q y (k + 1) (Fin.snoc h₀ b)) ≤
        queryPathProb q k h₀ *
          (defensivePot (adaptMultiCalState g m q y k h₀) + C) := fun h₀ => by
      set G := adaptMultiCalState g m q y k h₀
      set p := adaptMultiCalAction g m G k h₀
      have hp := adaptMultiCalAction_in_unit g m G k h₀
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
      have hGtrue : adaptMultiCalState g m q y (k + 1) (Fin.snoc h₀ true) =
          fun ik => G ik + iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p)
            (q k) p (y k h₀) true :=
        funext fun ik => adaptMultiCalState_snoc g m q y k h₀ true ik
      have hGfalse : adaptMultiCalState g m q y (k + 1) (Fin.snoc h₀ false) =
          fun ik => G ik + iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p)
            (q k) p (y k h₀) false :=
        funext fun ik => adaptMultiCalState_snoc g m q y k h₀ false ik
      rw [hGtrue, hGfalse]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hfac :
          queryPathProb q k h₀ * q k *
              defensivePot (fun ik => G ik +
                iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true) +
            queryPathProb q k h₀ * (1 - q k) *
              defensivePot (fun ik => G ik +
                iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false) =
          queryPathProb q k h₀ *
            (q k * defensivePot (fun ik => G ik +
                iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true) +
              (1 - q k) * defensivePot (fun ik => G ik +
                iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false)) := by
        ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (queryPathProb_nonneg hq01 k h₀)
      have hexp :
          q k * defensivePot (fun ik => G ik +
              iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true) +
            (1 - q k) * defensivePot (fun ik => G ik +
              iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false) =
          defensivePot G +
            2 * ∑ ik : ι × Fin (m + 2), G ik *
              (q k * iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true +
                (1 - q k) *
                  iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false) +
            ∑ ik : ι × Fin (m + 2),
              (q k * iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true ^ 2 +
                (1 - q k) *
                  iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false ^ 2) := by
        unfold defensivePot
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ik _ => by ring
      rw [hexp]
      have hqne : q k ≠ 0 := ne_of_gt (lt_of_lt_of_le hγ (hq k).1)
      have hD_lip := adaptMultiCalDir_lip hg m G k h₀
      have hsteer : adaptMultiCalDir g m G k h₀ p * (y k h₀ - p) ≤ 1 :=
        le_trans
          (defensiveForecast_steering_bound (adaptMultiCalDir g m G k h₀) hD_lip
            (defensivePrecision (m + 1 : ℚ) G) (hy k h₀).1 (hy k h₀).2)
          (div_two_pow_bisectSteps_le_one _)
      have hcross :
          ∑ ik : ι × Fin (m + 2), G ik *
            (q k * iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true +
              (1 - q k) *
                iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false) ≤ 1 := by
        have hrew : ∀ ik : ι × Fin (m + 2),
            q k * iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true +
              (1 - q k) *
                iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false =
            (g ik.1 k h₀ * tentWeight m ik.2 p) * (y k h₀ - p) := fun ik =>
          (bandit_critic_unbiased hqne (g ik.1 k h₀ * tentWeight m ik.2 p) p (y k h₀)).2
        simp_rw [hrew]
        have hdir :
            ∑ ik : ι × Fin (m + 2), G ik * ((g ik.1 k h₀ * tentWeight m ik.2 p) * (y k h₀ - p)) =
            adaptMultiCalDir g m G k h₀ p * (y k h₀ - p) := by
          unfold adaptMultiCalDir
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ik _ => by ring
        rw [hdir]
        exact hsteer
      have hvar :
          ∑ ik : ι × Fin (m + 2),
            (q k * iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) true ^ 2 +
              (1 - q k) *
                iwCriticGain (g ik.1 k h₀ * tentWeight m ik.2 p) (q k) p (y k h₀) false ^ 2) ≤
          (Fintype.card ι : ℚ) / γ := by
        rw [Fintype.sum_prod_type]
        calc ∑ i : ι, ∑ j : Fin (m + 2),
              (q k * iwCriticGain (g i k h₀ * tentWeight m j p) (q k) p (y k h₀) true ^ 2 +
                (1 - q k) *
                  iwCriticGain (g i k h₀ * tentWeight m j p) (q k) p (y k h₀) false ^ 2)
            ≤ ∑ _i : ι, (1 : ℚ) / γ := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc ∑ j : Fin (m + 2),
                    (q k * iwCriticGain (g i k h₀ * tentWeight m j p) (q k) p (y k h₀) true ^ 2 +
                      (1 - q k) *
                        iwCriticGain (g i k h₀ * tentWeight m j p) (q k) p (y k h₀) false ^ 2)
                  ≤ ∑ j : Fin (m + 2), tentWeight m j p ^ 2 / γ := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    have hbd : |g i k h₀ * tentWeight m j p| ≤ tentWeight m j p := by
                      rw [abs_mul, abs_of_nonneg (hg i k h₀).1,
                        abs_of_nonneg (tentWeight_nonneg m j p)]
                      calc g i k h₀ * tentWeight m j p
                          ≤ 1 * tentWeight m j p :=
                            mul_le_mul_of_nonneg_right (hg i k h₀).2 (tentWeight_nonneg m j p)
                        _ = tentWeight m j p := one_mul _
                    exact bandit_critic_second_moment_le hγ (hq k).1 hbd
                      hp.1 hp.2 (hy k h₀).1 (hy k h₀).2
                _ = (∑ j : Fin (m + 2), tentWeight m j p ^ 2) / γ := by rw [Finset.sum_div]
                _ ≤ 1 / γ :=
                    div_le_div_of_nonneg_right (tentWeight_sq_sum_le_one m hp.1 hp.2) hγ.le
          _ = (Fintype.card ι : ℚ) / γ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      dsimp only [C]
      linarith
    calc ∑ h₀ : Fin k → Bool, ∑ b : Bool,
          queryPathProb q (k + 1) (Fin.snoc h₀ b) *
            defensivePot (adaptMultiCalState g m q y (k + 1) (Fin.snoc h₀ b))
        ≤ ∑ h₀ : Fin k → Bool,
            queryPathProb q k h₀ * (defensivePot (adaptMultiCalState g m q y k h₀) + C) :=
          Finset.sum_le_sum fun h₀ _ => hstep h₀
      _ = (∑ h₀ : Fin k → Bool,
            queryPathProb q k h₀ * defensivePot (adaptMultiCalState g m q y k h₀)) + C := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, queryPathProb_sum_one q k, one_mul]
      _ ≤ C * ((k + 1 : ℕ) : ℚ) := by
          push_cast; linarith

/-- Per-round adaptive query-sampling martingale difference for group `ik.1` and tent bucket `ik.2`:
`c_{i,k}(p_t) * (y_t - p_t) - iwCriticGain (c_{i,k}(p_t)) (q t) p_t y_t b`
`= c_{i,k}(p_t) * (y_t - p_t) * (1 - 𝟙_b / q t)`. -/
def adaptMultiCalQueryDiff (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) : ℚ :=
  let p := adaptMultiCalForecast g m q y t h₀
  let c := g ik.1 t h₀ * tentWeight m ik.2 p
  c * (y t h₀ - p) - iwCriticGain c (q t) p (y t h₀) b

theorem adaptMultiCalQueryDiff_eq_mul (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (h₀ : Fin t → Bool) (b : Bool) :
    adaptMultiCalQueryDiff g m q y ik t h₀ b =
      let p := adaptMultiCalForecast g m q y t h₀
      g ik.1 t h₀ * tentWeight m ik.2 p * (y t h₀ - p) * (1 - if b then 1 / q t else 0) := by
  unfold adaptMultiCalQueryDiff iwCriticGain iwCritic
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

theorem adaptMultiCalQueryDiff_mean_zero (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    {q : ℕ → ℚ} (hqne : ∀ t, q t ≠ 0) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (h₀ : Fin t → Bool) :
    q t * adaptMultiCalQueryDiff g m q y ik t h₀ true +
      (1 - q t) * adaptMultiCalQueryDiff g m q y ik t h₀ false = 0 := by
  rw [adaptMultiCalQueryDiff_eq_mul, adaptMultiCalQueryDiff_eq_mul]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hne := hqne t
  field_simp [hne]
  ring

theorem adaptMultiCalQueryDiff_second_moment_eq (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    {q : ℕ → ℚ} (hqne : ∀ t, q t ≠ 0) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (h₀ : Fin t → Bool) :
    q t * (adaptMultiCalQueryDiff g m q y ik t h₀ true) ^ 2 +
      (1 - q t) * (adaptMultiCalQueryDiff g m q y ik t h₀ false) ^ 2 =
    let p := adaptMultiCalForecast g m q y t h₀
    (g ik.1 t h₀ * tentWeight m ik.2 p * (y t h₀ - p)) ^ 2 * ((1 - q t) / q t) := by
  rw [adaptMultiCalQueryDiff_eq_mul, adaptMultiCalQueryDiff_eq_mul]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hne := hqne t
  field_simp [hne]
  ring

/-- Cumulative adaptive query-sampling martingale error along trajectory `h : Fin T → Bool`:
`∑_{t < T} g i t h_t * tentWeight m k (p_t) * (y_t - p_t) * (1 - 𝟙_{h t} / q t)`. -/
def adaptMultiCalQueryErr (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) : ℚ :=
  adaptQueryMartSum (adaptMultiCalQueryDiff g m q y (i, k)) T h

theorem adaptMultiCal_queryErr_mean_zero (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    {γ : ℚ} (hγ : 0 < γ) {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    (y : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ) (i : ι) (k : Fin (m + 2)) :
    ∑ h : Fin T → Bool, queryPathProb q T h * adaptMultiCalQueryErr g m q y T h i k = 0 := by
  refine adaptQuery_martingale_mean_zero q ?_ T
  exact adaptMultiCalQueryDiff_mean_zero g m
    (fun t => ne_of_gt (lt_of_lt_of_le hγ (hq t).1)) y (i, k)

/-- **Sharp `m`-Independent Adaptive Query-Error `L²` Bound
(`adaptMultiCal_queryErr_l2_bound_rat`)**:
Using vector-valued adaptive martingale-difference orthogonality and `tentWeight_sq_sum_le_one`,
`E_h[∑ i, ∑ k, (adaptMultiCalQueryErr g m q y T h i k)^2] ≤ ((1 - γ) / γ) * |ι| * T`! -/
theorem adaptMultiCal_queryErr_l2_bound_rat
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ) :
    ∑ h : Fin T → Bool,
        queryPathProb q T h *
          (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalQueryErr g m q y T h i k) ^ 2) ≤
      ((1 - γ) / γ) * (Fintype.card ι : ℚ) * (T : ℚ) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  have hqne : ∀ t, q t ≠ 0 := fun t => ne_of_gt (lt_of_lt_of_le hγ (hq t).1)
  have hrew : ∀ h : Fin T → Bool,
      (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalQueryErr g m q y T h i k) ^ 2) =
      ∑ ik : ι × Fin (m + 2),
        (adaptQueryMartSum (adaptMultiCalQueryDiff g m q y ik) T h) ^ 2 := fun h => by
    exact (Fintype.sum_prod_type
      (fun ik : ι × Fin (m + 2) =>
        (adaptQueryMartSum (adaptMultiCalQueryDiff g m q y ik) T h) ^ 2)).symm
  simp_rw [hrew]
  refine adaptQuery_vec_martingale_second_moment_le hq01
    (fun ik t h₀ => adaptMultiCalQueryDiff_mean_zero g m hqne y ik t h₀) ?_ T
  intro t h₀
  set p := adaptMultiCalForecast g m q y t h₀
  have hp := adaptMultiCalForecast_in_unit g m q y t h₀
  have hqt_pos : 0 < q t := lt_of_lt_of_le hγ (hq t).1
  have hrat_nn : 0 ≤ (1 - q t) / q t := div_nonneg (by linarith [(hq t).2]) hqt_pos.le
  have hrat_le : (1 - q t) / q t ≤ (1 - γ) / γ := by
    rw [div_le_div_iff₀ hqt_pos hγ]
    nlinarith [(hq t).1]
  have hγ_le_one : γ ≤ 1 := le_trans (hq t).1 (hq t).2
  have hγ_rat_nn : 0 ≤ (1 - γ) / γ := div_nonneg (by linarith) hγ.le
  rw [Fintype.sum_prod_type]
  calc ∑ i : ι, ∑ k : Fin (m + 2),
        (q t * (adaptMultiCalQueryDiff g m q y (i, k) t h₀ true) ^ 2 +
          (1 - q t) * (adaptMultiCalQueryDiff g m q y (i, k) t h₀ false) ^ 2)
      = ∑ i : ι, ∑ k : Fin (m + 2),
          (g i t h₀ * tentWeight m k p * (y t h₀ - p)) ^ 2 * ((1 - q t) / q t) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        exact adaptMultiCalQueryDiff_second_moment_eq g m hqne y (i, k) t h₀
    _ ≤ ∑ _i : ι, ((1 - γ) / γ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ∑ k : Fin (m + 2),
              (g i t h₀ * tentWeight m k p * (y t h₀ - p)) ^ 2 * ((1 - q t) / q t)
            ≤ ∑ k : Fin (m + 2), tentWeight m k p ^ 2 * ((1 - γ) / γ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hg2 : (g i t h₀) ^ 2 ≤ 1 := by nlinarith [(hg i t h₀).1, (hg i t h₀).2]
              have hy2 : (y t h₀ - p) ^ 2 ≤ 1 := by
                have hdiff : |y t h₀ - p| ≤ 1 := by
                  rw [abs_le]; constructor <;> linarith [(hy t h₀).1, (hy t h₀).2, hp.1, hp.2]
                have hsq := mul_le_mul hdiff hdiff (abs_nonneg _) zero_le_one
                rwa [mul_one, ← sq, sq_abs] at hsq
              have hprod :
                  (g i t h₀ * tentWeight m k p * (y t h₀ - p)) ^ 2 ≤ tentWeight m k p ^ 2 := by
                have heq : (g i t h₀ * tentWeight m k p * (y t h₀ - p)) ^ 2 =
                    (g i t h₀) ^ 2 * (y t h₀ - p) ^ 2 * tentWeight m k p ^ 2 := by ring
                rw [heq]
                have h1 : (g i t h₀) ^ 2 * (y t h₀ - p) ^ 2 ≤ 1 := by
                  nlinarith [sq_nonneg (g i t h₀), sq_nonneg (y t h₀ - p)]
                nlinarith [sq_nonneg (tentWeight m k p)]
              exact mul_le_mul hprod hrat_le hrat_nn (sq_nonneg _)
          _ = (∑ k : Fin (m + 2), tentWeight m k p ^ 2) * ((1 - γ) / γ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * ((1 - γ) / γ) :=
              mul_le_mul_of_nonneg_right (tentWeight_sq_sum_le_one m hp.1 hp.2) hγ_rat_nn
          _ = (1 - γ) / γ := one_mul _
    _ = ((1 - γ) / γ) * (Fintype.card ι : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end AdaptiveMultiCalibration

/-! ## §2 Simultaneous `1 - δ` High-Probability Adaptive Multicalibration -/

section HighProbAdaptiveMultiCalibration

variable {ι : Type*} [Fintype ι]

/-- **Realized Adaptive Multicalibration Error (`adaptRealizedMultiCalErr`)**:
Cumulative multicalibration error over ALL `T` rounds (using the true realized outcomes `y_t(h)`,
NOT just the queried ones!) for group `i : ι` and tent bucket `k : Fin (m + 2)`. -/
def adaptRealizedMultiCalErr (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) : ℚ :=
  ∑ t : Fin T,
    let pref := pathPrefix (Nat.le_of_lt t.2) h
    let p := adaptMultiCalForecast g m q y t.1 pref
    g i t.1 pref * tentWeight m k p * (y t.1 pref - p)

/-- Exact pathwise decomposition:
`adaptRealizedMultiCalErr = adaptMultiCalState + adaptMultiCalQueryErr`. -/
theorem adaptRealizedMultiCalErr_eq_state_add_queryErr
    (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (T : ℕ) (h : Fin T → Bool) (i : ι) (k : Fin (m + 2)) :
    adaptRealizedMultiCalErr g m q y T h i k =
      adaptMultiCalState g m q y T h (i, k) + adaptMultiCalQueryErr g m q y T h i k := by
  rw [adaptMultiCalState_eq_sum]
  unfold adaptRealizedMultiCalErr adaptMultiCalQueryErr adaptQueryMartSum adaptMultiCalQueryDiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by dsimp only; ring

/-- **Expected Aggregate Squared Realized Multicalibration Error Bound
(`adaptRealizedMultiCalErr_expected_l2_bound_rat`)**:
Combining `adaptMultiCal_expected_pot_bound_rat` and `adaptMultiCal_queryErr_l2_bound_rat` via
`(a + b)^2 ≤ 2 a^2 + 2 b^2` yields the exact `m`-independent `L²` bound:
`E_h[∑ i, ∑ k, (adaptRealizedMultiCalErr h i k)^2] ≤ 4 * (1 + |ι| / γ) * T`! -/
theorem adaptRealizedMultiCalErr_expected_l2_bound_rat
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ) :
    ∑ h : Fin T → Bool,
        queryPathProb q T h *
          (∑ i : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2) ≤
      4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  have hpt : ∀ h : Fin T → Bool,
      (∑ i : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2) ≤
      2 * (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalState g m q y T h (i, k)) ^ 2) +
      2 * (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalQueryErr g m q y T h i k) ^ 2) := fun h => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [adaptRealizedMultiCalErr_eq_state_add_queryErr]
    nlinarith [sq_nonneg (adaptMultiCalState g m q y T h (i, k) -
      adaptMultiCalQueryErr g m q y T h i k)]
  have hpot := adaptMultiCal_expected_pot_bound_rat hg m hγ hq hy T
  have hqerr := adaptMultiCal_queryErr_l2_bound_rat hg m hγ hq hy T
  have hqerr_le : ((1 - γ) / γ) * (Fintype.card ι : ℚ) * (T : ℚ) ≤
      ((Fintype.card ι : ℚ) / γ) * (T : ℚ) := by
    have hdiv : (1 - γ) / γ ≤ 1 / γ := div_le_div_of_nonneg_right (by linarith) hγ.le
    have hcard_nn : (0 : ℚ) ≤ (Fintype.card ι : ℚ) := Nat.cast_nonneg _
    have hT_nn : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hcard_nn) hT_nn
    have heq : (1 / γ) * (Fintype.card ι : ℚ) * (T : ℚ) =
        ((Fintype.card ι : ℚ) / γ) * (T : ℚ) := by ring
    linarith
  calc ∑ h : Fin T → Bool,
        queryPathProb q T h *
          (∑ i : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2)
      ≤ ∑ h : Fin T → Bool,
          queryPathProb q T h *
            (2 * (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalState g m q y T h (i, k)) ^ 2) +
              2 * (∑ i : ι, ∑ k : Fin (m + 2),
                (adaptMultiCalQueryErr g m q y T h i k) ^ 2)) :=
        Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hpt h) (queryPathProb_nonneg hq01 T h)
    _ = 2 * (∑ h : Fin T → Bool, queryPathProb q T h *
              (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalState g m q y T h (i, k)) ^ 2)) +
        2 * (∑ h : Fin T → Bool, queryPathProb q T h *
              (∑ i : ι, ∑ k : Fin (m + 2), (adaptMultiCalQueryErr g m q y T h i k) ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => by ring
    _ ≤ 2 * ((2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) +
          2 * (((Fintype.card ι : ℚ) / γ) * (T : ℚ)) := by
        linarith
    _ = 4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) := by ring

/-- Computable universal `1 - δ` high-probability good trajectory set: all query trajectories
`h : Fin T → Bool` whose aggregate squared realized multicalibration error stays below the
single-Markov threshold `(4 * (1 + |ι| / γ) * T) / δ`. -/
def adaptGoodTraj (g : ι → (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ)
    (γ δ : ℚ) (T : ℕ) : Finset (Fin T → Bool) :=
  Finset.univ.filter fun h : Fin T → Bool =>
    ∑ i : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2 ≤
      (4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ

/-- **Single-Markov High-Probability Guarantee for `adaptGoodTraj` (`adaptGoodTraj_prob_ge`)**:
For every `δ > 0` and every horizon `T : ℕ` (including `T = 0`),
`1 - δ ≤ ∑ h ∈ adaptGoodTraj g m q y γ δ T, queryPathProb q T h`. -/
theorem adaptGoodTraj_prob_ge
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ δ : ℚ} (hγ : 0 < γ) (hδ : 0 < δ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ) :
    1 - δ ≤ ∑ h ∈ adaptGoodTraj g m q y γ δ T, queryPathProb q T h := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  set E : ℚ := 4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)
  let Z : (Fin T → Bool) → ℚ := fun h =>
    ∑ i : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · have hall : adaptGoodTraj g m q y γ δ 0 = Finset.univ := by
      ext h
      simp [adaptGoodTraj, adaptRealizedMultiCalErr]
    rw [hall, queryPathProb_sum_one q 0]
    linarith
  · have hE_pos : 0 < E := by
      dsimp only [E]
      have hT : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hTpos
      have hcard : (0 : ℚ) ≤ (Fintype.card ι : ℚ) / γ := div_nonneg (Nat.cast_nonneg _) hγ.le
      nlinarith
    set lam : ℚ := E / δ
    have hlam_pos : 0 < lam := div_pos hE_pos hδ
    have hZ_nn : ∀ h : Fin T → Bool, 0 ≤ Z h := fun h =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsub :
        Finset.univ.filter (fun h : Fin T → Bool => ¬ (Z h ≤ lam)) ⊆
          Finset.univ.filter (fun h : Fin T → Bool => lam ≤ Z h) := by
      intro h hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
      exact le_of_lt (not_le.mp (Finset.mem_filter.mp hh).2)
    have hbad_le :
        ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool => ¬ (Z h ≤ lam)),
          queryPathProb q T h ≤ δ := by
      calc ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool => ¬ (Z h ≤ lam)),
              queryPathProb q T h
          ≤ ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool => lam ≤ Z h),
              queryPathProb q T h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => queryPathProb_nonneg hq01 T h
        _ ≤ (∑ h : Fin T → Bool, queryPathProb q T h * Z h) / lam :=
            rat_markov_ineq (queryPathProb_nonneg hq01 T) hZ_nn hlam_pos
        _ ≤ E / lam :=
            div_le_div_of_nonneg_right
              (adaptRealizedMultiCalErr_expected_l2_bound_rat hg m hγ hq hy T) hlam_pos.le
        _ = δ := by
            dsimp only [lam]
            have hEne : E ≠ 0 := ne_of_gt hE_pos
            have hδne : δ ≠ 0 := ne_of_gt hδ
            field_simp [hEne, hδne]
    have hcomp := rat_complement_prob (queryPathProb_sum_one q T) (fun h => Z h ≤ lam)
    unfold adaptGoodTraj
    linarith

/-- Deterministic extraction of simultaneous per-group `L1` bounds from `adaptGoodTraj`. -/
theorem adaptGoodTraj_group_l1_bounds
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} {m : ℕ}
    {q : ℕ → ℚ} {y : (t : ℕ) → (Fin t → Bool) → ℚ}
    {γ δ : ℚ} {T : ℕ} {h : Fin T → Bool}
    (hh : h ∈ adaptGoodTraj g m q y γ δ T) (i : ι) :
    (∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k|) ^ 2 ≤
      ((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ) ∧
    ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| ≤
      ratCeilSqrt
        (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ)) := by
  have hl2 :
      ∑ i' : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i' k) ^ 2 ≤
        (4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ :=
    (Finset.mem_filter.mp hh).2
  have hsingle :
      ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2 ≤
        (4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ :=
    le_trans
      (Finset.single_le_sum
        (f := fun i' => ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i' k) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
      hl2
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2)))
    (fun k => |adaptRealizedMultiCalErr g m q y T h i k|)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have habs_sq :
      ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| ^ 2 =
      ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => sq_abs _
  rw [habs_sq] at hcs
  have hsq :
      (∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k|) ^ 2 ≤
        ((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _))
  refine ⟨hsq, ?_⟩
  set V : ℚ := ((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ)
  have hV_le : V ≤ (ratCeilSqrt V) ^ 2 := le_ratCeilSqrt_sq V
  have hsum_nn : 0 ≤ ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr_pos : 0 < ratCeilSqrt V := ratCeilSqrt_pos V
  nlinarith

/-- **FLAGSHIP `1 - δ` HIGH-PROBABILITY ADAPTIVE MULTICALIBRATION THEOREM
(`adapt_bandit_multicalibration_high_prob_rat`)**:
Against ANY genuinely adaptive group-and-outcome adversary `(g, y)` under `γ`-floored Bernoulli
label queries (`q t ∈ [γ, 1]`), for EVERY `δ > 0` (in particular `0 < δ ≤ 1`), with probability
**at least `1 - δ`** over the query trajectory `h : Fin T → Bool` (with **ZERO** union-bound
blowup in `m` or `|ι|`!):
1. `∑_{i, k} (adaptRealizedMultiCalErr h i k)^2 ≤ (4 * (1 + |ι| / γ) * T) / δ`,
2. Simultaneously for **EVERY** group `i : ι`,
   `(∑_k |adaptRealizedMultiCalErr h i k|)^2 ≤ (m + 2) * ((4 * (1 + |ι| / γ) * T) / δ)`, AND
3. Simultaneously for **EVERY** group `i : ι`,
   `∑_k |adaptRealizedMultiCalErr h i k| ≤ ratCeilSqrt ((m + 2) * (4 * (1 + |ι| / γ) * T) / δ)`! -/
theorem adapt_bandit_multicalibration_high_prob_rat
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ δ : ℚ} (hγ : 0 < γ) (hδ : 0 < δ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ) :
    let B : ℚ := (4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ
    1 - δ ≤
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool =>
          (∑ i : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2 ≤ B) ∧
          (∀ i : ι,
            (∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k|) ^ 2 ≤
              ((m + 2 : ℕ) : ℚ) * B) ∧
          (∀ i : ι,
            ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| ≤
              ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B))),
        queryPathProb q T h := by
  intro B
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  have hsub :
      adaptGoodTraj g m q y γ δ T ⊆
        Finset.univ.filter (fun h : Fin T → Bool =>
          (∑ i : ι, ∑ k : Fin (m + 2), (adaptRealizedMultiCalErr g m q y T h i k) ^ 2 ≤ B) ∧
          (∀ i : ι,
            (∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k|) ^ 2 ≤
              ((m + 2 : ℕ) : ℚ) * B) ∧
          (∀ i : ι,
            ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| ≤
              ratCeilSqrt (((m + 2 : ℕ) : ℚ) * B))) := by
    intro h hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, (Finset.mem_filter.mp hh).2,
      fun i => (adaptGoodTraj_group_l1_bounds hh i).1,
      fun i => (adaptGoodTraj_group_l1_bounds hh i).2⟩
  exact le_trans
    (adaptGoodTraj_prob_ge hg m hγ hδ hq hy T)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => queryPathProb_nonneg hq01 T h)

end HighProbAdaptiveMultiCalibration

/-! ## §3 Flagship `1 - δ` High-Probability Adaptive Label-Efficient Online Omniprediction -/

section HighProbAdaptiveOmniprediction

variable {ι : Type*} [Fintype ι]

/-- Tent-randomized Bayes post-processing loss at forecast `p ∈ [0, 1]` and outcome `y ∈ [0, 1]`:
plays `br (gridPt m k)` with tent weight `tentWeight m k p`. -/
def tentBayesLoss {A : Type*} (m : ℕ) (ℓ : A → Bool → ℚ) (br : ℚ → A) (p y : ℚ) : ℚ :=
  ∑ k : Fin (m + 2), tentWeight m k p * affLoss ℓ (br (gridPt m k)) y

/-- Deterministic pathwise subgroup omniprediction reduction: for ANY query trajectory `h`,
ANY group `i : ι`, ANY `[0, L]`-bounded loss `ℓ`, ANY grid Bayes rule `br`, and ANY fixed action
`a : A`, realized group-`i` regret against `a` is bounded by discretization floor plus
`2 * L * ∑_k |adaptRealizedMultiCalErr h i k|`. -/
theorem adaptMultiCal_pathwise_group_regret_le
    {A : Type*}
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ)
    (h : Fin T → Bool) (i : ι)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k)))
    (a : A) :
    ∑ t : Fin T,
        g i t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
          (tentBayesLoss m ℓ br
              (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
              (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
            affLoss ℓ a (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        2 * L * ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| := by
  let Δ : A → ℚ := fun a' => ℓ a' true - ℓ a' false
  have hΔ_abs : ∀ a', |Δ a'| ≤ L := fun a' => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a' true).1, (hL a' true).2, (hL a' false).1, (hL a' false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  let pOf : Fin T → ℚ := fun t =>
    adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h)
  let yOf : Fin T → ℚ := fun t => y t.1 (pathPrefix (Nat.le_of_lt t.2) h)
  let gOf : Fin T → ℚ := fun t => g i t.1 (pathPrefix (Nat.le_of_lt t.2) h)
  have hpOf : ∀ t : Fin T, 0 ≤ pOf t ∧ pOf t ≤ 1 := fun t =>
    adaptMultiCalForecast_in_unit g m q y t.1 _
  have hpt : ∀ t : Fin T,
      gOf t * (tentBayesLoss m ℓ br (pOf t) (yOf t) - affLoss ℓ a (yOf t)) ≤
        (2 * L / (m + 1 : ℚ)) +
        ∑ k : Fin (m + 2),
          (Δ (br (gridPt m k)) - Δ a) * (gOf t * tentWeight m k (pOf t) * (yOf t - pOf t)) :=
    fun t => by
      have haff : affLoss ℓ a (yOf t) =
          ∑ k : Fin (m + 2), tentWeight m k (pOf t) * affLoss ℓ a (yOf t) := by
        rw [← Finset.sum_mul, tentWeight_sum_one m (hpOf t).1 (hpOf t).2, one_mul]
      have hsub_eq :
          gOf t * (tentBayesLoss m ℓ br (pOf t) (yOf t) - affLoss ℓ a (yOf t)) =
          ∑ k : Fin (m + 2),
            gOf t * tentWeight m k (pOf t) *
              (affLoss ℓ (br (gridPt m k)) (yOf t) - affLoss ℓ a (yOf t)) := by
        unfold tentBayesLoss
        conv_lhs => rw [haff]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub_eq]
      have hdisc : (2 * L / (m + 1 : ℚ)) =
          ∑ k : Fin (m + 2), (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) := by
        have h1 :
            ∑ k : Fin (m + 2), (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) =
            (∑ k : Fin (m + 2), tentWeight m k (pOf t)) * (2 * L / (m + 1 : ℚ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, tentWeight_sum_one m (hpOf t).1 (hpOf t).2, one_mul]
      rw [hdisc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hopt : affLoss ℓ (br (gridPt m k)) (gridPt m k) ≤ affLoss ℓ a (gridPt m k) :=
        hbr k a
      have h1 := affLoss_sub ℓ (br (gridPt m k)) (yOf t) (gridPt m k)
      have h2 := affLoss_sub ℓ a (yOf t) (gridPt m k)
      have hsplit_loss :
          affLoss ℓ (br (gridPt m k)) (yOf t) - affLoss ℓ a (yOf t) ≤
            (yOf t - pOf t) * (Δ (br (gridPt m k)) - Δ a) +
            (pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a) := by
        dsimp only [Δ]; linarith
      have hgw_nn : 0 ≤ gOf t * tentWeight m k (pOf t) :=
        mul_nonneg (hg i t.1 _).1 (tentWeight_nonneg m k (pOf t))
      have hmul := mul_le_mul_of_nonneg_left hsplit_loss hgw_nn
      have hsnap :
          gOf t * tentWeight m k (pOf t) *
              ((pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a)) ≤
            (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) := by
        calc gOf t * tentWeight m k (pOf t) *
                ((pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a))
            ≤ |gOf t * tentWeight m k (pOf t) *
                ((pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ a))| := le_abs_self _
          _ = gOf t * (tentWeight m k (pOf t) * |pOf t - gridPt m k|) *
                |Δ (br (gridPt m k)) - Δ a| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hg i t.1 _).1,
                abs_of_nonneg (tentWeight_nonneg m k (pOf t))]
              ring
          _ ≤ 1 * (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) := by
              have hpart1 :
                  gOf t * (tentWeight m k (pOf t) * |pOf t - gridPt m k|) ≤
                    1 * (tentWeight m k (pOf t) / (m + 1 : ℚ)) :=
                mul_le_mul (hg i t.1 _).2 (tentWeight_mul_abs_sub_gridPt_le m k (pOf t))
                  (mul_nonneg (tentWeight_nonneg m k (pOf t)) (abs_nonneg _)) zero_le_one
              exact mul_le_mul hpart1 (hΔ_diff _ _) (abs_nonneg _)
                (mul_nonneg zero_le_one
                  (div_nonneg (tentWeight_nonneg m k (pOf t)) (by positivity)))
          _ = (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) := by ring
      linarith
  calc ∑ t : Fin T, gOf t * (tentBayesLoss m ℓ br (pOf t) (yOf t) - affLoss ℓ a (yOf t))
      ≤ ∑ t : Fin T,
          ((2 * L / (m + 1 : ℚ)) +
            ∑ k : Fin (m + 2),
              (Δ (br (gridPt m k)) - Δ a) *
                (gOf t * tentWeight m k (pOf t) * (yOf t - pOf t))) :=
        Finset.sum_le_sum fun t _ => hpt t
    _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h i k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm (T : ℚ), Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
        rfl
    _ ≤ (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          2 * L * ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| := by
        have herr :
            ∑ k : Fin (m + 2),
              (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h i k ≤
            2 * L * ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          calc (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h i k
              ≤ |(Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h i k| :=
                le_abs_self _
            _ = |Δ (br (gridPt m k)) - Δ a| * |adaptRealizedMultiCalErr g m q y T h i k| :=
                abs_mul _ _
            _ ≤ (2 * L) * |adaptRealizedMultiCalErr g m q y T h i k| :=
                mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
        linarith

/-- Deterministic pathwise adaptive-hypothesis omniprediction reduction: for ANY query trajectory
`h`, ANY finite action space `A`, ANY adaptive hypothesis `hyp` whose action indicators lie in `g`
via `idx : A → ι`, ANY `[0, L]`-bounded loss `ℓ`, and ANY grid Bayes rule `br`, realized regret
against `hyp` is bounded by `(2 * L / (m + 1)) * T + 2 * L * ∑ a, ∑ k, |err (idx a) k|`. -/
theorem adaptMultiCal_pathwise_hyp_regret_le
    {A : Type*} [Fintype A] [DecidableEq A]
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ}
    (m : ℕ) (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ)
    (h : Fin T → Bool)
    (hyp : (t : ℕ) → (Fin t → Bool) → A) (idx : A → ι)
    (hidx : ∀ a t h₀, g (idx a) t h₀ = if hyp t h₀ = a then 1 else 0)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    ∑ t : Fin T,
        (tentBayesLoss m ℓ br
            (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
            (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
          affLoss ℓ (hyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
            (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        2 * L * ∑ a : A, ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h (idx a) k| := by
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ L := fun a => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a true).1, (hL a true).2, (hL a false).1, (hL a false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  let pOf : Fin T → ℚ := fun t =>
    adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h)
  let yOf : Fin T → ℚ := fun t => y t.1 (pathPrefix (Nat.le_of_lt t.2) h)
  let hypOf : Fin T → A := fun t => hyp t.1 (pathPrefix (Nat.le_of_lt t.2) h)
  have hpOf : ∀ t : Fin T, 0 ≤ pOf t ∧ pOf t ≤ 1 := fun t =>
    adaptMultiCalForecast_in_unit g m q y t.1 _
  have hpt : ∀ t : Fin T,
      tentBayesLoss m ℓ br (pOf t) (yOf t) - affLoss ℓ (hypOf t) (yOf t) ≤
        (2 * L / (m + 1 : ℚ)) +
        ∑ k : Fin (m + 2),
          tentWeight m k (pOf t) * (yOf t - pOf t) * (Δ (br (gridPt m k)) - Δ (hypOf t)) :=
    fun t => by
      have haff : affLoss ℓ (hypOf t) (yOf t) =
          ∑ k : Fin (m + 2), tentWeight m k (pOf t) * affLoss ℓ (hypOf t) (yOf t) := by
        rw [← Finset.sum_mul, tentWeight_sum_one m (hpOf t).1 (hpOf t).2, one_mul]
      unfold tentBayesLoss
      rw [haff, ← Finset.sum_sub_distrib]
      have hdisc : (2 * L / (m + 1 : ℚ)) =
          ∑ k : Fin (m + 2), (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) := by
        have h1 :
            ∑ k : Fin (m + 2), (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) =
            (∑ k : Fin (m + 2), tentWeight m k (pOf t)) * (2 * L / (m + 1 : ℚ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, tentWeight_sum_one m (hpOf t).1 (hpOf t).2, one_mul]
      rw [hdisc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hopt : affLoss ℓ (br (gridPt m k)) (gridPt m k) ≤ affLoss ℓ (hypOf t) (gridPt m k) :=
        hbr k (hypOf t)
      have h1 := affLoss_sub ℓ (br (gridPt m k)) (yOf t) (gridPt m k)
      have h2 := affLoss_sub ℓ (hypOf t) (yOf t) (gridPt m k)
      have hsplit_loss :
          affLoss ℓ (br (gridPt m k)) (yOf t) - affLoss ℓ (hypOf t) (yOf t) ≤
            (yOf t - pOf t) * (Δ (br (gridPt m k)) - Δ (hypOf t)) +
            (pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hypOf t)) := by
        dsimp only [Δ]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsplit_loss (tentWeight_nonneg m k (pOf t))
      have hsnap :
          tentWeight m k (pOf t) *
              ((pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hypOf t))) ≤
            (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) := by
        calc tentWeight m k (pOf t) *
                ((pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hypOf t)))
            ≤ |tentWeight m k (pOf t) *
                ((pOf t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (hypOf t)))| := le_abs_self _
          _ = tentWeight m k (pOf t) * |pOf t - gridPt m k| *
                |Δ (br (gridPt m k)) - Δ (hypOf t)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (tentWeight_nonneg m k (pOf t)), mul_assoc]
          _ ≤ (tentWeight m k (pOf t) / (m + 1 : ℚ)) * (2 * L) :=
              mul_le_mul (tentWeight_mul_abs_sub_gridPt_le m k (pOf t))
                (hΔ_diff _ _) (abs_nonneg _)
                (div_nonneg (tentWeight_nonneg m k (pOf t)) (by positivity))
      linarith
  have hpart :
      ∑ t : Fin T, ∑ k : Fin (m + 2),
        tentWeight m k (pOf t) * (yOf t - pOf t) * (Δ (br (gridPt m k)) - Δ (hypOf t)) =
      ∑ a : A, ∑ k : Fin (m + 2),
        (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h (idx a) k := by
    have hinner :
        ∑ t : Fin T, ∑ k : Fin (m + 2),
          tentWeight m k (pOf t) * (yOf t - pOf t) * (Δ (br (gridPt m k)) - Δ (hypOf t)) =
        ∑ t : Fin T, ∑ k : Fin (m + 2), ∑ a : A,
          (Δ (br (gridPt m k)) - Δ a) *
            (g (idx a) t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
              tentWeight m k (pOf t) * (yOf t - pOf t)) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
      have hite :
          ∑ a : A, (Δ (br (gridPt m k)) - Δ a) *
              (g (idx a) t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                tentWeight m k (pOf t) * (yOf t - pOf t)) =
          ∑ a : A, if a = hypOf t then
            (Δ (br (gridPt m k)) - Δ a) * (tentWeight m k (pOf t) * (yOf t - pOf t)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hidx a t.1 _]
        by_cases ha : a = hypOf t
        · subst ha; simp [hypOf]
        · have ha' : hypOf t ≠ a := Ne.symm ha
          simp [hypOf, ha, ha']
      rw [hite, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hinner]
    calc ∑ t : Fin T, ∑ k : Fin (m + 2), ∑ a : A,
            (Δ (br (gridPt m k)) - Δ a) *
              (g (idx a) t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                tentWeight m k (pOf t) * (yOf t - pOf t))
        = ∑ t : Fin T, ∑ a : A, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) *
              (g (idx a) t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                tentWeight m k (pOf t) * (yOf t - pOf t)) :=
          Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ a : A, ∑ t : Fin T, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) *
              (g (idx a) t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                tentWeight m k (pOf t) * (yOf t - pOf t)) :=
          Finset.sum_comm
      _ = ∑ a : A, ∑ k : Fin (m + 2), ∑ t : Fin T,
            (Δ (br (gridPt m k)) - Δ a) *
              (g (idx a) t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                tentWeight m k (pOf t) * (yOf t - pOf t)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : A, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h (idx a) k :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
            (Finset.mul_sum _ _ _).symm
  calc ∑ t : Fin T, (tentBayesLoss m ℓ br (pOf t) (yOf t) - affLoss ℓ (hypOf t) (yOf t))
      ≤ ∑ t : Fin T,
          ((2 * L / (m + 1 : ℚ)) +
            ∑ k : Fin (m + 2),
              tentWeight m k (pOf t) * (yOf t - pOf t) * (Δ (br (gridPt m k)) - Δ (hypOf t))) :=
        Finset.sum_le_sum fun t _ => hpt t
    _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ a : A, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h (idx a) k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_comm (T : ℚ), hpart]
    _ ≤ (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          2 * L * ∑ a : A, ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h (idx a) k| := by
        have herr :
            ∑ a : A, ∑ k : Fin (m + 2),
              (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h (idx a) k ≤
            2 * L * ∑ a : A, ∑ k : Fin (m + 2),
              |adaptRealizedMultiCalErr g m q y T h (idx a) k| := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          calc (Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h (idx a) k
              ≤ |(Δ (br (gridPt m k)) - Δ a) * adaptRealizedMultiCalErr g m q y T h (idx a) k| :=
                le_abs_self _
            _ = |Δ (br (gridPt m k)) - Δ a| * |adaptRealizedMultiCalErr g m q y T h (idx a) k| :=
                abs_mul _ _
            _ ≤ (2 * L) * |adaptRealizedMultiCalErr g m q y T h (idx a) k| :=
                mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
        linarith

/-- **FLAGSHIP `1 - δ` HIGH-PROBABILITY ADAPTIVE LABEL-EFFICIENT ONLINE OMNIPREDICTION THEOREM
(`adapt_bandit_omniprediction_high_prob_rat`)**:
Against ANY genuinely adaptive group-and-outcome adversary `(g, y)` under `γ`-floored Bernoulli
label queries (`q t ∈ [γ, 1]`), for EVERY `δ > 0`, the single universal high-probability trajectory
set `adaptGoodTraj g m q y γ δ T` satisfies:
1. **High Probability**: `1 - δ ≤ ∑ h ∈ adaptGoodTraj g m q y γ δ T, queryPathProb q T h`,
2. **Simultaneous Subgroup Fixed-Action Omniprediction** (for EVERY `h ∈ adaptGoodTraj`, EVERY
   action set `A`, EVERY `[0, L]`-bounded loss `ℓ`, EVERY grid Bayes rule `br`, EVERY group
   `i : ι`, and EVERY fixed action `a : A`):
   `∑_{t < T} g i t h_t * (tentBayesLoss m ℓ br (p_t(h)) (y_t(h)) - affLoss ℓ a (y_t(h)))`
   `  ≤ (2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * ((4 * (1 + |ι| / γ) * T) / δ))`,
3. **Simultaneous Adaptive Hypothesis-Class Omniprediction** (for EVERY `h ∈ adaptGoodTraj`, EVERY
   finite action set `A`, EVERY adaptive hypothesis `hyp` represented in `g`, EVERY `[0, L]`-bounded
   loss `ℓ`, and EVERY grid Bayes rule `br`):
   `∑_{t < T} (tentBayesLoss m ℓ br (p_t(h)) (y_t(h)) - affLoss ℓ (hyp t h_t) (y_t(h)))`
   `  ≤ (2 * L / (m + 1)) * T`
   `    + 2 * L * |A| * ratCeilSqrt ((m + 2) * ((4 * (1 + |ι| / γ) * T) / δ))`! -/
theorem adapt_bandit_omniprediction_high_prob_rat.{u, v}
    {ι : Type u} [Fintype ι]
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ δ : ℚ} (hγ : 0 < γ) (hδ : 0 < δ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ) :
    let R : ℚ :=
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ))
    (1 - δ ≤ ∑ h ∈ adaptGoodTraj g m q y γ δ T, queryPathProb q T h) ∧
    (∀ h ∈ adaptGoodTraj g m q y γ δ T,
      ∀ {A : Type v} (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
        ∀ (br : ℚ → A), (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
        ∀ (i : ι) (a : A),
          ∑ t : Fin T,
              g i t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                (tentBayesLoss m ℓ br
                    (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                    (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                  affLoss ℓ a (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R) ∧
    (∀ h ∈ adaptGoodTraj g m q y γ δ T,
      ∀ {A : Type v} [Fintype A] [DecidableEq A]
        (hyp : (t : ℕ) → (Fin t → Bool) → A) (idx : A → ι),
        (∀ a t h₀, g (idx a) t h₀ = if hyp t h₀ = a then 1 else 0) →
        ∀ (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
        ∀ (br : ℚ → A), (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
          ∑ t : Fin T,
              (tentBayesLoss m ℓ br
                  (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                  (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                affLoss ℓ (hyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                  (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * (Fintype.card A : ℚ) * R) := by
  intro R
  refine ⟨adaptGoodTraj_prob_ge hg m hγ hδ hq hy T, ?_, ?_⟩
  · intro h hh A ℓ L hL br hbr i a
    have hL0 : 0 ≤ L := le_trans (hL a true).1 (hL a true).2
    have hpath := adaptMultiCal_pathwise_group_regret_le hg m q y T h i ℓ hL br hbr a
    have hl1 := (adaptGoodTraj_group_l1_bounds hh i).2
    have hmul : 2 * L * (∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h i k|) ≤
        2 * L * R :=
      mul_le_mul_of_nonneg_left hl1 (by linarith)
    linarith
  · intro h hh A _ _ hyp idx hidx ℓ L hL br hbr
    have hpath := adaptMultiCal_pathwise_hyp_regret_le m q y T h hyp idx hidx ℓ hL br hbr
    have hsum_le :
        2 * L * ∑ a : A, ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h (idx a) k| ≤
          2 * L * (Fintype.card A : ℚ) * R := by
      rcases isEmpty_or_nonempty A with hEmpty | hNE
      · simp
      · obtain ⟨a₀⟩ := hNE
        have hL0 : 0 ≤ L := le_trans (hL a₀ true).1 (hL a₀ true).2
        have h1 :
            ∑ a : A, ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h (idx a) k| ≤
              (Fintype.card A : ℚ) * R := by
          calc ∑ a : A, ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h (idx a) k|
              ≤ ∑ _a : A, R :=
                Finset.sum_le_sum fun a _ => (adaptGoodTraj_group_l1_bounds hh (idx a)).2
            _ = (Fintype.card A : ℚ) * R := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc 2 * L * ∑ a : A, ∑ k : Fin (m + 2),
                |adaptRealizedMultiCalErr g m q y T h (idx a) k|
            ≤ 2 * L * ((Fintype.card A : ℚ) * R) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = 2 * L * (Fintype.card A : ℚ) * R := by ring
    linarith

/-- Direct `Finset.univ.filter` high-probability form of subgroup fixed-action omniprediction
simultaneously across all groups `i : ι` and all actions `a : A`. -/
theorem adapt_bandit_omniprediction_filter_rat
    {A : Type*} [Fintype A]
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ δ : ℚ} (hγ : 0 < γ) (hδ : 0 < δ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    let R : ℚ :=
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ))
    1 - δ ≤
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool =>
          ∀ (i : ι) (a : A),
            ∑ t : Fin T,
                g i t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                  (tentBayesLoss m ℓ br
                      (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                      (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                    affLoss ℓ a (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
              (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R),
        queryPathProb q T h := by
  intro R
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  rcases adapt_bandit_omniprediction_high_prob_rat hg m hγ hδ hq hy T with ⟨hprob, hgrp, _⟩
  have hsub :
      adaptGoodTraj g m q y γ δ T ⊆
        Finset.univ.filter (fun h : Fin T → Bool =>
          ∀ (i : ι) (a : A),
            ∑ t : Fin T,
                g i t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
                  (tentBayesLoss m ℓ br
                      (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                      (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                    affLoss ℓ a (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
              (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R) := by
    intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, fun i a => hgrp h hh ℓ hL br hbr i a⟩
  exact le_trans hprob
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => queryPathProb_nonneg hq01 T h)

/-- Direct `Finset.univ.filter` high-probability form of adaptive hypothesis-class
omniprediction. -/
theorem adapt_bandit_hyp_omniprediction_filter_rat
    {A : Type*} [Fintype A] [DecidableEq A]
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ) {γ δ : ℚ} (hγ : 0 < γ) (hδ : 0 < δ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : (t : ℕ) → (Fin t → Bool) → ℚ} (hy : ∀ t h, 0 ≤ y t h ∧ y t h ≤ 1)
    (T : ℕ)
    (hyp : (t : ℕ) → (Fin t → Bool) → A) (idx : A → ι)
    (hidx : ∀ a t h₀, g (idx a) t h₀ = if hyp t h₀ = a then 1 else 0)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    let R : ℚ :=
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) / δ))
    1 - δ ≤
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool =>
          ∑ t : Fin T,
              (tentBayesLoss m ℓ br
                  (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                  (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                affLoss ℓ (hyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                  (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * (Fintype.card A : ℚ) * R),
        queryPathProb q T h := by
  intro R
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  rcases adapt_bandit_omniprediction_high_prob_rat hg m hγ hδ hq hy T with ⟨hprob, _, hhyp⟩
  have hsub :
      adaptGoodTraj g m q y γ δ T ⊆
        Finset.univ.filter (fun h : Fin T → Bool =>
          ∑ t : Fin T,
              (tentBayesLoss m ℓ br
                  (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                  (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                affLoss ℓ (hyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                  (y t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * (Fintype.card A : ℚ) * R) := by
    intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hhyp h hh hyp idx hidx ℓ hL br hbr⟩
  exact le_trans hprob
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => queryPathProb_nonneg hq01 T h)

/-- **Explicit Finite-`T` Vanishing Average Regret Corollary
(`adapt_bandit_eps_omnipredictor_high_prob_rat`)**:
Given ANY finite adaptive hypothesis class `ℋ : H → (t : ℕ) → (Fin t → Bool) → A`, ANY label-query
floor `γ > 0`, ANY failure probability `δ > 0`, ANY loss bound `L`, and ANY target accuracy `ε > 0`,
there exist explicit rational grid size `m` and horizon `T₀ > 0` such that for every `T ≥ T₀` and
every adaptive `[0, 1]` outcome adversary `y`, with probability **at least `1 - δ`** (on the single
universal event `adaptGoodTraj`), **SIMULTANEOUSLY** for every `hHyp : H`, every `[0, L]`-bounded
loss `ℓ`, and every grid Bayes rule `br`, average realized omniprediction regret is at most `ε`! -/
theorem adapt_bandit_eps_omnipredictor_high_prob_rat
    {H A : Type*} [Fintype H] [Fintype A] [DecidableEq A]
    (ℋ : H → (t : ℕ) → (Fin t → Bool) → A)
    {γ δ L ε : ℚ} (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) :
    let g : H × A → (t : ℕ) → (Fin t → Bool) → ℚ :=
      fun ha t h₀ => if ℋ ha.1 t h₀ = ha.2 then 1 else 0
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (q : ℕ → ℚ) (y : (t : ℕ) → (Fin t → Bool) → ℚ),
        (∀ t, γ ≤ q t ∧ q t ≤ 1) → (∀ t h₀, 0 ≤ y t h₀ ∧ y t h₀ ≤ 1) →
        ∀ T ≥ T₀,
          (1 - δ ≤ ∑ h ∈ adaptGoodTraj g m q y γ δ T, queryPathProb q T h) ∧
          (∀ h ∈ adaptGoodTraj g m q y γ δ T,
            ∀ (hHyp : H) (ℓ : A → Bool → ℚ),
              (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
              ∀ (br : ℚ → A),
                (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
                (∑ t : Fin T,
                  (tentBayesLoss m ℓ br
                      (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                      (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                    affLoss ℓ (ℋ hHyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
                      (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)))) / (T : ℚ) ≤ ε) := by
  intro g
  have hg : ∀ ha t h₀, 0 ≤ g ha t h₀ ∧ g ha t h₀ ≤ 1 := fun ha t h₀ => by
    dsimp only [g]
    split_ifs <;> norm_num
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * L / ε)
  have hm_disc : 2 * L / (m + 1 : ℚ) ≤ ε / 2 := by
    have h1 : 4 * L < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let C : ℚ := (2 * L * (Fintype.card A : ℚ)) ^ 2 *
    (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card (H × A) : ℚ) / γ)) / δ))
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (4 * C / ε ^ 2)
  refine ⟨m, T₀ + 1, Nat.succ_pos T₀, fun q y hq hy T hT => ?_⟩
  refine ⟨adaptGoodTraj_prob_ge hg m hγ hδ hq hy T, fun h hh hHyp ℓ hL br hbr => ?_⟩
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 ≤ L :=
    le_trans (hL (ℋ hHyp 0 Fin.elim0) true).1 (hL (ℋ hHyp 0 Fin.elim0) true).2
  set regret : ℚ :=
    ∑ t : Fin T,
      (tentBayesLoss m ℓ br
          (adaptMultiCalForecast g m q y t.1 (pathPrefix (Nat.le_of_lt t.2) h))
          (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
        affLoss ℓ (ℋ hHyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
          (y t.1 (pathPrefix (Nat.le_of_lt t.2) h)))
  have hpath := adaptMultiCal_pathwise_hyp_regret_le (g := g) m q y T h
    (ℋ hHyp) (fun a => (hHyp, a)) (fun _ _ _ => rfl) ℓ hL br hbr
  let S : A → ℚ := fun a =>
    ∑ k : Fin (m + 2), |adaptRealizedMultiCalErr g m q y T h (hHyp, a) k|
  have hS_sq : ∀ a : A,
      (S a) ^ 2 ≤
        ((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card (H × A) : ℚ) / γ) * (T : ℚ)) / δ) :=
    fun a => (adaptGoodTraj_group_l1_bounds hh (hHyp, a)).1
  have hcsA := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset A) S
  rw [Finset.card_univ] at hcsA
  have hsumS_sq : (∑ a : A, S a) ^ 2 ≤
      (Fintype.card A : ℚ) ^ 2 *
        (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card (H × A) : ℚ) / γ) * (T : ℚ)) / δ)) := by
    calc (∑ a : A, S a) ^ 2
        ≤ (Fintype.card A : ℚ) * ∑ a : A, (S a) ^ 2 := hcsA
      _ ≤ (Fintype.card A : ℚ) *
            ∑ _a : A,
              (((m + 2 : ℕ) : ℚ) *
                ((4 * (1 + (Fintype.card (H × A) : ℚ) / γ) * (T : ℚ)) / δ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hS_sq a) (Nat.cast_nonneg _)
      _ = (Fintype.card A : ℚ) ^ 2 *
            (((m + 2 : ℕ) : ℚ) *
              ((4 * (1 + (Fintype.card (H × A) : ℚ) / γ) * (T : ℚ)) / δ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsumS_nn : 0 ≤ 2 * L * ∑ a : A, S a :=
    mul_nonneg (by linarith)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hmax_le : max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ≤ 2 * L * ∑ a : A, S a :=
    max_le hsumS_nn (by linarith)
  have hmax_nn : 0 ≤ max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) := le_max_left 0 _
  have hmax_sq : max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ^ 2 ≤ C * (T : ℚ) := by
    calc max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ^ 2
        ≤ (2 * L * ∑ a : A, S a) ^ 2 := by nlinarith
      _ = (2 * L) ^ 2 * (∑ a : A, S a) ^ 2 := mul_pow _ _ 2
      _ ≤ (2 * L) ^ 2 *
            ((Fintype.card A : ℚ) ^ 2 *
              (((m + 2 : ℕ) : ℚ) *
                ((4 * (1 + (Fintype.card (H × A) : ℚ) / γ) * (T : ℚ)) / δ))) :=
          mul_le_mul_of_nonneg_left hsumS_sq (sq_nonneg _)
      _ = C * (T : ℚ) := by dsimp only [C]; ring
  have hT_gt : 4 * C / ε ^ 2 < (T : ℚ) := by
    have hlt : (T₀ : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : T₀ < T)
    linarith
  have hC_le : C * (T : ℚ) ≤ ((ε / 2) * (T : ℚ)) ^ 2 := by
    have h1 : 4 * C < (T : ℚ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hT_gt
    nlinarith
  have hlin : max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ≤ (ε / 2) * (T : ℚ) := by
    have hεT : 0 ≤ (ε / 2) * (T : ℚ) := by positivity
    nlinarith
  have hreg_le : regret ≤ ε * (T : ℚ) := by
    have h1 : regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤ (ε / 2) * (T : ℚ) :=
      le_trans (le_max_right 0 _) hlin
    have h2 : (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤ (ε / 2) * (T : ℚ) :=
      mul_le_mul_of_nonneg_right hm_disc hTpos.le
    linarith
  exact (div_le_iff₀ hTpos).mpr hreg_le

end HighProbAdaptiveOmniprediction

/-! ## §4 Kernel-Verified Concrete Rational Benchmark -/

section Benchmarks

/-- Concrete 2-round genuinely adaptive outcome adversary:
* Round `0`: `y_0 = 1 / 4`.
* Round `1`: `y_1(h) = 3 / 4` if round `0` was queried (`h 0 = true`), else `1 / 4`. -/
def benchAdaptY : (t : ℕ) → (Fin t → Bool) → ℚ
  | 0, _ => 1 / 4
  | 1, h => if h 0 then 3 / 4 else 1 / 4
  | _ + 2, _ => 0

theorem benchAdaptY_bounds (t : ℕ) (h : Fin t → Bool) :
    0 ≤ benchAdaptY t h ∧ benchAdaptY t h ≤ 1 := by
  cases t with
  | zero => norm_num [benchAdaptY]
  | succ t =>
    cases t with
    | zero => dsimp [benchAdaptY]; split_ifs <;> norm_num
    | succ _ => simp [benchAdaptY]

/-- Concrete 2-round genuinely adaptive hypothesis on `Bool`:
* Round `0`: predicts `false`.
* Round `1`: predicts `h 0` (depends directly on round-`0` query bit!). -/
def benchAdaptHyp : (t : ℕ) → (Fin t → Bool) → Bool
  | 0, _ => false
  | 1, h => h 0
  | _ + 2, _ => false

/-- Adaptive group indicators induced by `benchAdaptHyp`. -/
def benchAdaptG (a : Bool) (t : ℕ) (h : Fin t → Bool) : ℚ :=
  if benchAdaptHyp t h = a then 1 else 0

theorem benchAdaptG_bounds (a : Bool) (t : ℕ) (h : Fin t → Bool) :
    0 ≤ benchAdaptG a t h ∧ benchAdaptG a t h ≤ 1 := by
  unfold benchAdaptG
  split_ifs <;> norm_num

/-- **Kernel-Verified Concrete High-Probability Adaptive Bandit Omniprediction Benchmark
(`bench_adapt_bandit_omniprediction_hp`)**:
On horizon `T = 2`, tent grid `m = 1` (`{0, 1/2, 1}`), query rate `γ = 1 / 2`, failure probability
`δ = 1 / 2`, and 0-1 classification loss (`L = 1`) against the genuinely adaptive adversary
`(benchAdaptG, benchAdaptY)`, verifies directly in Lean's kernel:
1. Genuine outcome adaptivity: `benchAdaptY 1 (fun _ => true) ≠ benchAdaptY 1 (fun _ => false)`,
2. Genuine group adaptivity:
   `benchAdaptG true 1 (fun _ => true) ≠ benchAdaptG true 1 (fun _ => false)`,
3. Exact Bernoulli trajectory normalization:
   `∑ h : Fin 2 → Bool, queryPathProb (fun _ => 1/2) 2 h = 1`,
4. Sharp `m`-independent potential bound `≤ 12` and query-error `L²` bound `≤ 4`,
5. `adapt_bandit_multicalibration_high_prob_rat`: with probability `≥ 1 / 2`,
   `∑_{i, k} (adaptRealizedMultiCalErr h i k)^2 ≤ 80` and simultaneously for every `i : Bool`,
   `∑_k |adaptRealizedMultiCalErr h i k| ≤ 16`, AND
6. `adapt_bandit_omniprediction_high_prob_rat`: with probability `≥ 1 / 2` (on `adaptGoodTraj`),
   simultaneously subgroup fixed-action regret `≤ 34` for every `i, a : Bool` AND
   adaptive-hypothesis regret against `benchAdaptHyp` is `≤ 66`! -/
theorem bench_adapt_bandit_omniprediction_hp :
    let γ : ℚ := 1 / 2
    let δ : ℚ := 1 / 2
    let q : ℕ → ℚ := fun _ => γ
    benchAdaptY 1 (fun _ => true) ≠ benchAdaptY 1 (fun _ => false) ∧
    benchAdaptG true 1 (fun _ => true) ≠ benchAdaptG true 1 (fun _ => false) ∧
    (∑ h : Fin 2 → Bool, queryPathProb q 2 h = 1) ∧
    (∑ h : Fin 2 → Bool, queryPathProb q 2 h *
      (∑ i : Bool, ∑ k : Fin 3, (adaptMultiCalState benchAdaptG 1 q benchAdaptY 2 h (i, k)) ^ 2) ≤
        12) ∧
    (∑ h : Fin 2 → Bool, queryPathProb q 2 h *
      (∑ i : Bool, ∑ k : Fin 3, (adaptMultiCalQueryErr benchAdaptG 1 q benchAdaptY 2 h i k) ^ 2) ≤
        4) ∧
    (1 / 2 ≤
      ∑ h ∈ Finset.univ.filter (fun h : Fin 2 → Bool =>
        (∑ i : Bool, ∑ k : Fin 3,
          (adaptRealizedMultiCalErr benchAdaptG 1 q benchAdaptY 2 h i k) ^ 2 ≤ 80) ∧
        (∀ i : Bool,
          (∑ k : Fin 3, |adaptRealizedMultiCalErr benchAdaptG 1 q benchAdaptY 2 h i k|) ^ 2 ≤
            240) ∧
        (∀ i : Bool,
          ∑ k : Fin 3, |adaptRealizedMultiCalErr benchAdaptG 1 q benchAdaptY 2 h i k| ≤ 16)),
        queryPathProb q 2 h) ∧
    (1 / 2 ≤ ∑ h ∈ adaptGoodTraj benchAdaptG 1 q benchAdaptY γ δ 2, queryPathProb q 2 h) ∧
    (∀ h ∈ adaptGoodTraj benchAdaptG 1 q benchAdaptY γ δ 2,
      (∀ i a : Bool,
        ∑ t : Fin 2,
          benchAdaptG i t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
            (tentBayesLoss 1 benchZeroOneLoss benchZeroOneBR
                (adaptMultiCalForecast benchAdaptG 1 q benchAdaptY t.1
                  (pathPrefix (Nat.le_of_lt t.2) h))
                (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
              affLoss benchZeroOneLoss a
                (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤ 34) ∧
      (∑ t : Fin 2,
        (tentBayesLoss 1 benchZeroOneLoss benchZeroOneBR
            (adaptMultiCalForecast benchAdaptG 1 q benchAdaptY t.1
              (pathPrefix (Nat.le_of_lt t.2) h))
            (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
          affLoss benchZeroOneLoss
            (benchAdaptHyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
            (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤ 66)) := by
  intro γ δ q
  have hadaptY : benchAdaptY 1 (fun _ => true) ≠ benchAdaptY 1 (fun _ => false) := by
    norm_num [benchAdaptY]
  have hadaptG : benchAdaptG true 1 (fun _ => true) ≠ benchAdaptG true 1 (fun _ => false) := by
    norm_num [benchAdaptG, benchAdaptHyp]
  have hsum1 : ∑ h : Fin 2 → Bool, queryPathProb q 2 h = 1 := queryPathProb_sum_one q 2
  have hγ : 0 < γ := by dsimp [γ]; norm_num
  have hδ : 0 < δ := by dsimp [δ]; norm_num
  have hq : ∀ t, γ ≤ q t ∧ q t ≤ 1 := fun _ => by dsimp [q, γ]; norm_num
  have hpot :
      ∑ h : Fin 2 → Bool, queryPathProb q 2 h *
        (∑ i : Bool, ∑ k : Fin 3,
          (adaptMultiCalState benchAdaptG 1 q benchAdaptY 2 h (i, k)) ^ 2) ≤ 12 := by
    have h := adaptMultiCal_expected_pot_bound_rat benchAdaptG_bounds 1 hγ hq benchAdaptY_bounds 2
    have hnum : (2 + (Fintype.card Bool : ℚ) / γ) * ((2 : ℕ) : ℚ) = 12 := by
      dsimp [γ]; norm_num
    linarith
  have hqerr :
      ∑ h : Fin 2 → Bool, queryPathProb q 2 h *
        (∑ i : Bool, ∑ k : Fin 3,
          (adaptMultiCalQueryErr benchAdaptG 1 q benchAdaptY 2 h i k) ^ 2) ≤ 4 := by
    have h := adaptMultiCal_queryErr_l2_bound_rat benchAdaptG_bounds 1 hγ hq benchAdaptY_bounds 2
    have hnum : ((1 - γ) / γ) * (Fintype.card Bool : ℚ) * ((2 : ℕ) : ℚ) = 4 := by
      dsimp [γ]; norm_num
    linarith
  have hB : (4 * (1 + (Fintype.card Bool : ℚ) / γ) * ((2 : ℕ) : ℚ)) / δ = 80 := by
    dsimp [γ, δ]; norm_num
  have h3B : ((1 + 2 : ℕ) : ℚ) *
      ((4 * (1 + (Fintype.card Bool : ℚ) / γ) * ((2 : ℕ) : ℚ)) / δ) = 240 := by
    rw [hB]; norm_num
  have hsqrt240 : ratCeilSqrt 240 = 16 := by
    unfold ratCeilSqrt
    have hceil : ⌈(240 : ℚ)⌉₊ = 240 := by norm_num
    have hsq : Nat.sqrt 240 = 15 := by
      have hlt : Nat.sqrt 240 < 16 := Nat.sqrt_lt.mpr (by norm_num)
      have hge : 15 ≤ Nat.sqrt 240 := Nat.le_sqrt.mpr (by norm_num)
      omega
    rw [hceil, hsq]
    norm_num
  have hmc :
      1 / 2 ≤
        ∑ h ∈ Finset.univ.filter (fun h : Fin 2 → Bool =>
          (∑ i : Bool, ∑ k : Fin 3,
            (adaptRealizedMultiCalErr benchAdaptG 1 q benchAdaptY 2 h i k) ^ 2 ≤ 80) ∧
          (∀ i : Bool,
            (∑ k : Fin 3, |adaptRealizedMultiCalErr benchAdaptG 1 q benchAdaptY 2 h i k|) ^ 2 ≤
              240) ∧
          (∀ i : Bool,
            ∑ k : Fin 3, |adaptRealizedMultiCalErr benchAdaptG 1 q benchAdaptY 2 h i k| ≤ 16)),
          queryPathProb q 2 h := by
    have h := adapt_bandit_multicalibration_high_prob_rat
      benchAdaptG_bounds 1 hγ hδ hq benchAdaptY_bounds 2
    dsimp only at h
    have h1δ : (1 : ℚ) - δ = 1 / 2 := by dsimp [δ]; norm_num
    rw [h1δ] at h
    refine le_trans h (le_of_eq ?_)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext traj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h3B, hB, hsqrt240]
  have hbr : ∀ k : Fin 3, IsBayesAct benchZeroOneLoss (gridPt 1 k) (benchZeroOneBR (gridPt 1 k)) :=
    fun k a => by
      fin_cases k <;> cases a <;>
        norm_num [affLoss, benchZeroOneLoss, benchZeroOneBR, gridPt]
  have hL : ∀ a b, 0 ≤ benchZeroOneLoss a b ∧ benchZeroOneLoss a b ≤ 1 := fun a b => by
    cases a <;> cases b <;> norm_num [benchZeroOneLoss]
  rcases adapt_bandit_omniprediction_high_prob_rat.{0, 0}
      benchAdaptG_bounds 1 hγ hδ hq benchAdaptY_bounds 2 with ⟨hprob, hgrp, hhyp⟩
  have hprob' :
      1 / 2 ≤ ∑ h ∈ adaptGoodTraj benchAdaptG 1 q benchAdaptY γ δ 2, queryPathProb q 2 h := by
    have h1δ : (1 : ℚ) - δ = 1 / 2 := by dsimp [δ]; norm_num
    rw [h1δ] at hprob
    exact hprob
  have homni :
      ∀ h ∈ adaptGoodTraj benchAdaptG 1 q benchAdaptY γ δ 2,
        (∀ i a : Bool,
          ∑ t : Fin 2,
            benchAdaptG i t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
              (tentBayesLoss 1 benchZeroOneLoss benchZeroOneBR
                  (adaptMultiCalForecast benchAdaptG 1 q benchAdaptY t.1
                    (pathPrefix (Nat.le_of_lt t.2) h))
                  (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
                affLoss benchZeroOneLoss a
                  (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤ 34) ∧
        (∑ t : Fin 2,
          (tentBayesLoss 1 benchZeroOneLoss benchZeroOneBR
              (adaptMultiCalForecast benchAdaptG 1 q benchAdaptY t.1
                (pathPrefix (Nat.le_of_lt t.2) h))
              (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h)) -
            affLoss benchZeroOneLoss
              (benchAdaptHyp t.1 (pathPrefix (Nat.le_of_lt t.2) h))
              (benchAdaptY t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤ 66) := by
    intro h hh
    refine ⟨fun i a => ?_, ?_⟩
    · have h1 := hgrp h hh benchZeroOneLoss (L := 1) hL benchZeroOneBR hbr i a
      rw [h3B, hsqrt240] at h1
      have hnum : (2 * (1 : ℚ) / ((1 : ℕ) + 1 : ℚ)) * ((2 : ℕ) : ℚ) + 2 * (1 : ℚ) * 16 = 34 := by
        norm_num
      linarith
    · have h2 := hhyp h hh benchAdaptHyp id (fun _ _ _ => rfl)
        benchZeroOneLoss (L := 1) hL benchZeroOneBR hbr
      rw [h3B, hsqrt240] at h2
      have hnum :
          (2 * (1 : ℚ) / ((1 : ℕ) + 1 : ℚ)) * ((2 : ℕ) : ℚ) +
            2 * (1 : ℚ) * (Fintype.card Bool : ℚ) * 16 = 66 := by
        norm_num
      linarith
  exact ⟨hadaptY, hadaptG, hsum1, hpot, hqerr, hmc, hprob', homni⟩

end Benchmarks

end Rati.LogicalInduction.AdaptiveBanditOmniprediction
