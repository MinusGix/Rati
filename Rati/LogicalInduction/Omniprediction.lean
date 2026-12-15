/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.OnlineCalibration

/-!
# `ℚ`-Exact Proper Scoring Rules, Online Multicalibration, & Decision-Theoretic Omniprediction

This module builds a 100% `ℝ`-free, computable theory of strictly proper scoring rules,
Blackwell-approachability online multicalibration, and decision-theoretic omniprediction over `ℚ`,
extending `Rati/LogicalInduction/OnlineCalibration.lean`:

## Architecture & Main Results

1. **§1 Strictly Proper Scoring Rules over `ℚ` (Brier Score & Savage Characterization)**:
   * `brierScore (p y : ℚ) := (p - y) ^ 2`, `expBrierScore p q`, and the exact strict-propriety
     decomposition **`brierScore_expected_decomposition`**:
     `expBrierScore p q - expBrierScore q q = (p - q) ^ 2` (`brierScore_strictly_proper`).
   * General `BinaryScoringRule`, `ProperScoringRule`, Bregman divergence `bregmanDiv G d q p`,
     and convex-subgradient characterization (`IsSubgradOf`, `IsStrictSubgradOf`):
     - **`savage_proper_of_convex`** & **`savage_strictlyProper_of_strictConvex`**: every
       subgradient-induced Savage scoring rule is proper (strictly proper if strictly convex),
       with exact expected-loss excess equal to `bregmanDiv G d q p`.
     - **`savage_converse_subgrad`**: conversely, every `ProperScoringRule` induces a convex
       negative-entropy potential `G q = -S.eval q q` with subgradient `d p = S.s0 p - S.s1 p`.

2. **§2 Computable `ℚ`-Exact Online Multicalibration via Blackwell Approachability**:
   * Given a finite collection of bounded context/group indicators `C : ι → X → ℚ`
     (`0 ≤ C c x ≤ 1`) and the `(m + 2)`-point grid `fvGrid m`, constructs the 100% computable
     2-point Blackwell multicalibrated forecaster **`multiCalDist`** on `ι × Fin (m + 2) × Bool`.
   * **`multiCal_steering_le_zero`**: exact zero-slack Blackwell steering `≤ 0` simultaneously for
     EVERY context `x : X` and EVERY outcome `y ∈ [0, 1]` via the aggregated signed excess vector
     `mcSigned C m S x j = ∑ c, C c x * (max 0 (S (c, j, true)) - max 0 (S (c, j, false)))`.
   * **`multiCal_step_norm_le`**, **`multiCal_potential_bound`**, **`multiCal_l1_bound_rat`**, and
     **`multiCal_eps_guaranteed_rat`**: explicit finite-horizon
     `O((|ι| * (m + 2) / T)^{1/2} + 1/(m+1))` multicalibration error simultaneously across ALL
     groups `c : ι` against ANY adaptive context-and-outcome adversary!

3. **§3 Decision-Theoretic Omniprediction & Swap Regret**:
   * Affine-in-`y` bounded loss `affLoss ℓ a y = y * ℓ a true + (1 - y) * ℓ a false` and Bayes
     best-response predicate `IsBayesAct ℓ p aStar` (with witness `exists_bayesAct`).
   * **`multicalibration_implies_omniprediction_rat`**: any `ε`-multicalibrated forecaster for
     hypothesis indicator groups `C_{h, a}(x) = 1[h x = a]` guarantees EVERY downstream
     decision-maker playing `br_ℓ(p_t)` achieves cumulative expected loss within
     `2 * L * |A| * ε * T` of `h` — simultaneously for ALL `[0, L]`-bounded loss functions `ℓ`
     without knowing `ℓ`!
   * **`multicalibration_implies_omniprediction_signed_rat`**: signed `[-L, L]`-bounded variant
     with constant context + indicator groups (`≤ 2 * L * (|A| + 1) * ε * T`).
   * **`multiCal_is_online_omnipredictor_rat`**: end-to-end computable online omniprediction
     theorem composing §2 and §3 against any adaptive adversary.
   * **`calibrated_implies_no_action_swap_regret`** & **`fosterVohra_no_swap_regret_rat`**:
     connects online calibration directly to zero external/action swap regret!

4. **§4 Kernel-Verified Concrete Rational Benchmarks**:
   * Concrete Savage/Brier identity checks and an executable 2-group, 3-grid-point `multiCalDist`
     trajectory verified directly by Lean's kernel (`norm_num` / `decide`).
-/

namespace Rati.LogicalInduction.Omniprediction

open scoped BigOperators
open Rati.LogicalInduction Rati.LogicalInduction.Online
  Rati.LogicalInduction.OnlineCalibration

/-! ## §1 Strictly Proper Scoring Rules over `ℚ` (Brier & Savage Characterization) -/

section ProperScoringRules

/-- Brier (quadratic) loss score `(p - y) ^ 2` for probability forecast `p` and outcome `y`. -/
def brierScore (p y : ℚ) : ℚ :=
  (p - y) ^ 2

/-- Expected Brier score of forecast `p` under true Bernoulli probability `q`. -/
def expBrierScore (p q : ℚ) : ℚ :=
  q * brierScore p 1 + (1 - q) * brierScore p 0

/-- **Exact Brier Strict-Propriety Decomposition**:
`E_q[(p - Y)^2] - E_q[(q - Y)^2] = (p - q)^2`. -/
theorem brierScore_expected_decomposition (p q : ℚ) :
    expBrierScore p q - expBrierScore q q = (p - q) ^ 2 := by
  unfold expBrierScore brierScore
  ring

/-- Expected Brier score at the true probability equals Bernoulli variance `q * (1 - q)`. -/
theorem expBrierScore_self (q : ℚ) : expBrierScore q q = q * (1 - q) := by
  unfold expBrierScore brierScore
  ring

/-- **Strict Propriety of the Brier Score over `ℚ`**:
`E_q[Brier(q, Y)] ≤ E_q[Brier(p, Y)]`, with equality if and only if `p = q`. -/
theorem brierScore_strictly_proper (p q : ℚ) :
    expBrierScore q q ≤ expBrierScore p q ∧
      (expBrierScore p q = expBrierScore q q ↔ p = q) := by
  have hdec := brierScore_expected_decomposition p q
  refine ⟨by nlinarith [sq_nonneg (p - q)], ?_⟩
  constructor
  · intro heq
    have hsq : (p - q) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hpq
    subst hpq
    rfl

theorem brierScore_bounds {p y : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ brierScore p y ∧ brierScore p y ≤ 1 := by
  unfold brierScore
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- A binary loss-oriented scoring rule over `ℚ`, specified by losses `s1 p` (if `Y = 1`) and
`s0 p` (if `Y = 0`). Expected loss under `q` is `eval p q = q * s1 p + (1 - q) * s0 p`. -/
structure BinaryScoringRule where
  s1 : ℚ → ℚ
  s0 : ℚ → ℚ

namespace BinaryScoringRule

/-- Expected (or affine) loss `q * s1 p + (1 - q) * s0 p` of forecast `p` under probability `q`. -/
def eval (S : BinaryScoringRule) (p q : ℚ) : ℚ :=
  q * S.s1 p + (1 - q) * S.s0 p

/-- A scoring rule is **proper** on `[0, 1]` if reporting the true probability `q` minimizes
expected loss over all forecasts `p ∈ [0, 1]`. -/
def IsProper (S : BinaryScoringRule) : Prop :=
  ∀ p q : ℚ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → S.eval q q ≤ S.eval p q

/-- A scoring rule is **strictly proper** on `[0, 1]` if `q` is the unique minimizer. -/
def IsStrictlyProper (S : BinaryScoringRule) : Prop :=
  S.IsProper ∧
    ∀ p q : ℚ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → S.eval p q = S.eval q q → p = q

end BinaryScoringRule

/-- Bundled proper scoring rule over `ℚ`. -/
structure ProperScoringRule extends BinaryScoringRule where
  proper : toBinaryScoringRule.IsProper

/-- The Brier score packaged as a `ProperScoringRule`. -/
def brierRule : ProperScoringRule where
  s1 p := brierScore p 1
  s0 p := brierScore p 0
  proper p q _ _ _ _ := (brierScore_strictly_proper p q).1

theorem brierRule_strictlyProper : brierRule.toBinaryScoringRule.IsStrictlyProper :=
  ⟨brierRule.proper, fun p q _ _ _ _ h => (brierScore_strictly_proper p q).2.mp h⟩

/-- `d` is a **convex subgradient** of `G : ℚ → ℚ` on `[0, 1]`:
`G p + d p * (q - p) ≤ G q` for all `p, q ∈ [0, 1]`. -/
def IsSubgradOf (G d : ℚ → ℚ) : Prop :=
  ∀ p q : ℚ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → G p + d p * (q - p) ≤ G q

/-- `d` is a **strict convex subgradient** of `G : ℚ → ℚ` on `[0, 1]`:
strict inequality whenever `p ≠ q`. -/
def IsStrictSubgradOf (G d : ℚ → ℚ) : Prop :=
  IsSubgradOf G d ∧
    ∀ p q : ℚ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → p ≠ q → G p + d p * (q - p) < G q

/-- **Bregman divergence** over `ℚ` induced by `(G, d)`:
`D_G(q ‖ p) = G q - G p - d p * (q - p)`. -/
def bregmanDiv (G d : ℚ → ℚ) (q p : ℚ) : ℚ :=
  G q - G p - d p * (q - p)

theorem bregmanDiv_nonneg_of_subgrad {G d : ℚ → ℚ} (hG : IsSubgradOf G d)
    {p q : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ bregmanDiv G d q p := by
  unfold bregmanDiv
  linarith [hG p q hp0 hp1 hq0 hq1]

theorem bregmanDiv_pos_of_strictSubgrad {G d : ℚ → ℚ} (hG : IsStrictSubgradOf G d)
    {p q : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hne : p ≠ q) :
    0 < bregmanDiv G d q p := by
  unfold bregmanDiv
  linarith [hG.2 p q hp0 hp1 hq0 hq1 hne]

/-- **Savage / Bregman Scoring Rule** induced by a convex potential `G` and subgradient `d`:
`s1 p = -(G p + d p * (1 - p))`, `s0 p = -(G p - d p * p)`. -/
def savageRule (G d : ℚ → ℚ) : BinaryScoringRule where
  s1 p := -(G p + d p * (1 - p))
  s0 p := -(G p - d p * p)

/-- Exact Savage–Bregman identity: expected Savage loss equals `-G p - d p * (q - p)`, so
excess expected loss equals the Bregman divergence `bregmanDiv G d q p`! -/
theorem savageRule_eval_eq (G d : ℚ → ℚ) (p q : ℚ) :
    (savageRule G d).eval p q = -(G p + d p * (q - p)) := by
  unfold BinaryScoringRule.eval savageRule
  ring

theorem savageRule_excess_eq_bregman (G d : ℚ → ℚ) (p q : ℚ) :
    (savageRule G d).eval p q - (savageRule G d).eval q q = bregmanDiv G d q p := by
  rw [savageRule_eval_eq, savageRule_eval_eq]
  unfold bregmanDiv
  ring

/-- **Savage Sufficiency Theorem (`savage_proper_of_convex`)**:
Every convex potential `G` with subgradient `d` on `[0, 1]` induces a `ProperScoringRule`! -/
def savage_proper_of_convex (G d : ℚ → ℚ) (hG : IsSubgradOf G d) : ProperScoringRule where
  toBinaryScoringRule := savageRule G d
  proper p q hp0 hp1 hq0 hq1 := by
    have h := bregmanDiv_nonneg_of_subgrad hG hp0 hp1 hq0 hq1
    linarith [savageRule_excess_eq_bregman G d p q]

/-- **Strict Savage Sufficiency**: strict convexity yields a strictly proper scoring rule! -/
theorem savage_strictlyProper_of_strictConvex (G d : ℚ → ℚ) (hG : IsStrictSubgradOf G d) :
    (savageRule G d).IsStrictlyProper := by
  refine ⟨(savage_proper_of_convex G d hG.1).proper, fun p q hp0 hp1 hq0 hq1 heq => ?_⟩
  by_contra hne
  have hpos := bregmanDiv_pos_of_strictSubgrad hG hp0 hp1 hq0 hq1 hne
  linarith [savageRule_excess_eq_bregman G d p q]

/-- **Savage Converse Theorem (`savage_converse_subgrad`)**:
Every `ProperScoringRule S` has convex negative-entropy potential `G q = -S.eval q q` with
subgradient `d p = S.s0 p - S.s1 p`, and `S` coincides identically with `savageRule G d`! -/
theorem savage_converse_subgrad (S : ProperScoringRule) :
    let G : ℚ → ℚ := fun q => -S.eval q q
    let d : ℚ → ℚ := fun p => S.s0 p - S.s1 p
    IsSubgradOf G d ∧ ∀ p q, S.eval p q = (savageRule G d).eval p q := by
  intro G d
  have heval : ∀ p q, S.eval p q = -(G p + d p * (q - p)) := fun p q => by
    dsimp only [G, d, BinaryScoringRule.eval]
    ring
  refine ⟨fun p q hp0 hp1 hq0 hq1 => ?_, fun p q => by rw [heval p q, savageRule_eval_eq]⟩
  have hprop := S.proper p q hp0 hp1 hq0 hq1
  have h1 := heval p q
  have h2 : S.eval q q = -G q := by dsimp only [G]; ring
  linarith

/-- Brier score is the exact Savage rule of `G q = q^2 - q`, `d p = 2 * p - 1`. -/
theorem brierRule_eq_savageRule (p q : ℚ) :
    brierRule.eval p q = (savageRule (fun x => x ^ 2 - x) (fun x => 2 * x - 1)).eval p q := by
  rw [savageRule_eval_eq]
  unfold brierRule BinaryScoringRule.eval brierScore
  ring

end ProperScoringRules

/-! ## §2 Computable `ℚ`-Exact Online Multicalibration via Blackwell Approachability -/

section OnlineMulticalibration

variable {ι X : Type*} [Fintype ι]

/-- Effective aggregated signed Blackwell excess vector at context `x : X`:
`mcSigned C m S x j = ∑ c, C c x * (max 0 (S (c, j, true)) - max 0 (S (c, j, false)))`. -/
def mcSigned (C : ι → X → ℚ) (m : ℕ) (S : ι × Fin (m + 2) × Bool → ℚ) (x : X)
    (j : Fin (m + 2)) : ℚ :=
  ∑ c : ι, C c x * (max 0 (S (c, j, true)) - max 0 (S (c, j, false)))

/-- **Computable 2-Point Blackwell Multicalibrated Forecaster (`multiCalDist`)**:
Given context family `C : ι → X → ℚ`, grid parameter `m`, current Blackwell state
`S : ι × Fin (m + 2) × Bool → ℚ`, and current context `x : X`, computes the exact 2-point
sign-crossing mixture over `fvGrid m` with zero-slack Blackwell steering! -/
def multiCalDist (C : ι → X → ℚ) (m : ℕ) (S : ι × Fin (m + 2) × Bool → ℚ) (x : X) :
    Fin (m + 2) → ℚ :=
  let c := mcSigned C m S x
  if c ⟨0, by omega⟩ ≤ 0 then
    fun j => if j = ⟨0, by omega⟩ then 1 else 0
  else if 0 ≤ c ⟨m + 1, by omega⟩ then
    fun j => if j = ⟨m + 1, by omega⟩ then 1 else 0
  else
    let jStar := findCrossing m c m
    let a := c ⟨jStar.val, by omega⟩
    let b := -c ⟨jStar.val + 1, by omega⟩
    fun j =>
      if j = ⟨jStar.val, by omega⟩ then b / (a + b)
      else if j = ⟨jStar.val + 1, by omega⟩ then a / (a + b)
      else 0

theorem multiCalDist_nonneg (C : ι → X → ℚ) (m : ℕ) (S : ι × Fin (m + 2) × Bool → ℚ)
    (x : X) (j : Fin (m + 2)) : 0 ≤ multiCalDist C m S x j := by
  unfold multiCalDist
  dsimp only
  split_ifs with h0 hlast
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    have hspec := findCrossing_spec m (mcSigned C m S x) (not_le.mp h0) (not_le.mp hlast).le
    have ha : 0 < mcSigned C m S x ⟨(findCrossing m (mcSigned C m S x) m).val, by omega⟩ :=
      hspec.1
    have hb : 0 ≤ -mcSigned C m S x ⟨(findCrossing m (mcSigned C m S x) m).val + 1, by omega⟩ :=
      neg_nonneg.mpr hspec.2
    split_ifs
    · exact div_nonneg hb (by linarith)
    · exact div_nonneg ha.le (by linarith)
    · norm_num

theorem multiCalDist_sum_one (C : ι → X → ℚ) (m : ℕ) (S : ι × Fin (m + 2) × Bool → ℚ) (x : X) :
    ∑ j : Fin (m + 2), multiCalDist C m S x j = 1 := by
  unfold multiCalDist
  dsimp only
  split_ifs with h0 hlast
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · set c := mcSigned C m S x
    set jStar := findCrossing m c m
    set j₁ : Fin (m + 2) := ⟨jStar.val, by omega⟩
    set j₂ : Fin (m + 2) := ⟨jStar.val + 1, by omega⟩
    have hne12 : j₁ ≠ j₂ := by
      intro h
      have hv : j₁.val = j₂.val := congrArg Fin.val h
      dsimp [j₁, j₂] at hv; omega
    have hspec := findCrossing_spec m c (not_le.mp h0) (not_le.mp hlast).le
    have ha : 0 < c j₁ := hspec.1
    have hb : 0 ≤ -c j₂ := neg_nonneg.mpr hspec.2
    have hden : 0 < c j₁ + -c j₂ := by linarith
    have hsplit :
        ∑ j : Fin (m + 2),
          (if j = j₁ then -c j₂ / (c j₁ + -c j₂)
           else if j = j₂ then c j₁ / (c j₁ + -c j₂)
           else 0) =
        ∑ j : Fin (m + 2),
          ((if j = j₁ then -c j₂ / (c j₁ + -c j₂) else 0) +
           (if j = j₂ then c j₁ / (c j₁ + -c j₂) else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj1 : j = j₁
      · subst hj1
        simp only [↓reduceIte, hne12, add_zero]
      · simp only [hj1, ↓reduceIte, zero_add]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [ne_of_gt hden]
    ring

/-- Per-round multicalibration Blackwell step vector on `ι × Fin (m + 2) × Bool`:
- `(c, j, true)` tracks under-forecasting excess `C c x * μ j * (y - p_j - δ)`,
- `(c, j, false)` tracks over-forecasting excess `C c x * μ j * (p_j - y - δ)`. -/
def mcStepVec (C : ι → X → ℚ) (m : ℕ) (x : X) (μ : Fin (m + 2) → ℚ) (y : ℚ)
    (cjb : ι × Fin (m + 2) × Bool) : ℚ :=
  C cjb.1 x * fvStepVec m μ y cjb.2

/-- **Exact Zero-Slack Multicalibration Blackwell Steering (`multiCal_steering_le_zero`)**:
For **EVERY** nonnegative context family `0 ≤ C c x`, **EVERY** state `S`, **EVERY** context `x`,
and **EVERY** outcome `y ∈ [0, 1]`,
`∑_{cjb} max 0 (S cjb) * mcStepVec C m x (multiCalDist C m S x) y cjb ≤ 0`! -/
theorem multiCal_steering_le_zero (C : ι → X → ℚ) (hC0 : ∀ c x, 0 ≤ C c x)
    (m : ℕ) (S : ι × Fin (m + 2) × Bool → ℚ) (x : X) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ cjb : ι × Fin (m + 2) × Bool,
      max 0 (S cjb) * mcStepVec C m x (multiCalDist C m S x) y cjb ≤ 0 := by
  let μ := multiCalDist C m S x
  let A : Fin (m + 2) → ℚ := fun j => ∑ c : ι, C c x * max 0 (S (c, j, true))
  let B : Fin (m + 2) → ℚ := fun j => ∑ c : ι, C c x * max 0 (S (c, j, false))
  let ceff : Fin (m + 2) → ℚ := mcSigned C m S x
  have hA_nn : ∀ j, 0 ≤ A j := fun j =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hC0 c x) (le_max_left 0 _)
  have hB_nn : ∀ j, 0 ≤ B j := fun j =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hC0 c x) (le_max_left 0 _)
  have hceff_eq : ∀ j, ceff j = A j - B j := fun j => by
    dsimp only [ceff, mcSigned, A, B]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  -- Collapse the `(ι × Bool)` factors into `∑_j μ j * (ceff j * (y - p_j) - (A j + B j) * δ)`
  have hsum_eq :
      ∑ cjb : ι × Fin (m + 2) × Bool, max 0 (S cjb) * mcStepVec C m x μ y cjb =
      ∑ j : Fin (m + 2), μ j * (ceff j * (y - fvGrid m j) - (A j + B j) * fvSlack m) := by
    rw [Fintype.sum_prod_type]
    have hswap :
        ∑ c : ι, ∑ jb : Fin (m + 2) × Bool,
            max 0 (S (c, jb)) * mcStepVec C m x μ y (c, jb) =
        ∑ j : Fin (m + 2), ∑ c : ι,
            (max 0 (S (c, j, true)) * mcStepVec C m x μ y (c, j, true) +
             max 0 (S (c, j, false)) * mcStepVec C m x μ y (c, j, false)) := by
      calc ∑ c : ι, ∑ jb : Fin (m + 2) × Bool,
              max 0 (S (c, jb)) * mcStepVec C m x μ y (c, jb)
          = ∑ c : ι, ∑ j : Fin (m + 2),
              (max 0 (S (c, j, true)) * mcStepVec C m x μ y (c, j, true) +
               max 0 (S (c, j, false)) * mcStepVec C m x μ y (c, j, false)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ => Fintype.sum_bool _
        _ = _ := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner :
        ∑ c : ι,
          (max 0 (S (c, j, true)) * mcStepVec C m x μ y (c, j, true) +
           max 0 (S (c, j, false)) * mcStepVec C m x μ y (c, j, false)) =
        ∑ c : ι,
          (μ j * (C c x * (max 0 (S (c, j, true)) - max 0 (S (c, j, false)))) *
              (y - fvGrid m j) -
           μ j * (C c x * max 0 (S (c, j, true)) + C c x * max 0 (S (c, j, false))) *
              fvSlack m) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [mcStepVec, fvStepVec]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    rw [hinner, Finset.sum_sub_distrib]
    have h1 :
        ∑ c : ι, μ j * (C c x * (max 0 (S (c, j, true)) - max 0 (S (c, j, false)))) *
            (y - fvGrid m j) =
        μ j * ceff j * (y - fvGrid m j) := by
      dsimp only [ceff, mcSigned]
      rw [Finset.mul_sum, Finset.sum_mul]
    have h2 :
        ∑ c : ι, μ j * (C c x * max 0 (S (c, j, true)) + C c x * max 0 (S (c, j, false))) *
            fvSlack m =
        μ j * (A j + B j) * fvSlack m := by
      dsimp only [A, B]
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2]
    ring
  rw [hsum_eq]
  dsimp only [μ]
  unfold multiCalDist
  dsimp only
  by_cases h0 : mcSigned C m S x ⟨0, by omega⟩ ≤ 0
  · simp only [h0, ↓reduceIte]
    have hsingle :
        ∑ j : Fin (m + 2),
          (if j = ⟨0, by omega⟩ then (1 : ℚ) else 0) *
            (ceff j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
        ceff ⟨0, by omega⟩ * (y - fvGrid m ⟨0, by omega⟩) -
          (A ⟨0, by omega⟩ + B ⟨0, by omega⟩) * fvSlack m := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsingle, fvGrid_zero, sub_zero]
    have h1 : ceff ⟨0, by omega⟩ * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hy0
    have h2 : 0 ≤ (A ⟨0, by omega⟩ + B ⟨0, by omega⟩) * fvSlack m :=
      mul_nonneg (add_nonneg (hA_nn _) (hB_nn _)) (fvSlack_pos m).le
    linarith
  · simp only [h0, ↓reduceIte]
    by_cases hlast : 0 ≤ mcSigned C m S x ⟨m + 1, by omega⟩
    · simp only [hlast, ↓reduceIte]
      have hsingle :
          ∑ j : Fin (m + 2),
            (if j = ⟨m + 1, by omega⟩ then (1 : ℚ) else 0) *
              (ceff j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
          ceff ⟨m + 1, by omega⟩ * (y - fvGrid m ⟨m + 1, by omega⟩) -
            (A ⟨m + 1, by omega⟩ + B ⟨m + 1, by omega⟩) * fvSlack m := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsingle, fvGrid_last]
      have h1 : ceff ⟨m + 1, by omega⟩ * (y - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlast (by linarith)
      have h2 : 0 ≤ (A ⟨m + 1, by omega⟩ + B ⟨m + 1, by omega⟩) * fvSlack m :=
        mul_nonneg (add_nonneg (hA_nn _) (hB_nn _)) (fvSlack_pos m).le
      linarith
    · simp only [hlast, ↓reduceIte]
      set jStar := findCrossing m (mcSigned C m S x) m
      set j₁ : Fin (m + 2) := ⟨jStar.val, by omega⟩
      set j₂ : Fin (m + 2) := ⟨jStar.val + 1, by omega⟩
      have hne12 : j₁ ≠ j₂ := by
        intro h
        have hv : j₁.val = j₂.val := congrArg Fin.val h
        dsimp [j₁, j₂] at hv; omega
      have hspec := findCrossing_spec m (mcSigned C m S x) (not_le.mp h0) (not_le.mp hlast).le
      set a := ceff j₁
      set b := -ceff j₂
      have ha : 0 < a := hspec.1
      have hb : 0 ≤ b := neg_nonneg.mpr hspec.2
      have hab_pos : 0 < a + b := by linarith
      have htwo :
          ∑ j : Fin (m + 2),
            (if j = j₁ then b / (a + b)
             else if j = j₂ then a / (a + b)
             else 0) * (ceff j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
          (b / (a + b)) * (ceff j₁ * (y - fvGrid m j₁) - (A j₁ + B j₁) * fvSlack m) +
          (a / (a + b)) * (ceff j₂ * (y - fvGrid m j₂) - (A j₂ + B j₂) * fvSlack m) := by
        have hsplit :
            ∑ j : Fin (m + 2),
              (if j = j₁ then b / (a + b)
               else if j = j₂ then a / (a + b)
               else 0) * (ceff j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
            ∑ j : Fin (m + 2),
              ((if j = j₁ then (b / (a + b)) *
                  (ceff j * (y - fvGrid m j) - (A j + B j) * fvSlack m) else 0) +
               (if j = j₂ then (a / (a + b)) *
                  (ceff j * (y - fvGrid m j) - (A j + B j) * fvSlack m) else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj1 : j = j₁
          · subst hj1; simp only [↓reduceIte, hne12, add_zero]
          · by_cases hj2 : j = j₂
            · subst hj2; simp only [hj1, ↓reduceIte, zero_add]
            · simp only [hj1, hj2, ↓reduceIte, zero_mul, add_zero]
        rw [hsplit, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [htwo]
      have ha_le : a ≤ A j₁ + B j₁ := by
        have := hceff_eq j₁; linarith [hB_nn j₁]
      have hb_le : b ≤ A j₂ + B j₂ := by
        have := hceff_eq j₂; linarith [hA_nn j₂]
      have hterm1 : (b / (a + b)) * (ceff j₁ * (y - fvGrid m j₁) - (A j₁ + B j₁) * fvSlack m) ≤
          (b / (a + b)) * (a * (y - fvGrid m j₁) - a * fvSlack m) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hb hab_pos.le)
        nlinarith [fvSlack_pos m]
      have hterm2 : (a / (a + b)) * (ceff j₂ * (y - fvGrid m j₂) - (A j₂ + B j₂) * fvSlack m) ≤
          (a / (a + b)) * ((-b) * (y - fvGrid m j₂) - b * fvSlack m) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ha.le hab_pos.le)
        have hcj2 : ceff j₂ = -b := by dsimp [b]; ring
        rw [hcj2]
        nlinarith [fvSlack_pos m]
      have hcancel :
          (b / (a + b)) * (a * (y - fvGrid m j₁) - a * fvSlack m) +
          (a / (a + b)) * ((-b) * (y - fvGrid m j₂) - b * fvSlack m) = 0 := by
        have hstep := fvGrid_step m jStar
        have hdiff : fvGrid m j₂ - fvGrid m j₁ = 2 * fvSlack m := by
          dsimp [j₁, j₂]
          rw [hstep]
          unfold fvSlack
          have hne : (m + 1 : ℚ) ≠ 0 := by positivity
          field_simp [hne]
        have hab_ne : a + b ≠ 0 := ne_of_gt hab_pos
        calc (b / (a + b)) * (a * (y - fvGrid m j₁) - a * fvSlack m) +
              (a / (a + b)) * ((-b) * (y - fvGrid m j₂) - b * fvSlack m)
            = (a * b / (a + b)) * ((fvGrid m j₂ - fvGrid m j₁) - 2 * fvSlack m) := by
              field_simp [hab_ne]; ring
          _ = 0 := by rw [hdiff, sub_self, mul_zero]
      linarith

/-- Per-round squared-norm bound `∑_{cjb} (mcStepVec C m x μ y cjb)^2 ≤ (5 / 2) * |ι|`. -/
theorem multiCal_step_norm_le (C : ι → X → ℚ) (hC : ∀ c x, 0 ≤ C c x ∧ C c x ≤ 1)
    (m : ℕ) (x : X) {μ : Fin (m + 2) → ℚ}
    (hμ0 : ∀ j, 0 ≤ μ j) (hμ1 : ∑ j, μ j = 1) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ cjb : ι × Fin (m + 2) × Bool, mcStepVec C m x μ y cjb ^ 2 ≤
      (5 / 2 : ℚ) * (Fintype.card ι : ℚ) := by
  rw [Fintype.sum_prod_type]
  calc ∑ c : ι, ∑ jb : Fin (m + 2) × Bool, mcStepVec C m x μ y (c, jb) ^ 2
      ≤ ∑ _c : ι, (5 / 2 : ℚ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hfactor :
            ∑ jb : Fin (m + 2) × Bool, mcStepVec C m x μ y (c, jb) ^ 2 =
            C c x ^ 2 * ∑ jb : Fin (m + 2) × Bool, fvStepVec m μ y jb ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun jb _ => ?_
          unfold mcStepVec
          ring
        rw [hfactor]
        have hc2 : C c x ^ 2 ≤ 1 := by nlinarith [(hC c x).1, (hC c x).2]
        have hfv := fosterVohra_step_norm_le m hμ0 hμ1 hy0 hy1
        have hfv_nn : 0 ≤ ∑ jb : Fin (m + 2) × Bool, fvStepVec m μ y jb ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [sq_nonneg (C c x)]
    _ = (5 / 2 : ℚ) * (Fintype.card ι : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Computable Blackwell multicalibration state against an **adaptive** context-and-outcome
adversary `(ctx, adv)`: on round `t`, `ctx` observes state `S_t` and chooses context `x_t`, the
forecaster outputs `μ_t = multiCalDist C m S_t x_t`, and `adv` observes `(x_t, μ_t)` and chooses
`y_t ∈ [0, 1]`. -/
def multiCalState (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) :
    ℕ → ι × Fin (m + 2) × Bool → ℚ
  | 0 => fun _ => 0
  | t + 1 =>
    let S := multiCalState C m ctx adv t
    let x := ctx t S
    let μ := multiCalDist C m S x
    let y := adv t x μ
    fun cjb => S cjb + mcStepVec C m x μ y cjb

/-- Day-`t` context chosen by the adaptive adversary. -/
def multiCalCtx (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (t : ℕ) : X :=
  ctx t (multiCalState C m ctx adv t)

/-- Day-`t` forecast distribution produced by `multiCalDist`. -/
def multiCalForecast (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (t : ℕ) : Fin (m + 2) → ℚ :=
  multiCalDist C m (multiCalState C m ctx adv t) (multiCalCtx C m ctx adv t)

/-- Day-`t` outcome chosen by the adaptive adversary. -/
def multiCalOutcome (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (t : ℕ) : ℚ :=
  adv t (multiCalCtx C m ctx adv t) (multiCalForecast C m ctx adv t)

/-- Cumulative group-`c`, bucket-`j` signed multicalibration error over `T` rounds. -/
def mcError (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) (c : ι) (j : Fin (m + 2)) : ℚ :=
  ∑ t ∈ Finset.range T,
    C c (multiCalCtx C m ctx adv t) *
      multiCalForecast C m ctx adv t j *
      (multiCalOutcome C m ctx adv t - fvGrid m j)

/-- Cumulative group-`c`, bucket-`j` expected frequency weight over `T` rounds. -/
def mcCount (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) (c : ι) (j : Fin (m + 2)) : ℚ :=
  ∑ t ∈ Finset.range T,
    C c (multiCalCtx C m ctx adv t) * multiCalForecast C m ctx adv t j

theorem mcCount_sum_le (C : ι → X → ℚ) (hC1 : ∀ c x, C c x ≤ 1) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) (c : ι) :
    ∑ j : Fin (m + 2), mcCount C m ctx adv T c j ≤ (T : ℚ) := by
  unfold mcCount
  rw [Finset.sum_comm]
  calc ∑ t ∈ Finset.range T, ∑ j : Fin (m + 2),
          C c (multiCalCtx C m ctx adv t) * multiCalForecast C m ctx adv t j
      = ∑ t ∈ Finset.range T, C c (multiCalCtx C m ctx adv t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum, multiCalForecast, multiCalDist_sum_one, mul_one]
    _ ≤ ∑ _t ∈ Finset.range T, (1 : ℚ) := Finset.sum_le_sum fun t _ => hC1 c _
    _ = (T : ℚ) := by simp

theorem multiCalState_true_eq (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) (c : ι) (j : Fin (m + 2)) :
    multiCalState C m ctx adv T (c, j, true) =
      mcError C m ctx adv T c j - fvSlack m * mcCount C m ctx adv T c j := by
  induction T with
  | zero => simp [multiCalState, mcError, mcCount]
  | succ T ih =>
    conv_lhs => unfold multiCalState
    dsimp only [mcStepVec, fvStepVec]
    simp only [↓reduceIte]
    rw [ih]
    unfold mcError mcCount
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change _ + C c (multiCalCtx C m ctx adv T) *
      (multiCalForecast C m ctx adv T j *
        (multiCalOutcome C m ctx adv T - fvGrid m j - fvSlack m)) = _
    ring

theorem multiCalState_false_eq (C : ι → X → ℚ) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) (c : ι) (j : Fin (m + 2)) :
    multiCalState C m ctx adv T (c, j, false) =
      -mcError C m ctx adv T c j - fvSlack m * mcCount C m ctx adv T c j := by
  induction T with
  | zero => simp [multiCalState, mcError, mcCount]
  | succ T ih =>
    conv_lhs => unfold multiCalState
    dsimp only [mcStepVec, fvStepVec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    unfold mcError mcCount
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change _ + C c (multiCalCtx C m ctx adv T) *
      (multiCalForecast C m ctx adv T j *
        (fvGrid m j - multiCalOutcome C m ctx adv T - fvSlack m)) = _
    ring

/-- **Blackwell Potential Bound for Online Multicalibration**:
`blackwellPot (multiCalState C m ctx adv T) ≤ (5 / 2) * |ι| * T`. -/
theorem multiCal_potential_bound (C : ι → X → ℚ) (hC : ∀ c x, 0 ≤ C c x ∧ C c x ≤ 1) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ)
    (hadv : ∀ t x μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t x μ ∧ adv t x μ ≤ 1)
    (T : ℕ) :
    blackwellPot (multiCalState C m ctx adv T) ≤
      (5 / 2 : ℚ) * (Fintype.card ι : ℚ) * (T : ℚ) := by
  have hpot := blackwell_potential_bound
    (multiCalState C m ctx adv)
    (fun t cjb => mcStepVec C m (multiCalCtx C m ctx adv t)
      (multiCalForecast C m ctx adv t) (multiCalOutcome C m ctx adv t) cjb)
    (fun _ => (5 / 2 : ℚ) * (Fintype.card ι : ℚ))
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun t => by
      have hy := hadv t (multiCalCtx C m ctx adv t) (multiCalForecast C m ctx adv t)
        (multiCalDist_nonneg C m _ _) (multiCalDist_sum_one C m _ _)
      exact multiCal_steering_le_zero C (fun c x => (hC c x).1) m
        (multiCalState C m ctx adv t) (multiCalCtx C m ctx adv t) hy.1 hy.2)
    (fun t => by
      have hy := hadv t (multiCalCtx C m ctx adv t) (multiCalForecast C m ctx adv t)
        (multiCalDist_nonneg C m _ _) (multiCalDist_sum_one C m _ _)
      exact multiCal_step_norm_le C hC m (multiCalCtx C m ctx adv t)
        (multiCalDist_nonneg C m _ _) (multiCalDist_sum_one C m _ _) hy.1 hy.2)
    T
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
    using hpot

/-- **FLAGSHIP `ℚ`-EXACT ONLINE MULTICALIBRATION BOUND (`multiCal_l1_bound_rat`)**:
Against ANY adaptive context-and-outcome `[0, 1]` adversary `(ctx, adv)`, for EVERY group `c : ι`,
EVERY grid parameter `m : ℕ`, and EVERY horizon `T ≥ 1`, the group-`c` average `L1` calibration
error `calErr c := (∑_j |mcError c j|) / T` satisfies:
`max 0 (calErr c - 1 / (2 * (m + 1))) ^ 2 ≤ (5 / 2) * |ι| * (m + 2) / T`! -/
theorem multiCal_l1_bound_rat (C : ι → X → ℚ) (hC : ∀ c x, 0 ≤ C c x ∧ C c x ≤ 1) (m : ℕ)
    (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
    (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ)
    (hadv : ∀ t x μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t x μ ∧ adv t x μ ≤ 1)
    {T : ℕ} (hT : 0 < T) (c : ι) :
    let calErr := (∑ j : Fin (m + 2), |mcError C m ctx adv T c j|) / (T : ℚ)
    max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ^ 2 ≤
      (5 / 2 : ℚ) * (Fintype.card ι : ℚ) * ((m + 2 : ℕ) : ℚ) / (T : ℚ) := by
  intro calErr
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hT
  let ex : Fin (m + 2) → ℚ := fun j =>
    max 0 (|mcError C m ctx adv T c j| - fvSlack m * mcCount C m ctx adv T c j)
  have hex_sq : ∀ j : Fin (m + 2),
      ex j ^ 2 ≤
        max 0 (multiCalState C m ctx adv T (c, j, true)) ^ 2 +
        max 0 (multiCalState C m ctx adv T (c, j, false)) ^ 2 := by
    intro j
    have ht := multiCalState_true_eq C m ctx adv T c j
    have hf := multiCalState_false_eq C m ctx adv T c j
    dsimp only [ex]
    by_cases hE : 0 ≤ mcError C m ctx adv T c j
    · rw [abs_of_nonneg hE, ← ht]
      linarith [sq_nonneg (max 0 (multiCalState C m ctx adv T (c, j, false)))]
    · rw [abs_of_neg (not_le.mp hE), ← hf]
      linarith [sq_nonneg (max 0 (multiCalState C m ctx adv T (c, j, true)))]
  have hsum_ex_sq : ∑ j : Fin (m + 2), ex j ^ 2 ≤
      (5 / 2 : ℚ) * (Fintype.card ι : ℚ) * (T : ℚ) := by
    calc ∑ j : Fin (m + 2), ex j ^ 2
        ≤ ∑ j : Fin (m + 2),
            (max 0 (multiCalState C m ctx adv T (c, j, true)) ^ 2 +
             max 0 (multiCalState C m ctx adv T (c, j, false)) ^ 2) :=
          Finset.sum_le_sum fun j _ => hex_sq j
      _ = ∑ jb : Fin (m + 2) × Bool, max 0 (multiCalState C m ctx adv T (c, jb)) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_bool]
      _ ≤ ∑ c' : ι, ∑ jb : Fin (m + 2) × Bool,
            max 0 (multiCalState C m ctx adv T (c', jb)) ^ 2 :=
          Finset.single_le_sum
            (f := fun c' => ∑ jb : Fin (m + 2) × Bool,
              max 0 (multiCalState C m ctx adv T (c', jb)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ c)
      _ = blackwellPot (multiCalState C m ctx adv T) := by
          unfold blackwellPot
          exact (Fintype.sum_prod_type
            (fun cjb : ι × Fin (m + 2) × Bool =>
              max 0 (multiCalState C m ctx adv T cjb) ^ 2)).symm
      _ ≤ (5 / 2 : ℚ) * (Fintype.card ι : ℚ) * (T : ℚ) :=
          multiCal_potential_bound C hC m ctx adv hadv T
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2))) ex
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_ex_bound : (∑ j : Fin (m + 2), ex j) ^ 2 ≤
      ((m + 2 : ℕ) : ℚ) * ((5 / 2 : ℚ) * (Fintype.card ι : ℚ) * (T : ℚ)) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsum_ex_sq (Nat.cast_nonneg _))
  have hcal_le : calErr - 1 / (2 * (m + 1 : ℚ)) ≤ (∑ j : Fin (m + 2), ex j) / (T : ℚ) := by
    have hcnt := mcCount_sum_le C (fun c' x => (hC c' x).2) m ctx adv T c
    have hnum :
        (∑ j : Fin (m + 2), |mcError C m ctx adv T c j|) - fvSlack m * (T : ℚ) ≤
          ∑ j : Fin (m + 2), ex j := by
      have h1 : fvSlack m * (∑ j : Fin (m + 2), mcCount C m ctx adv T c j) ≤
          fvSlack m * (T : ℚ) :=
        mul_le_mul_of_nonneg_left hcnt (fvSlack_pos m).le
      have h2 :
          (∑ j : Fin (m + 2), |mcError C m ctx adv T c j|) -
            fvSlack m * (∑ j : Fin (m + 2), mcCount C m ctx adv T c j) ≤
          ∑ j : Fin (m + 2), ex j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ => le_max_right 0 _
      linarith
    dsimp only [calErr]
    have h1 : 1 / (2 * (m + 1 : ℚ)) = fvSlack m := rfl
    rw [h1, sub_le_iff_le_add, div_le_iff₀ hTpos]
    have h2 : ((∑ j : Fin (m + 2), ex j) / (T : ℚ) + fvSlack m) * (T : ℚ) =
        (∑ j : Fin (m + 2), ex j) + fvSlack m * (T : ℚ) := by
      field_simp [ne_of_gt hTpos]
    linarith
  have hex_sum_nn : 0 ≤ (∑ j : Fin (m + 2), ex j) / (T : ℚ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => le_max_left 0 _) hTpos.le
  have hmax_le : max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ≤
      (∑ j : Fin (m + 2), ex j) / (T : ℚ) :=
    max_le hex_sum_nn hcal_le
  have hsq_le : max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ^ 2 ≤
      ((∑ j : Fin (m + 2), ex j) / (T : ℚ)) ^ 2 := by
    have hnn : 0 ≤ max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) := le_max_left 0 _
    nlinarith
  calc max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ^ 2
      ≤ ((∑ j : Fin (m + 2), ex j) / (T : ℚ)) ^ 2 := hsq_le
    _ = (∑ j : Fin (m + 2), ex j) ^ 2 / (T : ℚ) ^ 2 := div_pow _ _ 2
    _ ≤ (((m + 2 : ℕ) : ℚ) * ((5 / 2 : ℚ) * (Fintype.card ι : ℚ) * (T : ℚ))) / (T : ℚ) ^ 2 :=
        div_le_div_of_nonneg_right hsum_ex_bound (sq_nonneg _)
    _ = (5 / 2 : ℚ) * (Fintype.card ι : ℚ) * ((m + 2 : ℕ) : ℚ) / (T : ℚ) := by
        field_simp [ne_of_gt hTpos]

/-- **Explicit `ε`-Online Multicalibration Theorem over `ℚ` (`multiCal_eps_guaranteed_rat`)**:
For EVERY finite bounded context class `C : ι → X → ℚ` and EVERY `ε > 0`, there exist explicit
`m, T₀ : ℕ` (`0 < T₀`) such that against EVERY adaptive adversary `(ctx, adv)` and EVERY `T ≥ T₀`,
`multiCalDist C m` achieves `≤ ε` average `L1` calibration error on ALL groups `c`! -/
theorem multiCal_eps_guaranteed_rat (C : ι → X → ℚ) (hC : ∀ c x, 0 ≤ C c x ∧ C c x ≤ 1)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (ctx : ℕ → (ι × Fin (m + 2) × Bool → ℚ) → X)
        (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ),
        (∀ t x μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t x μ ∧ adv t x μ ≤ 1) →
        ∀ T ≥ T₀, ∀ c : ι,
          (∑ j : Fin (m + 2), |mcError C m ctx adv T c j|) / (T : ℚ) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_slack : 1 / (2 * (m + 1 : ℚ)) ≤ ε / 2 := by
    have h1 : 1 < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨T₀, hT₀⟩ :=
    exists_nat_gt ((10 * (Fintype.card ι : ℚ) * ((m + 2 : ℕ) : ℚ)) / (ε ^ 2))
  refine ⟨m, T₀ + 1, Nat.succ_pos T₀, fun ctx adv hadv T hT c => ?_⟩
  have hTpos : 0 < T := by omega
  have hcal := multiCal_l1_bound_rat C hC m ctx adv hadv hTpos c
  set calErr := (∑ j : Fin (m + 2), |mcError C m ctx adv T c j|) / (T : ℚ)
  have hT_gt : (10 * (Fintype.card ι : ℚ) * ((m + 2 : ℕ) : ℚ)) / (ε ^ 2) < (T : ℚ) := by
    have hle : (T₀ : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : T₀ < T)
    linarith
  have hbound_le :
      (5 / 2 : ℚ) * (Fintype.card ι : ℚ) * ((m + 2 : ℕ) : ℚ) / (T : ℚ) ≤ (ε / 2) ^ 2 := by
    have hTcast : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hTpos
    have h1 : 10 * (Fintype.card ι : ℚ) * ((m + 2 : ℕ) : ℚ) < (T : ℚ) * ε ^ 2 :=
      (div_lt_iff₀ (by positivity)).mp hT_gt
    rw [div_le_iff₀ hTcast]
    nlinarith
  have hsq : max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ^ 2 ≤ (ε / 2) ^ 2 :=
    le_trans hcal hbound_le
  have hlin : max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ≤ ε / 2 := by
    have hnn : 0 ≤ max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) := le_max_left 0 _
    nlinarith
  have hsub : calErr - 1 / (2 * (m + 1 : ℚ)) ≤ ε / 2 := le_trans (le_max_right 0 _) hlin
  linarith

end OnlineMulticalibration

/-! ## §3 Decision-Theoretic Omniprediction & Swap Regret -/

section Omniprediction

variable {ι X A : Type*}

/-- Affine-in-`y` bounded loss `ℓ(a, y) = y * ℓ(a, true) + (1 - y) * ℓ(a, false)`. -/
def affLoss (ℓ : A → Bool → ℚ) (a : A) (y : ℚ) : ℚ :=
  y * ℓ a true + (1 - y) * ℓ a false

/-- Exact affine difference identity:
`affLoss ℓ a y - affLoss ℓ a p = (y - p) * (ℓ a true - ℓ a false)`. -/
theorem affLoss_sub (ℓ : A → Bool → ℚ) (a : A) (y p : ℚ) :
    affLoss ℓ a y - affLoss ℓ a p = (y - p) * (ℓ a true - ℓ a false) := by
  unfold affLoss
  ring

/-- Bayes-optimal action at probability forecast `p` for loss function `ℓ`. -/
def IsBayesAct (ℓ : A → Bool → ℚ) (p : ℚ) (aStar : A) : Prop :=
  ∀ a : A, affLoss ℓ aStar p ≤ affLoss ℓ a p

/-- Every nonempty finite action space admits a Bayes-optimal action for every `ℓ` and `p`. -/
theorem exists_bayesAct [Finite A] [Nonempty A] (ℓ : A → Bool → ℚ) (p : ℚ) :
    ∃ aStar : A, IsBayesAct ℓ p aStar := by
  have := Fintype.ofFinite A
  obtain ⟨aStar, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun a => affLoss ℓ a p) Finset.univ_nonempty
  exact ⟨aStar, fun a => hmin a (Finset.mem_univ a)⟩

/-- Abstract `ε`-multicalibration predicate for a forecast trajectory `(μ, x, y)` on a finite
prediction grid `grid : Fin K → ℚ` over `T` rounds. -/
def IsEpsMultiCalibrated {K : ℕ} (C : ι → X → ℚ) (grid : Fin K → ℚ)
    (μ : ℕ → Fin K → ℚ) (x : ℕ → X) (y : ℕ → ℚ) (T : ℕ) (ε : ℚ) : Prop :=
  ∀ c : ι,
    ∑ j : Fin K, |∑ t ∈ Finset.range T, C c (x t) * μ t j * (y t - grid j)| ≤ ε * (T : ℚ)

/-- Indicator group `1[h x = a]` encoding action `a` of hypothesis `h : X → A`. -/
def hypIndicator [DecidableEq A] (h : X → A) (a : A) (x : X) : ℚ :=
  if h x = a then 1 else 0

theorem hypIndicator_bounds [DecidableEq A] (h : X → A) (a : A) (x : X) :
    0 ≤ hypIndicator h a x ∧ hypIndicator h a x ≤ 1 := by
  unfold hypIndicator
  split_ifs <;> norm_num

/-- **FLAGSHIP OMNIPREDICTION THEOREM (`multicalibration_implies_omniprediction_rat`)**:
If a forecaster `(grid, μ)` is `ε`-multicalibrated with respect to a context class `C` that
includes the indicator groups `1[h x = a]` (`a : A`) of a hypothesis `h : X → A`, then for
**EVERY** `[0, L]`-bounded loss function `ℓ : A → Bool → ℚ` (`0 ≤ ℓ a b ≤ L`) and **EVERY**
Bayes-optimal post-processing rule `br : ℚ → A`, the cumulative expected loss of playing
`br (grid j)` beats `h` up to `2 * L * |A| * ε * T` — simultaneously for ALL `ℓ` without the
forecaster ever observing `ℓ`! -/
theorem multicalibration_implies_omniprediction_rat
    [Fintype A] [DecidableEq A] {K : ℕ}
    (C : ι → X → ℚ) (grid : Fin K → ℚ)
    (μ : ℕ → Fin K → ℚ) (hμ0 : ∀ t j, 0 ≤ μ t j) (hμ1 : ∀ t, ∑ j : Fin K, μ t j = 1)
    (x : ℕ → X) (y : ℕ → ℚ) (T : ℕ) {ε : ℚ}
    (hmc : IsEpsMultiCalibrated C grid μ x y T ε)
    (h : X → A) (idx : A → ι) (hidx : ∀ a x', C (idx a) x' = hypIndicator h a x')
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ j : Fin K, IsBayesAct ℓ (grid j) (br (grid j))) :
    (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
      (∑ t ∈ Finset.range T, affLoss ℓ (h (x t)) (y t)) ≤
      2 * L * (Fintype.card A : ℚ) * ε * (T : ℚ) := by
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ L := fun a => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a true).1, (hL a true).2, (hL a false).1, (hL a false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  -- Rewrite hypothesis loss using `∑ j, μ t j = 1`
  have hhyp :
      ∑ t ∈ Finset.range T, affLoss ℓ (h (x t)) (y t) =
      ∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (y t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, hμ1 t, one_mul]
  rw [hhyp, ← Finset.sum_sub_distrib]
  -- Pointwise Bayes-optimality step at each `(t, j)`
  have hpointwise :
      ∑ t ∈ Finset.range T,
        ((∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
         (∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (y t))) ≤
      ∑ t ∈ Finset.range T, ∑ j : Fin K,
        μ t j * (y t - grid j) * (Δ (br (grid j)) - Δ (h (x t))) := by
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hopt : affLoss ℓ (br (grid j)) (grid j) ≤ affLoss ℓ (h (x t)) (grid j) :=
      hbr j (h (x t))
    have hdiff :
        affLoss ℓ (br (grid j)) (y t) - affLoss ℓ (h (x t)) (y t) =
          (affLoss ℓ (br (grid j)) (grid j) - affLoss ℓ (h (x t)) (grid j)) +
          (y t - grid j) * (Δ (br (grid j)) - Δ (h (x t))) := by
      have h1 := affLoss_sub ℓ (br (grid j)) (y t) (grid j)
      have h2 := affLoss_sub ℓ (h (x t)) (y t) (grid j)
      dsimp only [Δ]
      linarith
    have hle : affLoss ℓ (br (grid j)) (y t) - affLoss ℓ (h (x t)) (y t) ≤
        (y t - grid j) * (Δ (br (grid j)) - Δ (h (x t))) := by linarith
    have := mul_le_mul_of_nonneg_left hle (hμ0 t j)
    linarith
  -- Partition each round `t` by the unique action `a = h (x t)`
  have hpart :
      ∑ t ∈ Finset.range T, ∑ j : Fin K,
        μ t j * (y t - grid j) * (Δ (br (grid j)) - Δ (h (x t))) =
      ∑ a : A, ∑ j : Fin K,
        (Δ (br (grid j)) - Δ a) *
          (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)) := by
    have hstep1 :
        ∑ t ∈ Finset.range T, ∑ j : Fin K,
          μ t j * (y t - grid j) * (Δ (br (grid j)) - Δ (h (x t))) =
        ∑ t ∈ Finset.range T, ∑ j : Fin K, ∑ a : A,
          (Δ (br (grid j)) - Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
      have hite :
          ∑ a : A, (Δ (br (grid j)) - Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) =
          ∑ a : A, if a = h (x t) then
            (Δ (br (grid j)) - Δ a) * (μ t j * (y t - grid j)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hidx a (x t)]
        unfold hypIndicator
        by_cases ha : a = h (x t)
        · subst ha; simp
        · have ha' : h (x t) ≠ a := Ne.symm ha
          simp [ha, ha']
      rw [hite, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [hstep1]
    calc ∑ t ∈ Finset.range T, ∑ j : Fin K, ∑ a : A,
            (Δ (br (grid j)) - Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j))
        = ∑ t ∈ Finset.range T, ∑ a : A, ∑ j : Fin K,
            (Δ (br (grid j)) - Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) :=
          Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ a : A, ∑ t ∈ Finset.range T, ∑ j : Fin K,
            (Δ (br (grid j)) - Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) :=
          Finset.sum_comm
      _ = ∑ a : A, ∑ j : Fin K, ∑ t ∈ Finset.range T,
            (Δ (br (grid j)) - Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : A, ∑ j : Fin K,
            (Δ (br (grid j)) - Δ a) *
              (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
            (Finset.mul_sum _ _ _).symm
  -- Apply `|Δ(br p_j) - Δ(a)| ≤ 2 * L` and `ε`-multicalibration on each `idx a`
  refine le_trans hpointwise ?_
  rw [hpart]
  calc ∑ a : A, ∑ j : Fin K,
            (Δ (br (grid j)) - Δ a) *
              (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j))
      ≤ ∑ a : A, ∑ j : Fin K,
            (2 * L) * |∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)| := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
          calc (Δ (br (grid j)) - Δ a) *
                  (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j))
              ≤ |(Δ (br (grid j)) - Δ a) *
                  (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j))| :=
                le_abs_self _
            _ = |Δ (br (grid j)) - Δ a| *
                  |∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)| :=
                abs_mul _ _
            _ ≤ (2 * L) *
                  |∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)| :=
                mul_le_mul_of_nonneg_right (hΔ_diff (br (grid j)) a) (abs_nonneg _)
    _ = ∑ a : A, (2 * L) *
            (∑ j : Fin K, |∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)|) := by
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _a : A, (2 * L) * (ε * (T : ℚ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hLa : 0 ≤ 2 * L := by linarith [(hL a true).1, (hL a true).2]
          exact mul_le_mul_of_nonneg_left (hmc (idx a)) hLa
    _ = 2 * L * (Fintype.card A : ℚ) * ε * (T : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- **Signed-Loss Omniprediction Variant (`multicalibration_implies_omniprediction_signed_rat`)**:
For arbitrary signed bounded losses `|ℓ a b| ≤ L`, if `C` includes the constant context `1` plus
the indicator groups `1[h x = a]`, then the omnipredictor beats `h` up to
`2 * L * (|A| + 1) * ε * T` simultaneously for ALL `ℓ`! -/
theorem multicalibration_implies_omniprediction_signed_rat
    [Fintype A] [DecidableEq A] {K : ℕ}
    (C : ι → X → ℚ) (grid : Fin K → ℚ)
    (μ : ℕ → Fin K → ℚ) (hμ0 : ∀ t j, 0 ≤ μ t j) (hμ1 : ∀ t, ∑ j : Fin K, μ t j = 1)
    (x : ℕ → X) (y : ℕ → ℚ) (T : ℕ) {ε : ℚ}
    (hmc : IsEpsMultiCalibrated C grid μ x y T ε)
    (cConst : ι) (hcConst : ∀ x', C cConst x' = 1)
    (h : X → A) (idx : A → ι) (hidx : ∀ a x', C (idx a) x' = hypIndicator h a x')
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL0 : 0 ≤ L) (hL : ∀ a b, |ℓ a b| ≤ L)
    (br : ℚ → A) (hbr : ∀ j : Fin K, IsBayesAct ℓ (grid j) (br (grid j))) :
    (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
      (∑ t ∈ Finset.range T, affLoss ℓ (h (x t)) (y t)) ≤
      2 * L * ((Fintype.card A : ℚ) + 1) * ε * (T : ℚ) := by
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ 2 * L := fun a => by
    calc |ℓ a true - ℓ a false| ≤ |ℓ a true| + |ℓ a false| := abs_sub _ _
      _ ≤ L + L := add_le_add (hL a true) (hL a false)
      _ = 2 * L := by ring
  -- Term 1: Omnipredictor calibration error using `cConst`
  have hterm1 :
      (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
        (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (grid j)) ≤
      2 * L * ε * (T : ℚ) := by
    have heq :
        (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
          (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (grid j)) =
        ∑ j : Fin K,
          Δ (br (grid j)) * (∑ t ∈ Finset.range T, C cConst (x t) * μ t j * (y t - grid j)) := by
      rw [← Finset.sum_sub_distrib]
      have hswap :
          ∑ j : Fin K, ∑ t ∈ Finset.range T,
            (μ t j * affLoss ℓ (br (grid j)) (y t) -
             μ t j * affLoss ℓ (br (grid j)) (grid j)) =
          ∑ t ∈ Finset.range T,
            ((∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
             (∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (grid j))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_sub_distrib _ _
      rw [← hswap]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hcConst (x t), one_mul]
      have hs := affLoss_sub ℓ (br (grid j)) (y t) (grid j)
      dsimp only [Δ]
      calc μ t j * affLoss ℓ (br (grid j)) (y t) - μ t j * affLoss ℓ (br (grid j)) (grid j)
          = μ t j * (affLoss ℓ (br (grid j)) (y t) - affLoss ℓ (br (grid j)) (grid j)) := by ring
        _ = μ t j * ((y t - grid j) * (ℓ (br (grid j)) true - ℓ (br (grid j)) false)) := by
            rw [hs]
        _ = (ℓ (br (grid j)) true - ℓ (br (grid j)) false) * (μ t j * (y t - grid j)) := by ring
    rw [heq]
    calc ∑ j : Fin K,
            Δ (br (grid j)) * (∑ t ∈ Finset.range T, C cConst (x t) * μ t j * (y t - grid j))
        ≤ ∑ j : Fin K,
            (2 * L) * |∑ t ∈ Finset.range T, C cConst (x t) * μ t j * (y t - grid j)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc Δ (br (grid j)) * _ ≤ |Δ (br (grid j)) * _| := le_abs_self _
            _ = |Δ (br (grid j))| * |_| := abs_mul _ _
            _ ≤ (2 * L) * |_| := mul_le_mul_of_nonneg_right (hΔ_abs _) (abs_nonneg _)
      _ = (2 * L) *
            ∑ j : Fin K, |∑ t ∈ Finset.range T, C cConst (x t) * μ t j * (y t - grid j)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * L) * (ε * (T : ℚ)) := mul_le_mul_of_nonneg_left (hmc cConst) (by linarith)
      _ = 2 * L * ε * (T : ℚ) := by ring
  -- Term 2: Bayes-optimality step
  have hterm2 :
      ∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (grid j) ≤
      ∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (grid j) :=
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hbr j (h (x t))) (hμ0 t j)
  -- Term 3: Hypothesis multicalibration error using `idx a`
  have hterm3 :
      (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (grid j)) -
        (∑ t ∈ Finset.range T, affLoss ℓ (h (x t)) (y t)) ≤
      2 * L * (Fintype.card A : ℚ) * ε * (T : ℚ) := by
    have hhyp :
        ∑ t ∈ Finset.range T, affLoss ℓ (h (x t)) (y t) =
        ∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (y t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, hμ1 t, one_mul]
    rw [hhyp, ← Finset.sum_sub_distrib]
    have hpart :
        ∑ t ∈ Finset.range T,
          ((∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (grid j)) -
           (∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (y t))) =
        ∑ a : A, ∑ j : Fin K,
          (-Δ a) * (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)) := by
      have h1 :
          ∑ t ∈ Finset.range T,
            ((∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (grid j)) -
             (∑ j : Fin K, μ t j * affLoss ℓ (h (x t)) (y t))) =
          ∑ t ∈ Finset.range T, ∑ j : Fin K, ∑ a : A,
            (-Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hite :
            ∑ a : A, (-Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) =
            ∑ a : A, if a = h (x t) then
              (-Δ a) * (μ t j * (y t - grid j)) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hidx a (x t)]
          unfold hypIndicator
          by_cases ha : a = h (x t)
          · subst ha; simp
          · have ha' : h (x t) ≠ a := Ne.symm ha
            simp [ha, ha']
        rw [hite, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hs := affLoss_sub ℓ (h (x t)) (y t) (grid j)
        dsimp only [Δ]
        calc μ t j * affLoss ℓ (h (x t)) (grid j) - μ t j * affLoss ℓ (h (x t)) (y t)
            = -(μ t j * (affLoss ℓ (h (x t)) (y t) - affLoss ℓ (h (x t)) (grid j))) := by ring
          _ = -(μ t j * ((y t - grid j) * (ℓ (h (x t)) true - ℓ (h (x t)) false))) := by rw [hs]
          _ = -(ℓ (h (x t)) true - ℓ (h (x t)) false) * (μ t j * (y t - grid j)) := by ring
      rw [h1]
      calc ∑ t ∈ Finset.range T, ∑ j : Fin K, ∑ a : A,
              (-Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j))
          = ∑ t ∈ Finset.range T, ∑ a : A, ∑ j : Fin K,
              (-Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) :=
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = ∑ a : A, ∑ t ∈ Finset.range T, ∑ j : Fin K,
              (-Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) :=
            Finset.sum_comm
        _ = ∑ a : A, ∑ j : Fin K, ∑ t ∈ Finset.range T,
              (-Δ a) * (C (idx a) (x t) * μ t j * (y t - grid j)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : A, ∑ j : Fin K,
              (-Δ a) * (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
              (Finset.mul_sum _ _ _).symm
    rw [hpart]
    calc ∑ a : A, ∑ j : Fin K,
            (-Δ a) * (∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j))
        ≤ ∑ a : A, ∑ j : Fin K,
            (2 * L) * |∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)| := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
          calc (-Δ a) * _ ≤ |(-Δ a) * _| := le_abs_self _
            _ = |(-Δ a)| * |_| := abs_mul _ _
            _ = |Δ a| * |_| := by rw [abs_neg]
            _ ≤ (2 * L) * |_| := mul_le_mul_of_nonneg_right (hΔ_abs a) (abs_nonneg _)
      _ = ∑ a : A, (2 * L) *
            ∑ j : Fin K, |∑ t ∈ Finset.range T, C (idx a) (x t) * μ t j * (y t - grid j)| := by
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _a : A, (2 * L) * (ε * (T : ℚ)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmc (idx a)) (by linarith)
      _ = 2 * L * (Fintype.card A : ℚ) * ε * (T : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

/-- **END-TO-END COMPUTABLE ONLINE OMNIPREDICTION (`multiCal_is_online_omnipredictor_rat`)**:
Given ANY finite hypothesis class `ℋ : H → X → A` (`[Fintype H]`, `[Fintype A]`, `[DecidableEq A]`)
and ANY `ε > 0`, the computable Blackwell multicalibrated forecaster `multiCalDist` over the
`(H × A)` indicator class guarantees that for all `T ≥ T₀`, against ANY adaptive adversary,
EVERY downstream decision-maker with ANY `[0, L]`-bounded loss `ℓ` who plays `br_ℓ(p_t)` achieves
average loss within `2 * L * |A| * ε` of EVERY hypothesis `ℋ h` simultaneously! -/
theorem multiCal_is_online_omnipredictor_rat
    {H : Type*} [Fintype H] [Fintype A] [DecidableEq A]
    (ℋ : H → X → A) {ε : ℚ} (hε : 0 < ε) :
    let C : H × A → X → ℚ := fun ha x => hypIndicator (ℋ ha.1) ha.2 x
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (ctx : ℕ → ((H × A) × Fin (m + 2) × Bool → ℚ) → X)
        (adv : ℕ → X → (Fin (m + 2) → ℚ) → ℚ),
        (∀ t x μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t x μ ∧ adv t x μ ≤ 1) →
        ∀ T ≥ T₀, ∀ (h : H) (ℓ : A → Bool → ℚ) (L : ℚ),
          (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
          ∀ (br : ℚ → A), (∀ j : Fin (m + 2), IsBayesAct ℓ (fvGrid m j) (br (fvGrid m j))) →
            ((∑ t ∈ Finset.range T, ∑ j : Fin (m + 2),
                multiCalForecast C m ctx adv t j *
                  affLoss ℓ (br (fvGrid m j)) (multiCalOutcome C m ctx adv t)) -
              (∑ t ∈ Finset.range T,
                affLoss ℓ (ℋ h (multiCalCtx C m ctx adv t)) (multiCalOutcome C m ctx adv t))) /
              (T : ℚ) ≤ 2 * L * (Fintype.card A : ℚ) * ε := by
  intro C
  have hC : ∀ ha x, 0 ≤ C ha x ∧ C ha x ≤ 1 := fun ha x => hypIndicator_bounds (ℋ ha.1) ha.2 x
  obtain ⟨m, T₀, hT₀_pos, hmc_all⟩ := multiCal_eps_guaranteed_rat C hC hε
  refine ⟨m, T₀, hT₀_pos, fun ctx adv hadv T hT h ℓ L hL br hbr => ?_⟩
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr (by omega)
  have hmc : IsEpsMultiCalibrated C (fvGrid m)
      (multiCalForecast C m ctx adv) (multiCalCtx C m ctx adv)
      (multiCalOutcome C m ctx adv) T ε := by
    intro ha
    have h1 := hmc_all ctx adv hadv T hT ha
    exact (div_le_iff₀ hTpos).mp h1
  have homni := multicalibration_implies_omniprediction_rat C (fvGrid m)
    (multiCalForecast C m ctx adv)
    (fun t j => multiCalDist_nonneg C m _ _ j)
    (fun t => multiCalDist_sum_one C m _ _)
    (multiCalCtx C m ctx adv) (multiCalOutcome C m ctx adv) T
    hmc (ℋ h) (fun a => (h, a)) (fun _ _ => rfl) ℓ hL br hbr
  rw [div_le_iff₀ hTpos]
  exact homni

/-- **Calibration Implies No Action Swap Regret (`calibrated_implies_no_action_swap_regret`)**:
If a forecaster `(grid, μ)` is `ε`-calibrated (just a single global calibration condition, with no
contexts needed!), then for EVERY `[0, L]`-bounded loss `ℓ`, EVERY Bayes best-response `br`, and
EVERY action swap rule `φ : A → A`, cumulative action swap regret is at most `2 * L * ε * T`
(completely independent of `|A|`!)! -/
theorem calibrated_implies_no_action_swap_regret {K : ℕ}
    (grid : Fin K → ℚ) (μ : ℕ → Fin K → ℚ) (hμ0 : ∀ t j, 0 ≤ μ t j)
    (y : ℕ → ℚ) (T : ℕ) {ε : ℚ}
    (hcal : ∑ j : Fin K, |∑ t ∈ Finset.range T, μ t j * (y t - grid j)| ≤ ε * (T : ℚ))
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL0 : 0 ≤ L) (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ j : Fin K, IsBayesAct ℓ (grid j) (br (grid j)))
    (φ : A → A) :
    (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
      (∑ t ∈ Finset.range T, ∑ j : Fin K, μ t j * affLoss ℓ (φ (br (grid j))) (y t)) ≤
      2 * L * ε * (T : ℚ) := by
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ L := fun a => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a true).1, (hL a true).2, (hL a false).1, (hL a false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  rw [← Finset.sum_sub_distrib]
  have hstep :
      ∑ t ∈ Finset.range T,
        ((∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
         (∑ j : Fin K, μ t j * affLoss ℓ (φ (br (grid j))) (y t))) ≤
      ∑ j : Fin K,
        (Δ (br (grid j)) - Δ (φ (br (grid j)))) *
          (∑ t ∈ Finset.range T, μ t j * (y t - grid j)) := by
    have hpt :
        ∑ t ∈ Finset.range T,
          ((∑ j : Fin K, μ t j * affLoss ℓ (br (grid j)) (y t)) -
           (∑ j : Fin K, μ t j * affLoss ℓ (φ (br (grid j))) (y t))) ≤
        ∑ t ∈ Finset.range T, ∑ j : Fin K,
          (Δ (br (grid j)) - Δ (φ (br (grid j)))) * (μ t j * (y t - grid j)) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hopt : affLoss ℓ (br (grid j)) (grid j) ≤ affLoss ℓ (φ (br (grid j))) (grid j) :=
        hbr j (φ (br (grid j)))
      have h1 := affLoss_sub ℓ (br (grid j)) (y t) (grid j)
      have h2 := affLoss_sub ℓ (φ (br (grid j))) (y t) (grid j)
      have hle : affLoss ℓ (br (grid j)) (y t) - affLoss ℓ (φ (br (grid j))) (y t) ≤
          (Δ (br (grid j)) - Δ (φ (br (grid j)))) * (y t - grid j) := by
        dsimp only [Δ]; linarith
      have := mul_le_mul_of_nonneg_left hle (hμ0 t j)
      linarith
    refine le_trans hpt (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  calc _ ≤ ∑ j : Fin K,
            (Δ (br (grid j)) - Δ (φ (br (grid j)))) *
              (∑ t ∈ Finset.range T, μ t j * (y t - grid j)) := hstep
    _ ≤ ∑ j : Fin K, (2 * L) * |∑ t ∈ Finset.range T, μ t j * (y t - grid j)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc (Δ (br (grid j)) - Δ (φ (br (grid j)))) * _
              ≤ |(Δ (br (grid j)) - Δ (φ (br (grid j)))) * _| := le_abs_self _
            _ = |Δ (br (grid j)) - Δ (φ (br (grid j)))| * |_| := abs_mul _ _
            _ ≤ (2 * L) * |_| := mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
    _ = (2 * L) * ∑ j : Fin K, |∑ t ∈ Finset.range T, μ t j * (y t - grid j)| :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * L) * (ε * (T : ℚ)) := mul_le_mul_of_nonneg_left hcal (by linarith)
    _ = 2 * L * ε * (T : ℚ) := by ring

/-- **Foster–Vohra Zero Action Swap Regret Corollary (`fosterVohra_no_swap_regret_rat`)**:
The computable Foster–Vohra forecaster from `OnlineCalibration.lean` automatically guarantees
`≤ 2 * L * ε` average action swap regret for EVERY `[0, L]`-bounded loss `ℓ` and EVERY swap rule
`φ : A → A` against ANY adaptive `[0, 1]` adversary! -/
theorem fosterVohra_no_swap_regret_rat {ε : ℚ} (hε : 0 < ε) :
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ),
        (∀ t μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t μ ∧ adv t μ ≤ 1) →
        ∀ T ≥ T₀, ∀ (ℓ : A → Bool → ℚ) (L : ℚ),
          0 ≤ L → (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
          ∀ (br : ℚ → A), (∀ j : Fin (m + 2), IsBayesAct ℓ (fvGrid m j) (br (fvGrid m j))) →
          ∀ (φ : A → A),
            ((∑ t ∈ Finset.range T, ∑ j : Fin (m + 2),
                fosterVohraForecast m adv t j *
                  affLoss ℓ (br (fvGrid m j)) (fosterVohraOutcome m adv t)) -
              (∑ t ∈ Finset.range T, ∑ j : Fin (m + 2),
                fosterVohraForecast m adv t j *
                  affLoss ℓ (φ (br (fvGrid m j))) (fosterVohraOutcome m adv t))) /
              (T : ℚ) ≤ 2 * L * ε := by
  obtain ⟨m, T₀, hT₀_pos, hfv⟩ := fosterVohra_eps_calibrated_rat hε
  refine ⟨m, T₀, hT₀_pos, fun adv hadv T hT ℓ L hL0 hL br hbr φ => ?_⟩
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr (by omega)
  have hcal : ∑ j : Fin (m + 2),
      |∑ t ∈ Finset.range T,
        fosterVohraForecast m adv t j * (fosterVohraOutcome m adv t - fvGrid m j)| ≤
      ε * (T : ℚ) :=
    (div_le_iff₀ hTpos).mp (hfv adv hadv T hT)
  have hswap := calibrated_implies_no_action_swap_regret (fvGrid m)
    (fosterVohraForecast m adv) (fun t j => fosterVohraDist_nonneg m _ j)
    (fosterVohraOutcome m adv) T hcal ℓ hL0 hL br hbr φ
  rw [div_le_iff₀ hTpos]
  exact hswap

end Omniprediction

/-! ## §4 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- Concrete 2-group (`Bool`) context family on `X = Bool`: group `c` activates iff `x = c`. -/
def benchGroup (c x : Bool) : ℚ :=
  if c = x then 1 else 0

/-- Alternating context sequence `false, true, false, ...`. -/
def benchCtx (t : ℕ) (_ : Bool × Fin 3 × Bool → ℚ) : Bool :=
  t % 2 = 1

/-- Adaptive outcome adversary: outputs `1` if forecast mass at `0` exceeds `1/2`, else `0`. -/
def benchAdv (_ : ℕ) (_ : Bool) (μ : Fin 3 → ℚ) : ℚ :=
  if 1 / 2 < μ ⟨0, by omega⟩ then 1 else 0

/-- Kernel-verified Brier strict-propriety identity at `p = 3/4, q = 1/4`. -/
theorem bench_brier_exact :
    expBrierScore (3 / 4) (1 / 4) - expBrierScore (1 / 4) (1 / 4) = 1 / 4 := by
  rw [brierScore_expected_decomposition]
  norm_num

/-- Kernel-verified concrete 3-round `multiCalDist` trajectory on `Bool × Fin 3 × Bool`:
verifies exact rational forecasts and that the Blackwell potential stays bounded by
`(5 / 2) * |Bool| * 3 = 15`! -/
theorem bench_multiCal_trajectory :
    multiCalForecast benchGroup 1 benchCtx benchAdv 0 ⟨0, by omega⟩ = 1 ∧
    multiCalOutcome benchGroup 1 benchCtx benchAdv 0 = 1 ∧
    multiCalState benchGroup 1 benchCtx benchAdv 1 (false, ⟨0, by omega⟩, true) = 3 / 4 ∧
    blackwellPot (multiCalState benchGroup 1 benchCtx benchAdv 3) ≤ 15 := by
  have hf0 : multiCalForecast benchGroup 1 benchCtx benchAdv 0 ⟨0, by omega⟩ = 1 := by
    simp [multiCalForecast, multiCalDist, multiCalState, multiCalCtx, mcSigned, benchGroup,
      benchCtx]
  have ho0 : multiCalOutcome benchGroup 1 benchCtx benchAdv 0 = 1 := by
    change (if 1 / 2 < multiCalForecast benchGroup 1 benchCtx benchAdv 0 ⟨0, by omega⟩
      then (1 : ℚ) else 0) = 1
    rw [hf0]
    norm_num
  refine ⟨hf0, ho0, ?_, ?_⟩
  · unfold multiCalState mcStepVec fvStepVec fvGrid fvSlack
    change (0 : ℚ) + benchGroup false (multiCalCtx benchGroup 1 benchCtx benchAdv 0) *
        (multiCalForecast benchGroup 1 benchCtx benchAdv 0 ⟨0, by omega⟩ *
          (multiCalOutcome benchGroup 1 benchCtx benchAdv 0 - 0 / (1 + 1) - 1 / (2 * (1 + 1)))) =
      3 / 4
    rw [hf0, ho0]
    simp only [multiCalCtx, benchCtx, benchGroup]
    norm_num
  · have hC : ∀ c x, 0 ≤ benchGroup c x ∧ benchGroup c x ≤ 1 := fun c x => by
      unfold benchGroup; split_ifs <;> norm_num
    have hadv : ∀ t x μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) →
        0 ≤ benchAdv t x μ ∧ benchAdv t x μ ≤ 1 := fun t x μ _ _ => by
      unfold benchAdv; split_ifs <;> norm_num
    have hpot := multiCal_potential_bound benchGroup hC 1 benchCtx benchAdv hadv 3
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hpot
    linarith

end Benchmarks

end Rati.LogicalInduction.Omniprediction
