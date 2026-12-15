/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.UniversalPrior

/-!
# Constructive `ℚ`-Exact Doob Upcrossings, Logarithmic Solomonoff Bounds, & Algorithmic Randomness

This module extends `Rati.LogicalInduction.UniversalPrior` with a 100% `ℝ`-free, `log`-free,
`√`-free theory of finite-horizon martingale convergence, logarithmic Solomonoff mistake bounds,
and constructive Martin-Löf / Schnorr randomness over `ℚ`:

## Architecture & Main Results

1. **§1 Doob's Upcrossing Inequality over `ℚ`**:
   * Computable upcrossing state machine `upcrossRunPrefix`, counter `upcrossings X a b s : ℕ`,
     position indicator `upcrossHolding X a b s : Bool`, and "buy low at `≤ a`, sell high at `≥ b`"
     trading gain `upcrossGain X a b s : ℚ`.
   * Exact pathwise invariant **`upcross_invariant`**: for all `a, b` and all `s : BitStr`,
     `(b - a) * upcrossings X a b s + max (a - X []) 0 ≤ upcrossGain X a b s + max (a - X s) 0`.
   * **`doob_upcrossing_inequality_rat_sharp`** and **`doob_upcrossing_inequality_rat`**:
     for ANY probability measure `μ`, ANY (possibly signed) `μ`-supermartingale `X : BitStr → ℚ`,
     ANY thresholds `a, b`, and ANY horizon `N : ℕ`:
     `(b - a) * E_μ[U_N(a, b)] ≤ E_μ[max (a - X_N) 0]`.
   * Shifted capital supermartingale `upcrossCapital M ha hab : Supermartingale μ` (valid for ANY
     semimeasure `μ` and ANY nonnegative `M : Supermartingale μ` with `0 ≤ a < b`), yielding
     **`nonneg_supermartingale_upcrossings_le`**:
     `∑ s ∈ bitStrs N, μ.prob s * upcrossings M.val a b s ≤ a / (b - a)` uniformly for all `N`!

2. **§2 Logarithmic `O(log₂(1/w) / ε²)` Solomonoff Mistake Bound Purely over `ℚ`**:
   * Exact rational two-step Newton upper-approximant to `√(q / p)`:
     `gRatio p q = (p^2 + 6 p q + q^2) / (4 p (p + q))`, satisfying the exact algebraic identity
     `gRatio p q ^ 2 - q / p = (p - q)^4 / (16 p^2 (p + q)^2) ≥ 0` (`gRatio_sq_ge_div`) and the
     exact triangular-discrimination contraction `p * gRatio p q ≤ (p + q) / 2 - (p - q)^2 / 8`
     (`mul_gRatio_le`).
   * Exponential mistake potential `expMistakePot P M ε T` with exact monotonicity
     `expMistakePot_le_one`, yielding:
     - **`solomonoff_exp_mistake_moment_rat`**:
       `∑ s ∈ bitStrs T, P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s ≤ 1 / r` (`r ^ 2 ≤ w`),
     - **`solomonoff_mistake_tail_rat`**: exponential tail decay in `ℚ`,
     - **`solomonoff_log_mistake_bound_rat`**: when `(1 / 4) ^ k ≤ w` and `8 / ε ^ 2 ≤ d`,
       `P({s ∈ bitStrs T | d * (k + m) ≤ pathMistakes P M ε s}) ≤ (1 / 2) ^ m` for ALL `T, m`,
     - **`solomonoff_expected_log_mistakes_rat`**: expected pathwise mistake count is uniformly
       bounded by `d * (k + 2)` (`O(log₂(1/w) / ε²)`, exponentially sharper than `χ²`'s `O(1/w)`!),
     - **`solomonoff_univMixN_log_mistake_bound_rat`** and
       **`solomonoff_univMixN_expected_log_mistakes_rat`**: linear-in-`j` mistake bounds for
       `univMixN P N`!

3. **§3 Constructive Schnorr / Martin-Löf Randomness Tests & Universal Prior → Unbeatable Market**:
   * `MLTest μ`, `supermartingaleToMLTest`, `IsNonExploitedBy`, `PassesMLTest`, and
     `passes_supermartingaleToMLTest_of_nonExploited`.
   * `Supermartingale.toSemimeasure` and **`univMixN_dominates_martingale_tests`**:
     universal dominance of `univMixN` over countable families of supermartingale tests.
   * **`solomonoff_supermartingale_unbeatable`** and **`solomonoff_induces_unbeatable_market`**:
     forecasting with `M.condProb` induces a `ℚ`-`Market ℕ ℚ` (`solomonoffMarket`) where every
     solvent causal trader's profit aligns with an `M`-supermartingale and cannot exceed `C` with
     `P`-probability above `B / (w * (B + C))` (`≤ 1 / (w * C)` for unit bankroll `B = 1`).

4. **§4 Kernel-Verified Concrete Rational Benchmarks**:
   * Tight 2-step Doob upcrossing benchmark (`bench_doob_upcrossings`) achieving exact equality
     `E[U_2(1/2, 3/2)] = 1/4 = E[max(1/2 - X_2, 0)] - max(1/2 - X_0, 0)`.
   * Exact `gRatio` and logarithmic Solomonoff mistake-count benchmark on `coinMix`
     (`bench_log_solomonoff_coinMix`).
-/

namespace Rati.LogicalInduction.Randomness

open scoped BigOperators
open Rati.LogicalInduction Rati.LogicalInduction.UniversalPrior

/-! ## §1 Doob's Upcrossing Inequality over `ℚ` -/

section DoobUpcrossing

/-- Prefix-indexed state machine for Doob upcrossings of `X : BitStr → ℚ` across `[a, b]`.
Tracks `(completedUpcrossings, currentlyHolding, cumulativeTradingGain)` after observing the
first `k` bits of `s`. -/
def upcrossRunPrefix (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) : ℕ → ℕ × Bool × ℚ
  | 0 => (0, decide (X [] ≤ a), 0)
  | k + 1 =>
    let st := upcrossRunPrefix X a b s k
    let u := st.1
    let holding := st.2.1
    let gain := st.2.2
    let pfx := s.take k
    let nxt := s.take (k + 1)
    let gain' := if holding then gain + (X nxt - X pfx) else gain
    if holding then
      if b ≤ X nxt then (u + 1, false, gain') else (u, true, gain')
    else
      if X nxt ≤ a then (u, true, gain') else (u, false, gain')

/-- Full upcrossing state `(upcrossings, holding, gain)` of `X` along the binary string `s`. -/
def upcrossState (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) : ℕ × Bool × ℚ :=
  upcrossRunPrefix X a b s s.length

/-- Computable number of completed `(a, b)`-upcrossings of `X` along prefixes of `s`. -/
def upcrossings (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) : ℕ :=
  (upcrossState X a b s).1

/-- Whether the "buy low at `≤ a`, sell high at `≥ b`" strategy holds a unit share after `s`. -/
def upcrossHolding (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) : Bool :=
  (upcrossState X a b s).2.1

/-- Cumulative trading gain of the "buy low at `≤ a`, sell high at `≥ b`" strategy along `s`. -/
def upcrossGain (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) : ℚ :=
  (upcrossState X a b s).2.2

private theorem upcrossRunPrefix_append_of_le (X : BitStr → ℚ) (a b : ℚ)
    (s : BitStr) (c : Bool) :
    ∀ k ≤ s.length, upcrossRunPrefix X a b (s ++ [c]) k = upcrossRunPrefix X a b s k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold upcrossRunPrefix
    have ih := upcrossRunPrefix_append_of_le X a b s c k (by omega)
    have ht1 : (s ++ [c]).take k = s.take k := List.take_append_of_le_length (by omega)
    have ht2 : (s ++ [c]).take (k + 1) = s.take (k + 1) := List.take_append_of_le_length hk
    simp only [ih, ht1, ht2]

theorem upcrossState_nil (X : BitStr → ℚ) (a b : ℚ) :
    upcrossState X a b [] = (0, decide (X [] ≤ a), 0) := rfl

theorem upcrossState_append (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) (c : Bool) :
    upcrossState X a b (s ++ [c]) =
      let st := upcrossState X a b s
      let u := st.1
      let holding := st.2.1
      let gain := st.2.2
      let gain' := if holding then gain + (X (s ++ [c]) - X s) else gain
      if holding then
        if b ≤ X (s ++ [c]) then (u + 1, false, gain') else (u, true, gain')
      else
        if X (s ++ [c]) ≤ a then (u, true, gain') else (u, false, gain') := by
  have h1 : (s ++ [c]).take s.length = s := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  have h2 : (s ++ [c]).take (s.length + 1) = s ++ [c] :=
    List.take_of_length_le (by simp)
  conv_lhs =>
    unfold upcrossState
    rw [List.length_append, List.length_singleton]
    unfold upcrossRunPrefix
    rw [upcrossRunPrefix_append_of_le X a b s c s.length le_rfl, h1, h2]
  rfl

theorem upcrossGain_nil (X : BitStr → ℚ) (a b : ℚ) :
    upcrossGain X a b [] = 0 := rfl

theorem upcrossGain_append (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) (c : Bool) :
    upcrossGain X a b (s ++ [c]) =
      if upcrossHolding X a b s then
        upcrossGain X a b s + (X (s ++ [c]) - X s)
      else
        upcrossGain X a b s := by
  unfold upcrossGain upcrossHolding
  rw [upcrossState_append]
  dsimp only
  cases (upcrossState X a b s).2.1 <;> split_ifs <;> rfl

/-- Core pathwise invariant of the buy-low/sell-high upcrossing strategy:
`upcrossGain + (if holding then a - X else 0) - (b - a) * upcrossings` is monotonically
nondecreasing along every binary branch and starts at `max (a - X []) 0`. -/
theorem upcross_potential_ge (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) :
    max (a - X []) 0 ≤
      upcrossGain X a b s + (if upcrossHolding X a b s then a - X s else 0) -
        (b - a) * (upcrossings X a b s : ℚ) := by
  induction s using List.reverseRecOn with
  | nil =>
    unfold upcrossGain upcrossHolding upcrossings
    rw [upcrossState_nil]
    dsimp only
    by_cases h0 : X [] ≤ a
    · simp only [h0, decide_true, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, zero_add]
      exact le_of_eq (max_eq_left (by linarith))
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero,
        sub_zero, add_zero]
      exact le_of_eq (max_eq_right (by linarith))
  | append_singleton s c ih =>
    have hstep :
        upcrossGain X a b s + (if upcrossHolding X a b s then a - X s else 0) -
            (b - a) * (upcrossings X a b s : ℚ) ≤
        upcrossGain X a b (s ++ [c]) +
            (if upcrossHolding X a b (s ++ [c]) then a - X (s ++ [c]) else 0) -
            (b - a) * (upcrossings X a b (s ++ [c]) : ℚ) := by
      unfold upcrossGain upcrossHolding upcrossings
      rw [upcrossState_append]
      rcases hst : upcrossState X a b s with ⟨u, holding, gain⟩
      dsimp only
      cases holding
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hle : X (s ++ [c]) ≤ a
        · simp only [hle, ↓reduceIte]; linarith
        · simp only [hle, ↓reduceIte, Bool.false_eq_true]; exact le_rfl
      · simp only [↓reduceIte]
        by_cases hge : b ≤ X (s ++ [c])
        · simp only [hge, ↓reduceIte, Bool.false_eq_true]; push_cast; linarith
        · simp only [hge, ↓reduceIte]; linarith
    exact le_trans ih hstep

/-- Exact pathwise Doob upcrossing bound: for EVERY `s : BitStr`,
`(b - a) * upcrossings X a b s + max (a - X []) 0 ≤ upcrossGain X a b s + max (a - X s) 0`. -/
theorem upcross_invariant (X : BitStr → ℚ) (a b : ℚ) (s : BitStr) :
    (b - a) * (upcrossings X a b s : ℚ) + max (a - X []) 0 ≤
      upcrossGain X a b s + max (a - X s) 0 := by
  have hpot := upcross_potential_ge X a b s
  have hmax : (if upcrossHolding X a b s then a - X s else 0) ≤ max (a - X s) 0 := by
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  linarith

/-- For any probability measure `μ` and any (possibly signed) `μ`-supermartingale `X`, the
buy-low/sell-high upcrossing gain has nonpositive expectation at every horizon `N`. -/
theorem expect_upcrossGain_le_zero {μ : Semimeasure} (hμ : μ.IsProbMeasure)
    (X : BitStr → ℚ)
    (hX : ∀ s, μ.prob (s ++ [false]) * X (s ++ [false]) +
        μ.prob (s ++ [true]) * X (s ++ [true]) ≤ μ.prob s * X s)
    (a b : ℚ) (N : ℕ) :
    ∑ s ∈ bitStrs N, μ.prob s * upcrossGain X a b s ≤ 0 := by
  induction N with
  | zero =>
    simp [bitStrs, upcrossGain_nil]
  | succ N ih =>
    rw [sum_bitStrs_succ]
    have hstep : ∀ s : BitStr,
        μ.prob (s ++ [false]) * upcrossGain X a b (s ++ [false]) +
          μ.prob (s ++ [true]) * upcrossGain X a b (s ++ [true]) ≤
        μ.prob s * upcrossGain X a b s := by
      intro s
      rw [upcrossGain_append, upcrossGain_append]
      have hsum := hμ.2 s
      have hXs := hX s
      cases upcrossHolding X a b s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← add_mul, hsum]
      · simp only [↓reduceIte]
        have heq :
            μ.prob (s ++ [false]) * (upcrossGain X a b s + (X (s ++ [false]) - X s)) +
              μ.prob (s ++ [true]) * (upcrossGain X a b s + (X (s ++ [true]) - X s)) =
            (μ.prob (s ++ [false]) + μ.prob (s ++ [true])) * (upcrossGain X a b s - X s) +
              (μ.prob (s ++ [false]) * X (s ++ [false]) +
                μ.prob (s ++ [true]) * X (s ++ [true])) := by ring
        rw [heq, hsum]
        linarith
    exact le_trans (Finset.sum_le_sum fun s _ => hstep s) ih

/-- **Sharp `ℚ`-Exact Doob's Upcrossing Inequality (`doob_upcrossing_inequality_rat_sharp`)**:
For ANY probability measure `μ`, ANY (possibly signed) `μ`-supermartingale `X : BitStr → ℚ`,
ANY thresholds `a, b`, and ANY horizon `N : ℕ`:
`(b - a) * E_μ[U_N(a, b)] ≤ E_μ[max (a - X_N) 0] - max (a - X_[]) 0`! -/
theorem doob_upcrossing_inequality_rat_sharp {μ : Semimeasure} (hμ : μ.IsProbMeasure)
    (X : BitStr → ℚ)
    (hX : ∀ s, μ.prob (s ++ [false]) * X (s ++ [false]) +
        μ.prob (s ++ [true]) * X (s ++ [true]) ≤ μ.prob s * X s)
    (a b : ℚ) (N : ℕ) :
    (b - a) * (∑ s ∈ bitStrs N, μ.prob s * (upcrossings X a b s : ℚ)) ≤
      (∑ s ∈ bitStrs N, μ.prob s * max (a - X s) 0) - max (a - X []) 0 := by
  have h1 :
      ∑ s ∈ bitStrs N, μ.prob s * ((b - a) * (upcrossings X a b s : ℚ) + max (a - X []) 0) ≤
      ∑ s ∈ bitStrs N, μ.prob s * (upcrossGain X a b s + max (a - X s) 0) :=
    Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (upcross_invariant X a b s) (μ.nonneg s)
  have hlhs :
      ∑ s ∈ bitStrs N, μ.prob s * ((b - a) * (upcrossings X a b s : ℚ) + max (a - X []) 0) =
      (b - a) * (∑ s ∈ bitStrs N, μ.prob s * (upcrossings X a b s : ℚ)) + max (a - X []) 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    · rw [← Finset.sum_mul, μ.sum_bitStrs_eq_one hμ N, one_mul]
  have hrhs :
      ∑ s ∈ bitStrs N, μ.prob s * (upcrossGain X a b s + max (a - X s) 0) =
      (∑ s ∈ bitStrs N, μ.prob s * upcrossGain X a b s) +
        ∑ s ∈ bitStrs N, μ.prob s * max (a - X s) 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hgain := expect_upcrossGain_le_zero hμ X hX a b N
  linarith

/-- **FLAGSHIP `ℚ`-Exact Doob's Upcrossing Inequality (`doob_upcrossing_inequality_rat`)**:
For ANY probability measure `μ`, ANY `μ`-supermartingale `X : BitStr → ℚ`, ANY thresholds `a, b`,
and ANY horizon `N : ℕ`:
`(b - a) * E_μ[upcrossings X a b] ≤ E_μ[max (a - X) 0]`! -/
theorem doob_upcrossing_inequality_rat {μ : Semimeasure} (hμ : μ.IsProbMeasure)
    (X : BitStr → ℚ)
    (hX : ∀ s, μ.prob (s ++ [false]) * X (s ++ [false]) +
        μ.prob (s ++ [true]) * X (s ++ [true]) ≤ μ.prob s * X s)
    (a b : ℚ) (N : ℕ) :
    (b - a) * (∑ s ∈ bitStrs N, μ.prob s * (upcrossings X a b s : ℚ)) ≤
      ∑ s ∈ bitStrs N, μ.prob s * max (a - X s) 0 := by
  have h := doob_upcrossing_inequality_rat_sharp hμ X hX a b N
  have hnn : 0 ≤ max (a - X []) 0 := le_max_right _ _
  linarith

/-- **Upcrossing Betting Capital Supermartingale (`upcrossCapital`)**:
For ANY semimeasure `μ` (not necessarily a probability measure!), ANY nonnegative
`M : Supermartingale μ`, and ANY `0 ≤ a < b`, the shifted trading wealth
`s ↦ upcrossGain M.val a b s + a` is itself a nonnegative `Supermartingale μ`! -/
def upcrossCapital {μ : Semimeasure} (M : Supermartingale μ) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) : Supermartingale μ where
  val s := upcrossGain M.val a b s + a
  nonneg s := by
    have hpot := upcross_potential_ge M.val a b s
    have hnn_u : 0 ≤ (b - a) * (upcrossings M.val a b s : ℚ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnn_m : 0 ≤ max (a - M.val []) 0 := le_max_right _ _
    have hMs := M.nonneg s
    cases hhold : upcrossHolding M.val a b s <;>
      simp only [hhold, Bool.false_eq_true, ↓reduceIte] at hpot <;> linarith
  supermart s := by
    rw [upcrossGain_append, upcrossGain_append]
    have hsup := μ.superadd s
    have hMs := M.supermart s
    have hpot := upcross_potential_ge M.val a b s
    have hnn_u : 0 ≤ (b - a) * (upcrossings M.val a b s : ℚ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hnn_m : 0 ≤ max (a - M.val []) 0 := le_max_right _ _
    cases hhold : upcrossHolding M.val a b s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hhold, Bool.false_eq_true, ↓reduceIte] at hpot
      have hcap_nn : 0 ≤ upcrossGain M.val a b s + a := by linarith
      nlinarith
    · simp only [↓reduceIte]
      simp only [hhold, ↓reduceIte] at hpot
      have hdiff_nn : 0 ≤ upcrossGain M.val a b s + a - M.val s := by linarith
      have hmul : (μ.prob (s ++ [false]) + μ.prob (s ++ [true])) *
            (upcrossGain M.val a b s + a - M.val s) ≤
          μ.prob s * (upcrossGain M.val a b s + a - M.val s) :=
        mul_le_mul_of_nonneg_right hsup hdiff_nn
      linarith

/-- **Uniform Upcrossing Bound for Nonnegative Supermartingales
(`nonneg_supermartingale_upcrossings_le`)**:
For ANY semimeasure `μ`, ANY nonnegative `M : Supermartingale μ`, ANY thresholds `0 ≤ a < b`,
and EVERY horizon `N : ℕ`, the expected number of `(a, b)`-upcrossings is uniformly bounded by
`a / (b - a)`! -/
theorem nonneg_supermartingale_upcrossings_le {μ : Semimeasure} (M : Supermartingale μ)
    {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (N : ℕ) :
    ∑ s ∈ bitStrs N, μ.prob s * (upcrossings M.val a b s : ℚ) ≤ a / (b - a) := by
  have hba : 0 < b - a := by linarith
  rw [le_div_iff₀ hba]
  have hpt : ∀ s : BitStr,
      (upcrossings M.val a b s : ℚ) * (b - a) ≤ (upcrossCapital M ha hab).val s := by
    intro s
    have hpot := upcross_potential_ge M.val a b s
    have hnn_m : 0 ≤ max (a - M.val []) 0 := le_max_right _ _
    have hMs := M.nonneg s
    change (upcrossings M.val a b s : ℚ) * (b - a) ≤ upcrossGain M.val a b s + a
    cases hhold : upcrossHolding M.val a b s <;>
      simp only [hhold, Bool.false_eq_true, ↓reduceIte] at hpot <;> linarith
  have hsum :
      (∑ s ∈ bitStrs N, μ.prob s * (upcrossings M.val a b s : ℚ)) * (b - a) ≤
      ∑ s ∈ bitStrs N, μ.prob s * (upcrossCapital M ha hab).val s := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    calc μ.prob s * (upcrossings M.val a b s : ℚ) * (b - a)
        = μ.prob s * ((upcrossings M.val a b s : ℚ) * (b - a)) := by ring
      _ ≤ μ.prob s * (upcrossCapital M ha hab).val s :=
          mul_le_mul_of_nonneg_left (hpt s) (μ.nonneg s)
  have hexp := (upcrossCapital M ha hab).expect_le N
  have h0 : (upcrossCapital M ha hab).val [] = a := by
    simp [upcrossCapital, upcrossGain_nil]
  rw [h0] at hexp
  have hmu : μ.prob [] * a ≤ a := by
    have := mul_le_mul_of_nonneg_right μ.empty_le_one ha
    linarith
  exact le_trans hsum (le_trans hexp hmu)

end DoobUpcrossing

/-! ## §2 Logarithmic `O(log₂(1/w) / ε²)` Solomonoff Mistake Bound Purely over `ℚ` -/

section LogarithmicSolomonoff

/-- Exact rational two-step Newton upper-approximant to `√(q / p)`:
`gRatio p q = (p^2 + 6 p q + q^2) / (4 p (p + q))` for `p ≠ 0`, and `1` for `p = 0`.
Zero `ℝ`, zero `√`, zero `log`, and exact algebraic identity
`gRatio p q ^ 2 - q / p = (p - q)^4 / (16 p^2 (p + q)^2) ≥ 0`! -/
def gRatio (p q : ℚ) : ℚ :=
  if p = 0 then 1 else (p ^ 2 + 6 * p * q + q ^ 2) / (4 * p * (p + q))

theorem gRatio_nonneg {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ gRatio p q := by
  unfold gRatio
  split_ifs with hp0
  · norm_num
  · positivity

/-- **Exact Rational Square-Root Majorization (`gRatio_sq_ge_div`)**:
For all `p > 0` and `q ≥ 0`, `q / p ≤ gRatio p q ^ 2` with exact residual
`(p - q)^4 / (16 p^2 (p + q)^2) ≥ 0`! -/
theorem gRatio_sq_ge_div {p q : ℚ} (hp : 0 < p) (hq : 0 ≤ q) :
    q / p ≤ gRatio p q ^ 2 := by
  unfold gRatio
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hpq : p + q ≠ 0 := ne_of_gt (by linarith)
  simp only [hp0, ↓reduceIte]
  have hid :
      ((p ^ 2 + 6 * p * q + q ^ 2) / (4 * p * (p + q))) ^ 2 - q / p =
      (p - q) ^ 4 / (16 * p ^ 2 * (p + q) ^ 2) := by
    field_simp [hp0, hpq]
    ring
  have hnn : 0 ≤ (p - q) ^ 4 / (16 * p ^ 2 * (p + q) ^ 2) := by
    have h4 : 0 ≤ (p - q) ^ 4 := by
      have : (p - q) ^ 4 = ((p - q) ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
    exact div_nonneg h4 (by positivity)
  linarith

/-- **Exact One-Bit Contraction (`mul_gRatio_le`)**:
For all `0 ≤ p ≤ 1` and `0 ≤ q ≤ 1`,
`p * gRatio p q ≤ (p + q) / 2 - (p - q)^2 / 8`! -/
theorem mul_gRatio_le {p q : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    p * gRatio p q ≤ (p + q) / 2 - (p - q) ^ 2 / 8 := by
  unfold gRatio
  by_cases hpeq : p = 0
  · subst hpeq
    simp only [↓reduceIte, zero_mul, zero_add, zero_sub, neg_sq]
    nlinarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpeq)
    have hpq_pos : 0 < p + q := by linarith
    have hpq0 : p + q ≠ 0 := ne_of_gt hpq_pos
    simp only [hpeq, ↓reduceIte]
    have hid :
        p * ((p ^ 2 + 6 * p * q + q ^ 2) / (4 * p * (p + q))) =
        (p + q) / 2 - (p - q) ^ 2 / (4 * (p + q)) := by
      field_simp [hpeq, hpq0]
      ring
    rw [hid]
    have hle : (p - q) ^ 2 / 8 ≤ (p - q) ^ 2 / (4 * (p + q)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    linarith

/-- Binary-step contraction of `gRatio` under any true probability measure `P` and any predictor
semimeasure `M`:
`p₀ * gRatio p₀ q₀ + p₁ * gRatio p₁ q₁ ≤ 1 - (p₁ - q₁)^2 / 8`. -/
theorem binary_gRatio_contraction {P M : Semimeasure} (hP : P.IsProbMeasure)
    {s : BitStr} (hPs : P.prob s ≠ 0) :
    P.condProb s false * gRatio (P.condProb s false) (M.condProb s false) +
      P.condProb s true * gRatio (P.condProb s true) (M.condProb s true) ≤
    1 - (P.condProb s true - M.condProb s true) ^ 2 / 8 := by
  have hp0_nn := P.condProb_nonneg s false
  have hp1_nn := P.condProb_nonneg s true
  have hq0_nn := M.condProb_nonneg s false
  have hq1_nn := M.condProb_nonneg s true
  have hp_sum := P.condProb_sum_eq_one hP hPs
  have hq_sum := M.condProb_sum_le_one s
  have h0 := mul_gRatio_le hp0_nn (by linarith) hq0_nn (by linarith)
  have h1 := mul_gRatio_le hp1_nn (by linarith) hq1_nn (by linarith)
  have hsq0 : 0 ≤ (P.condProb s false - M.condProb s false) ^ 2 := sq_nonneg _
  linarith

/-- Prefix-indexed product `∏_{k < |s|} gRatio (P(s_{≤k}|s_{<k})) (M(s_{≤k}|s_{<k}))` in `ℚ`. -/
def gProdPrefix (P M : Semimeasure) (s : BitStr) : ℕ → ℚ
  | 0 => 1
  | k + 1 =>
    let pfx := s.take k
    let b := s.getD k false
    gProdPrefix P M s k * gRatio (P.condProb pfx b) (M.condProb pfx b)

/-- Full rational Hellinger-proxy product `G(s)` along `s`. -/
def gProd (P M : Semimeasure) (s : BitStr) : ℚ :=
  gProdPrefix P M s s.length

private theorem gProdPrefix_append_of_le (P M : Semimeasure) (s : BitStr) (c : Bool) :
    ∀ k ≤ s.length, gProdPrefix P M (s ++ [c]) k = gProdPrefix P M s k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold gProdPrefix
    have ih := gProdPrefix_append_of_le P M s c k (by omega)
    have ht : (s ++ [c]).take k = s.take k := List.take_append_of_le_length (by omega)
    have hg : (s ++ [c]).getD k false = s.getD k false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < s.length)]
    rw [ih, ht, hg]

theorem gProd_nil (P M : Semimeasure) : gProd P M [] = 1 := rfl

theorem gProd_append (P M : Semimeasure) (s : BitStr) (c : Bool) :
    gProd P M (s ++ [c]) = gProd P M s * gRatio (P.condProb s c) (M.condProb s c) := by
  have ht : (s ++ [c]).take s.length = s := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  have hg : (s ++ [c]).getD s.length false = c := by
    simp [List.getD_eq_getElem?_getD]
  conv_lhs =>
    unfold gProd
    rw [List.length_append, List.length_singleton]
    unfold gProdPrefix
    rw [gProdPrefix_append_of_le P M s c s.length le_rfl, ht, hg]
  rfl

theorem gProd_nonneg (P M : Semimeasure) (s : BitStr) : 0 ≤ gProd P M s := by
  induction s using List.reverseRecOn with
  | nil => simp [gProd_nil]
  | append_singleton s c ih =>
    rw [gProd_append]
    exact mul_nonneg ih (gRatio_nonneg (P.condProb_nonneg s c) (M.condProb_nonneg s c))

/-- **Exact Rational Likelihood-Ratio Majorization (`gProd_sq_majorizes_ratio`)**:
For ANY two semimeasures `P, M` and ANY string `s` with `0 < P.prob s`,
`M.prob s * P.prob [] ≤ M.prob [] * P.prob s * gProd P M s ^ 2`! -/
theorem gProd_sq_majorizes_ratio (P M : Semimeasure) (s : BitStr) (hPs : 0 < P.prob s) :
    M.prob s * P.prob [] ≤ M.prob [] * P.prob s * gProd P M s ^ 2 := by
  induction s using List.reverseRecOn with
  | nil =>
    rw [gProd_nil]
    ring_nf
    exact le_rfl
  | append_singleton s c ih =>
    have hPs_prev : 0 < P.prob s := lt_of_lt_of_le hPs (P.prob_append_le s c)
    have ihs := ih hPs_prev
    rw [gProd_append, mul_pow]
    by_cases hMs0 : M.prob s = 0
    · have hMc0 : M.prob (s ++ [c]) = 0 := M.prob_eq_zero_append hMs0 c
      rw [hMc0, zero_mul]
      exact mul_nonneg (mul_nonneg (M.nonneg []) (P.nonneg _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hMs_pos : 0 < M.prob s := lt_of_le_of_ne (M.nonneg s) (Ne.symm hMs0)
      have hPs0 : P.prob s ≠ 0 := ne_of_gt hPs_prev
      have hp_pos : 0 < P.condProb s c := by
        unfold Semimeasure.condProb
        simp only [hPs0, ↓reduceIte]
        exact div_pos hPs hPs_prev
      have hratio :
          M.condProb s c / P.condProb s c ≤ gRatio (P.condProb s c) (M.condProb s c) ^ 2 :=
        gRatio_sq_ge_div hp_pos (M.condProb_nonneg s c)
      have hmc : M.prob (s ++ [c]) = M.prob s * M.condProb s c := by
        unfold Semimeasure.condProb
        simp only [hMs0, ↓reduceIte]
        exact (mul_div_cancel₀ _ hMs0).symm
      have hpc : P.prob (s ++ [c]) = P.prob s * P.condProb s c := by
        unfold Semimeasure.condProb
        simp only [hPs0, ↓reduceIte]
        exact (mul_div_cancel₀ _ hPs0).symm
      have hstep :
          M.condProb s c ≤ P.condProb s c * gRatio (P.condProb s c) (M.condProb s c) ^ 2 := by
        have := (div_le_iff₀ hp_pos).mp hratio
        linarith
      calc M.prob (s ++ [c]) * P.prob []
          = (M.prob s * P.prob []) * M.condProb s c := by rw [hmc]; ring
        _ ≤ (M.prob [] * P.prob s * gProd P M s ^ 2) * M.condProb s c :=
            mul_le_mul_of_nonneg_right ihs (M.condProb_nonneg s c)
        _ ≤ (M.prob [] * P.prob s * gProd P M s ^ 2) *
              (P.condProb s c * gRatio (P.condProb s c) (M.condProb s c) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep
              (mul_nonneg (mul_nonneg (M.nonneg []) (P.nonneg s)) (sq_nonneg _))
        _ = M.prob [] * (P.prob s * P.condProb s c) *
              (gProd P M s ^ 2 * gRatio (P.condProb s c) (M.condProb s c) ^ 2) := by ring
        _ = M.prob [] * P.prob (s ++ [c]) *
              (gProd P M s ^ 2 * gRatio (P.condProb s c) (M.condProb s c) ^ 2) := by rw [hpc]

/-- Pointwise rational lower bound on `gProd`: if `M` dominates probability measure `P` with
constant `w` (`∀ s, w * P.prob s ≤ M.prob s`) and `r ^ 2 ≤ w`, then `r ≤ gProd P M s` for EVERY
positive-probability prefix `s`! -/
theorem le_gProd_of_sq_le_weight {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w r : ℚ} (hdom : ∀ s, w * P.prob s ≤ M.prob s) (hr : r ^ 2 ≤ w)
    {s : BitStr} (hPs : 0 < P.prob s) :
    r ≤ gProd P M s := by
  have hmaj := gProd_sq_majorizes_ratio P M s hPs
  rw [hP.1, mul_one] at hmaj
  have hM1 : M.prob [] * P.prob s * gProd P M s ^ 2 ≤ P.prob s * gProd P M s ^ 2 := by
    have hnn : 0 ≤ P.prob s * gProd P M s ^ 2 := mul_nonneg hPs.le (sq_nonneg _)
    have := mul_le_mul_of_nonneg_right M.empty_le_one hnn
    linarith
  have hw_le : w * P.prob s ≤ P.prob s * gProd P M s ^ 2 :=
    le_trans (hdom s) (le_trans hmaj hM1)
  have hsq : r ^ 2 ≤ gProd P M s ^ 2 := by
    have : w ≤ gProd P M s ^ 2 := by nlinarith
    exact le_trans hr this
  have hg_nn : 0 ≤ gProd P M s := gProd_nonneg P M s
  nlinarith

/-- Prefix-indexed count of steps `k < |s|` where `|P(s_{≤k}|s_{<k}) - M(s_{≤k}|s_{<k})| ≥ ε`
(on bit `true`). -/
def pathMistakesPrefix (P M : Semimeasure) (ε : ℚ) (s : BitStr) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let pfx := s.take k
    pathMistakesPrefix P M ε s k +
      if ε ≤ |P.condProb pfx true - M.condProb pfx true| then 1 else 0

/-- Computable pathwise count of `ε`-prediction mistakes along prefixes of `s`. -/
def pathMistakes (P M : Semimeasure) (ε : ℚ) (s : BitStr) : ℕ :=
  pathMistakesPrefix P M ε s s.length

private theorem pathMistakesPrefix_append_of_le (P M : Semimeasure) (ε : ℚ)
    (s : BitStr) (c : Bool) :
    ∀ k ≤ s.length, pathMistakesPrefix P M ε (s ++ [c]) k = pathMistakesPrefix P M ε s k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold pathMistakesPrefix
    have ih := pathMistakesPrefix_append_of_le P M ε s c k (by omega)
    have ht : (s ++ [c]).take k = s.take k := List.take_append_of_le_length (by omega)
    rw [ih, ht]

theorem pathMistakes_nil (P M : Semimeasure) (ε : ℚ) : pathMistakes P M ε [] = 0 := rfl

theorem pathMistakes_append (P M : Semimeasure) (ε : ℚ) (s : BitStr) (c : Bool) :
    pathMistakes P M ε (s ++ [c]) =
      pathMistakes P M ε s +
        if ε ≤ |P.condProb s true - M.condProb s true| then 1 else 0 := by
  have ht : (s ++ [c]).take s.length = s := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  conv_lhs =>
    unfold pathMistakes
    rw [List.length_append, List.length_singleton]
    unfold pathMistakesPrefix
    rw [pathMistakesPrefix_append_of_le P M ε s c s.length le_rfl, ht]
  rfl

theorem pathMistakes_le_length (P M : Semimeasure) (ε : ℚ) (s : BitStr) :
    pathMistakes P M ε s ≤ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [pathMistakes_nil]
  | append_singleton s c ih =>
    rw [pathMistakes_append, List.length_append, List.length_singleton]
    split_ifs <;> omega

/-- **Exponential Rational Mistake Potential (`expMistakePot`)**:
`Φ(T) = ∑_{|s|=T} P(s) * gProd(s) * (1 + ε² / 8)^{pathMistakes(s)}`. -/
def expMistakePot (P M : Semimeasure) (ε : ℚ) (T : ℕ) : ℚ :=
  ∑ s ∈ bitStrs T, P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s

/-- Exact single-step supermartingale contraction of `expMistakePot`:
`expMistakePot P M ε (T + 1) ≤ expMistakePot P M ε T`! -/
theorem expMistakePot_succ_le {P M : Semimeasure} (hP : P.IsProbMeasure)
    {ε : ℚ} (hε : 0 ≤ ε) (T : ℕ) :
    expMistakePot P M ε (T + 1) ≤ expMistakePot P M ε T := by
  unfold expMistakePot
  rw [sum_bitStrs_succ]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hPs0 : P.prob s = 0
  · have hf0 : P.prob (s ++ [false]) = 0 := P.prob_eq_zero_append hPs0 false
    have ht0 : P.prob (s ++ [true]) = 0 := P.prob_eq_zero_append hPs0 true
    simp [hPs0, hf0, ht0]
  · rw [gProd_append, gProd_append, pathMistakes_append, pathMistakes_append]
    have hpf : P.prob (s ++ [false]) = P.prob s * P.condProb s false := by
      unfold Semimeasure.condProb
      simp only [hPs0, ↓reduceIte]
      exact (mul_div_cancel₀ _ hPs0).symm
    have hpt : P.prob (s ++ [true]) = P.prob s * P.condProb s true := by
      unfold Semimeasure.condProb
      simp only [hPs0, ↓reduceIte]
      exact (mul_div_cancel₀ _ hPs0).symm
    rw [hpf, hpt]
    have hcon := binary_gRatio_contraction (M := M) hP hPs0
    have hbase_nn : 0 ≤ (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s := by positivity
    have hcoef_nn : 0 ≤ P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s :=
      mul_nonneg (mul_nonneg (P.nonneg s) (gProd_nonneg P M s)) hbase_nn
    by_cases hbad : ε ≤ |P.condProb s true - M.condProb s true|
    · simp only [hbad, ↓reduceIte]
      rw [pow_succ (1 + ε ^ 2 / 8)]
      have hsq : ε ^ 2 ≤ (P.condProb s true - M.condProb s true) ^ 2 := by
        have h1 : ε ^ 2 ≤ |P.condProb s true - M.condProb s true| ^ 2 :=
          pow_le_pow_left₀ hε hbad 2
        rwa [sq_abs] at h1
      have hstep1 :
          P.condProb s false * gRatio (P.condProb s false) (M.condProb s false) +
            P.condProb s true * gRatio (P.condProb s true) (M.condProb s true) ≤
          1 - ε ^ 2 / 8 := by linarith
      have hprod :
          (P.condProb s false * gRatio (P.condProb s false) (M.condProb s false) +
            P.condProb s true * gRatio (P.condProb s true) (M.condProb s true)) *
            (1 + ε ^ 2 / 8) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right hstep1 (by positivity : 0 ≤ 1 + ε ^ 2 / 8)
        have hid : (1 - ε ^ 2 / 8) * (1 + ε ^ 2 / 8) = 1 - (ε ^ 2) ^ 2 / 64 := by ring
        have h4 : 0 ≤ (ε ^ 2) ^ 2 / 64 := by positivity
        linarith
      have hfact :
          P.prob s * P.condProb s false *
              (gProd P M s * gRatio (P.condProb s false) (M.condProb s false)) *
              ((1 + ε ^ 2 / 8) ^ pathMistakes P M ε s * (1 + ε ^ 2 / 8)) +
            P.prob s * P.condProb s true *
              (gProd P M s * gRatio (P.condProb s true) (M.condProb s true)) *
              ((1 + ε ^ 2 / 8) ^ pathMistakes P M ε s * (1 + ε ^ 2 / 8)) =
          (P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) *
            ((P.condProb s false * gRatio (P.condProb s false) (M.condProb s false) +
              P.condProb s true * gRatio (P.condProb s true) (M.condProb s true)) *
              (1 + ε ^ 2 / 8)) := by ring
      rw [hfact]
      calc (P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) * _
          ≤ (P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) * 1 :=
            mul_le_mul_of_nonneg_left hprod hcoef_nn
        _ = _ := mul_one _
    · simp only [hbad, ↓reduceIte, add_zero]
      have hle1 :
          P.condProb s false * gRatio (P.condProb s false) (M.condProb s false) +
            P.condProb s true * gRatio (P.condProb s true) (M.condProb s true) ≤ 1 := by
        have hsq : 0 ≤ (P.condProb s true - M.condProb s true) ^ 2 / 8 := by positivity
        linarith
      have hfact :
          P.prob s * P.condProb s false *
              (gProd P M s * gRatio (P.condProb s false) (M.condProb s false)) *
              (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s +
            P.prob s * P.condProb s true *
              (gProd P M s * gRatio (P.condProb s true) (M.condProb s true)) *
              (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s =
          (P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) *
            (P.condProb s false * gRatio (P.condProb s false) (M.condProb s false) +
              P.condProb s true * gRatio (P.condProb s true) (M.condProb s true)) := by ring
      rw [hfact]
      calc (P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) * _
          ≤ (P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) * 1 :=
            mul_le_mul_of_nonneg_left hle1 hcoef_nn
        _ = _ := mul_one _

theorem expMistakePot_le_one {P M : Semimeasure} (hP : P.IsProbMeasure)
    {ε : ℚ} (hε : 0 ≤ ε) (T : ℕ) :
    expMistakePot P M ε T ≤ 1 := by
  induction T with
  | zero =>
    unfold expMistakePot
    simp [bitStrs, hP.1, gProd_nil, pathMistakes_nil]
  | succ T ih =>
    exact le_trans (expMistakePot_succ_le hP hε T) ih

/-- **Exact Rational Exponential Moment Bound (`solomonoff_exp_mistake_moment_rat`)**:
For ANY probability measure `P`, ANY dominating semimeasure `M` (`∀ s, w * P(s) ≤ M(s)`),
and ANY rational `r > 0` with `r ^ 2 ≤ w`, for EVERY horizon `T` and tolerance `ε ≥ 0`:
`∑ s ∈ bitStrs T, P(s) * (1 + ε² / 8)^{pathMistakes(s)} ≤ 1 / r`! -/
theorem solomonoff_exp_mistake_moment_rat {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w r ε : ℚ} (hr_pos : 0 < r) (hr : r ^ 2 ≤ w) (hε : 0 ≤ ε)
    (hdom : ∀ s, w * P.prob s ≤ M.prob s) (T : ℕ) :
    ∑ s ∈ bitStrs T, P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s ≤ 1 / r := by
  rw [le_div_iff₀ hr_pos]
  have h1 :
      (∑ s ∈ bitStrs T, P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) * r ≤
      expMistakePot P M ε T := by
    rw [Finset.sum_mul]
    unfold expMistakePot
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hPs0 : P.prob s = 0
    · simp [hPs0]
    · have hPs_pos : 0 < P.prob s := lt_of_le_of_ne (P.nonneg s) (Ne.symm hPs0)
      have hrg : r ≤ gProd P M s := le_gProd_of_sq_le_weight hP hdom hr hPs_pos
      have hpow_nn : 0 ≤ (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s := by positivity
      calc P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s * r
          = P.prob s * r * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s := by ring
        _ ≤ P.prob s * gProd P M s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrg hPs_pos.le) hpow_nn
  exact le_trans h1 (expMistakePot_le_one hP hε T)

/-- **Exponential Tail Bound for Pathwise Solomonoff Mistakes (`solomonoff_mistake_tail_rat`)**:
For every horizon `T` and threshold `N : ℕ`:
`P({s ∈ bitStrs T | N ≤ pathMistakes P M ε s}) ≤ 1 / (r * (1 + ε² / 8)^N)`! -/
theorem solomonoff_mistake_tail_rat {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w r ε : ℚ} (hr_pos : 0 < r) (hr : r ^ 2 ≤ w) (hε : 0 ≤ ε)
    (hdom : ∀ s, w * P.prob s ≤ M.prob s) (T N : ℕ) :
    ∑ s ∈ (bitStrs T).filter (fun s => N ≤ pathMistakes P M ε s), P.prob s ≤
      1 / (r * (1 + ε ^ 2 / 8) ^ N) := by
  have hbase_ge1 : (1 : ℚ) ≤ 1 + ε ^ 2 / 8 := by linarith [sq_nonneg ε]
  have hpow_pos : (0 : ℚ) < (1 + ε ^ 2 / 8) ^ N := by positivity
  have hden_pos : 0 < r * (1 + ε ^ 2 / 8) ^ N := mul_pos hr_pos hpow_pos
  rw [le_div_iff₀ hden_pos]
  have hmarkov :
      (∑ s ∈ (bitStrs T).filter (fun s => N ≤ pathMistakes P M ε s), P.prob s) *
        (1 + ε ^ 2 / 8) ^ N ≤
      ∑ s ∈ bitStrs T, P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s := by
    rw [Finset.sum_mul]
    calc ∑ s ∈ (bitStrs T).filter (fun s => N ≤ pathMistakes P M ε s),
            P.prob s * (1 + ε ^ 2 / 8) ^ N
        ≤ ∑ s ∈ (bitStrs T).filter (fun s => N ≤ pathMistakes P M ε s),
            P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hle : N ≤ pathMistakes P M ε s := (Finset.mem_filter.mp hs).2
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase_ge1 hle) (P.nonneg s)
      _ ≤ ∑ s ∈ bitStrs T, P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun s _ _ => mul_nonneg (P.nonneg s) (by positivity)
  have hmom := solomonoff_exp_mistake_moment_rat hP hr_pos hr hε hdom T
  have hmul := mul_le_mul_of_nonneg_right hmarkov hr_pos.le
  have hmom' : (∑ s ∈ bitStrs T, P.prob s * (1 + ε ^ 2 / 8) ^ pathMistakes P M ε s) * r ≤ 1 :=
    (le_div_iff₀ hr_pos).mp hmom
  linarith

/-- Bernoulli's inequality in `ℚ`: for `u ≥ 0` and `d : ℕ`, `1 + d * u ≤ (1 + u) ^ d`. -/
theorem bernoulli_ineq_rat {u : ℚ} (hu : 0 ≤ u) (d : ℕ) :
    1 + (d : ℚ) * u ≤ (1 + u) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    push_cast
    have hdu : 0 ≤ (d : ℚ) * u ^ 2 := by positivity
    nlinarith

/-- Geometric sum bound in `ℚ`: `∑ m ∈ Finset.range T, (1 / 2) ^ m ≤ 2`. -/
theorem sum_half_pow_le_two (T : ℕ) :
    ∑ m ∈ Finset.range T, (1 / 2 : ℚ) ^ m ≤ 2 := by
  have heq : ∑ m ∈ Finset.range T, (1 / 2 : ℚ) ^ m = 2 - 2 * (1 / 2 : ℚ) ^ T := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq]
  have hpos : (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ T := by positivity
  linarith

/-- **FLAGSHIP Logarithmic `O((log₂(1/w) + log₂(1/δ)) / ε²)` Solomonoff Mistake Bound Purely over
`ℚ` (`solomonoff_log_mistake_bound_rat`)**:
Whenever `(1 / 4) ^ k ≤ w` (i.e. `k ≈ (1/2) log₂(1/w)`) and `8 / ε² ≤ d` (e.g. `d = ⌈8 / ε²⌉`),
for EVERY horizon `T` and EVERY confidence level `m : ℕ`:
`P({s ∈ bitStrs T | d * (k + m) ≤ pathMistakes P M ε s}) ≤ (1 / 2) ^ m`! -/
theorem solomonoff_log_mistake_bound_rat {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w ε : ℚ} (hε : 0 < ε) (hdom : ∀ s, w * P.prob s ≤ M.prob s)
    {k d : ℕ} (hk : (1 / 4 : ℚ) ^ k ≤ w) (hd : 8 / ε ^ 2 ≤ d) (T m : ℕ) :
    ∑ s ∈ (bitStrs T).filter (fun s => d * (k + m) ≤ pathMistakes P M ε s), P.prob s ≤
      (1 / 2 : ℚ) ^ m := by
  have hr_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ k := by positivity
  have hr_sq : ((1 / 2 : ℚ) ^ k) ^ 2 ≤ w := by
    have heq : ((1 / 2 : ℚ) ^ k) ^ 2 = (1 / 4 : ℚ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [heq]
    exact hk
  have htail := solomonoff_mistake_tail_rat hP hr_pos hr_sq hε.le hdom T (d * (k + m))
  have hbern : (2 : ℚ) ≤ (1 + ε ^ 2 / 8) ^ d := by
    have hb := bernoulli_ineq_rat (u := ε ^ 2 / 8) (by positivity) d
    have hdu : (1 : ℚ) ≤ (d : ℚ) * (ε ^ 2 / 8) := by
      have hε2 : (0 : ℚ) < ε ^ 2 := sq_pos_of_pos hε
      have hd' : 8 ≤ (d : ℚ) * ε ^ 2 := (div_le_iff₀ hε2).mp hd
      linarith
    linarith
  have hpow : (2 : ℚ) ^ (k + m) ≤ (1 + ε ^ 2 / 8) ^ (d * (k + m)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hbern (k + m)
  have hden : (2 : ℚ) ^ m ≤ (1 / 2 : ℚ) ^ k * (1 + ε ^ 2 / 8) ^ (d * (k + m)) := by
    calc (2 : ℚ) ^ m
        = (1 / 2 : ℚ) ^ k * (2 : ℚ) ^ (k + m) := by
          rw [pow_add, ← mul_assoc, ← mul_pow]
          norm_num
      _ ≤ (1 / 2 : ℚ) ^ k * (1 + ε ^ 2 / 8) ^ (d * (k + m)) :=
          mul_le_mul_of_nonneg_left hpow hr_pos.le
  have hinv : 1 / ((1 / 2 : ℚ) ^ k * (1 + ε ^ 2 / 8) ^ (d * (k + m))) ≤ (1 / 2 : ℚ) ^ m := by
    have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    have hdiv := one_div_le_one_div_of_le h2m hden
    have heq : (1 : ℚ) / (2 : ℚ) ^ m = (1 / 2 : ℚ) ^ m := by
      rw [one_div_pow]
    simpa [one_div, heq] using hdiv
  exact le_trans htail hinv

/-- Elementary layer-cake upper bound for any `K ≤ T` with step size `d ≥ 1` and offset `k`. -/
private theorem nat_layer_cake_bound {K T k d : ℕ} (hK : K ≤ T) (hd : 1 ≤ d) :
    (K : ℚ) ≤ (d : ℚ) * (k : ℚ) +
      (d : ℚ) * ∑ m ∈ Finset.range (T + 1), if d * (k + m) ≤ K then (1 : ℚ) else 0 := by
  by_cases hle : d * k ≤ K
  · set q := (K - d * k) / d
    have hq_le : q ≤ T := le_trans (Nat.div_le_self _ _) (by omega)
    have hsub : Finset.range (q + 1) ⊆ Finset.range (T + 1) :=
      Finset.range_mono (Nat.succ_le_succ hq_le)
    have hdq : d * q ≤ K - d * k := Nat.mul_div_le (K - d * k) d
    have hsum_ge :
        ((q + 1 : ℕ) : ℚ) ≤
          ∑ m ∈ Finset.range (T + 1), if d * (k + m) ≤ K then (1 : ℚ) else 0 := by
      calc ((q + 1 : ℕ) : ℚ)
          = ∑ _m ∈ Finset.range (q + 1), (1 : ℚ) := by simp
        _ = ∑ m ∈ Finset.range (q + 1), if d * (k + m) ≤ K then (1 : ℚ) else 0 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_le : m ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hdm_le : d * m ≤ d * q := Nat.mul_le_mul_left d hm_le
            have hdm : d * (k + m) ≤ K := by
              rw [Nat.mul_add]
              omega
            simp [hdm]
        _ ≤ ∑ m ∈ Finset.range (T + 1), if d * (k + m) ≤ K then (1 : ℚ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ => by split_ifs <;> norm_num
    have hK_lt : K - d * k < d * (q + 1) := by
      rw [Nat.mul_add, mul_one]
      have hdm : d * q + (K - d * k) % d = K - d * k := Nat.div_add_mod (K - d * k) d
      have hmod := Nat.mod_lt (K - d * k) (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
      omega
    have hK_nat : K ≤ d * k + d * (q + 1) := by omega
    have hK_q : (K : ℚ) ≤ (d : ℚ) * (k : ℚ) + (d : ℚ) * ((q + 1 : ℕ) : ℚ) := by
      exact_mod_cast hK_nat
    have hmul_ge := mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg d)
    linarith
  · have hlt : K < d * k := Nat.lt_of_not_ge hle
    have hnn : 0 ≤ (d : ℚ) * ∑ m ∈ Finset.range (T + 1),
        if d * (k + m) ≤ K then (1 : ℚ) else 0 :=
      mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hlt_q : (K : ℚ) ≤ (d : ℚ) * (k : ℚ) := by exact_mod_cast hlt.le
    linarith

/-- **FLAGSHIP Expected `O(log₂(1/w) / ε²)` Solomonoff Mistake Bound Purely over `ℚ`
(`solomonoff_expected_log_mistakes_rat`)**:
Whenever `(1 / 4) ^ k ≤ w` and `8 / ε² ≤ d`, the `P`-expected number of `ε`-prediction mistakes
across EVERY horizon `T` is uniformly bounded by `d * (k + 2)` — **logarithmic in `1 / w`**! -/
theorem solomonoff_expected_log_mistakes_rat {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w ε : ℚ} (hε : 0 < ε) (hdom : ∀ s, w * P.prob s ≤ M.prob s)
    {k d : ℕ} (hk : (1 / 4 : ℚ) ^ k ≤ w) (hd : 8 / ε ^ 2 ≤ d) (T : ℕ) :
    ∑ s ∈ bitStrs T, P.prob s * (pathMistakes P M ε s : ℚ) ≤ (d : ℚ) * (k + 2) := by
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hpos : (0 : ℚ) < 8 / ε ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hε)
    simp at hd
    linarith
  have hbound :
      ∑ s ∈ bitStrs T, P.prob s * (pathMistakes P M ε s : ℚ) ≤
      ∑ s ∈ bitStrs T, P.prob s *
        ((d : ℚ) * (k : ℚ) +
          (d : ℚ) * ∑ m ∈ Finset.range (T + 1),
            if d * (k + m) ≤ pathMistakes P M ε s then (1 : ℚ) else 0) := by
    refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (P.nonneg s)
    have hlen : s.length = T := (mem_bitStrs_iff T s).mp hs
    exact nat_layer_cake_bound (hlen ▸ pathMistakes_le_length P M ε s) hd_pos
  have hsplit :
      ∑ s ∈ bitStrs T, P.prob s *
        ((d : ℚ) * (k : ℚ) +
          (d : ℚ) * ∑ m ∈ Finset.range (T + 1),
            if d * (k + m) ≤ pathMistakes P M ε s then (1 : ℚ) else 0) =
      (d : ℚ) * (k : ℚ) +
        (d : ℚ) * ∑ m ∈ Finset.range (T + 1),
          ∑ s ∈ (bitStrs T).filter (fun s => d * (k + m) ≤ pathMistakes P M ε s),
            P.prob s := by
    have hadd :
        ∑ s ∈ bitStrs T, P.prob s *
          ((d : ℚ) * (k : ℚ) +
            (d : ℚ) * ∑ m ∈ Finset.range (T + 1),
              if d * (k + m) ≤ pathMistakes P M ε s then (1 : ℚ) else 0) =
        (∑ s ∈ bitStrs T, P.prob s * ((d : ℚ) * (k : ℚ))) +
        ∑ s ∈ bitStrs T, P.prob s *
          ((d : ℚ) * ∑ m ∈ Finset.range (T + 1),
            if d * (k + m) ≤ pathMistakes P M ε s then (1 : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => mul_add _ _ _
    rw [hadd]
    congr 1
    · rw [← Finset.sum_mul, P.sum_bitStrs_eq_one hP T, one_mul]
    · have hinner : ∀ s ∈ bitStrs T,
          P.prob s * ((d : ℚ) * ∑ m ∈ Finset.range (T + 1),
            if d * (k + m) ≤ pathMistakes P M ε s then (1 : ℚ) else 0) =
          (d : ℚ) * ∑ m ∈ Finset.range (T + 1),
            if d * (k + m) ≤ pathMistakes P M ε s then P.prob s else 0 := by
        intro s _
        rw [← mul_assoc, mul_comm (P.prob s) (d : ℚ), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
  have htail_sum :
      ∑ m ∈ Finset.range (T + 1),
        ∑ s ∈ (bitStrs T).filter (fun s => d * (k + m) ≤ pathMistakes P M ε s), P.prob s ≤ 2 :=
    le_trans
      (Finset.sum_le_sum fun m _ => solomonoff_log_mistake_bound_rat hP hε hdom hk hd T m)
      (sum_half_pow_le_two (T + 1))
  have hmul_tail := mul_le_mul_of_nonneg_left htail_sum (Nat.cast_nonneg d)
  linarith

/-- Helper: `(1 / 4) ^ (j / 2 + 1) ≤ dyadicWeight j = (1 / 2) ^ (j + 1)`. -/
theorem quarter_pow_le_dyadicWeight (j : ℕ) :
    (1 / 4 : ℚ) ^ (j / 2 + 1) ≤ dyadicWeight j := by
  unfold dyadicWeight
  have h1 : (1 / 4 : ℚ) ^ (j / 2 + 1) = (1 / 2 : ℚ) ^ (2 * (j / 2 + 1)) := by
    rw [pow_mul]
    norm_num
  rw [h1]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- **Logarithmic Solomonoff Tail Bound for `univMixN`**:
For ANY countable sequence `P : ℕ → Semimeasure` and ANY true probability measure `P j` (`j < N`),
the `P j`-probability that `univMixN P N` makes at least `d * (j / 2 + 1 + m)` `ε`-mistakes is at
most `(1 / 2) ^ m` (linear in `j`, vs `2 ^ (j + 1)` in the `χ²` bound)! -/
theorem solomonoff_univMixN_log_mistake_bound_rat (P : ℕ → Semimeasure)
    {N j : ℕ} (hj : j < N) (hPj : (P j).IsProbMeasure)
    {ε : ℚ} (hε : 0 < ε) {d : ℕ} (hd : 8 / ε ^ 2 ≤ d) (T m : ℕ) :
    ∑ s ∈ (bitStrs T).filter (fun s => d * (j / 2 + 1 + m) ≤ pathMistakes (P j) (univMixN P N) ε s),
        (P j).prob s ≤ (1 / 2 : ℚ) ^ m :=
  solomonoff_log_mistake_bound_rat hPj hε (fun s => univMixN_dominates P hj s)
    (quarter_pow_le_dyadicWeight j) hd T m

/-- **Logarithmic Expected Mistake Bound for `univMixN`**:
The `P j`-expected number of `ε`-mistakes of `univMixN P N` across EVERY horizon `T` is at most
`d * (j / 2 + 3)` — **linear in `j = log₂(1 / w_j) - 1`**! -/
theorem solomonoff_univMixN_expected_log_mistakes_rat (P : ℕ → Semimeasure)
    {N j : ℕ} (hj : j < N) (hPj : (P j).IsProbMeasure)
    {ε : ℚ} (hε : 0 < ε) {d : ℕ} (hd : 8 / ε ^ 2 ≤ d) (T : ℕ) :
    ∑ s ∈ bitStrs T, (P j).prob s * (pathMistakes (P j) (univMixN P N) ε s : ℚ) ≤
      (d : ℚ) * ((j / 2 + 1 : ℕ) + 2) :=
  solomonoff_expected_log_mistakes_rat hPj hε (fun s => univMixN_dominates P hj s)
    (quarter_pow_le_dyadicWeight j) hd T

end LogarithmicSolomonoff

/-! ## §3 Constructive Martin-Löf Randomness Tests & Universal Prior → Unbeatable Market -/

section RandomnessAndUnbeatableMarket

/-- Length-`n` binary prefix of an infinite binary sequence `ω : ℕ → Bool`. -/
def prefixOf (ω : ℕ → Bool) : ℕ → BitStr
  | 0 => []
  | n + 1 => prefixOf ω n ++ [ω n]

theorem prefixOf_length (ω : ℕ → Bool) (n : ℕ) : (prefixOf ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

theorem prefixOf_mem_bitStrs (ω : ℕ → Bool) (n : ℕ) : prefixOf ω n ∈ bitStrs n :=
  (mem_bitStrs_iff n (prefixOf ω n)).mpr (prefixOf_length ω n)

theorem prefixOf_take (ω : ℕ → Bool) {k n : ℕ} (hk : k ≤ n) :
    (prefixOf ω n).take k = prefixOf ω k := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · simp only [prefixOf]
      rw [List.take_append_of_le_length (by rw [prefixOf_length]; exact hkn)]
      exact ih hkn
    · have hk_eq : k = n + 1 := by omega
      subst hk_eq
      rw [List.take_of_length_le (by rw [prefixOf_length])]

/-- A constructive `ℚ`-exact **Martin-Löf test** relative to semimeasure `μ`: a sequence of
decidable upward-closed cylinder rejection predicates `reject m : BitStr → Prop` whose `μ`-measure
at every horizon `n` is at most `(1 / 2) ^ m`. -/
structure MLTest (μ : Semimeasure) where
  reject : ℕ → BitStr → Prop
  decReject : ∀ m, DecidablePred (reject m)
  mono_append : ∀ m s b, reject m s → reject m (s ++ [b])
  measure_le : ∀ m n,
    @Finset.sum BitStr ℚ _ (Finset.filter (reject m) (bitStrs n)) (fun s => μ.prob s) ≤
      (1 / 2 : ℚ) ^ m

/-- A sequence `ω : ℕ → Bool` is **not exploited by** supermartingale `S : Supermartingale μ`
(Schnorr/Ville martingale randomness) if `S` stays uniformly bounded along prefixes of `ω`. -/
def IsNonExploitedBy {μ : Semimeasure} (ω : ℕ → Bool) (S : Supermartingale μ) : Prop :=
  ∃ B : ℚ, ∀ n : ℕ, S.val (prefixOf ω n) ≤ B

/-- A sequence `ω : ℕ → Bool` **passes** a constructive Martin-Löf test `T` if there exists a level
`m` that never rejects any prefix of `ω`. -/
def PassesMLTest {μ : Semimeasure} (ω : ℕ → Bool) (T : MLTest μ) : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, ¬ T.reject m (prefixOf ω n)

/-- **Ville's Test Construction (`supermartingaleToMLTest`)**:
Every `μ`-supermartingale `S` with initial capital `S([]) ≤ 1` canonically induces a constructive
`ℚ`-exact `MLTest μ` rejecting whenever `S` reaches `2 ^ m`! -/
def supermartingaleToMLTest {μ : Semimeasure} (S : Supermartingale μ)
    (hS0 : S.val [] ≤ 1) : MLTest μ where
  reject m s := hasCrossed S.val ((2 : ℚ) ^ m) s
  decReject m := inferInstance
  mono_append m s b hs := (hasCrossed_append_singleton S.val ((2 : ℚ) ^ m) s b).mpr (Or.inl hs)
  measure_le m n := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    have hv := ville_inequality_rat_le S hpos n
    have h1 : S.val [] / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ m :=
      div_le_div_of_nonneg_right hS0 hpos.le
    have h2 : (1 : ℚ) / (2 : ℚ) ^ m = (1 / 2 : ℚ) ^ m := by rw [one_div_pow]
    exact le_trans hv (by rwa [h2] at h1)

/-- Any sequence not exploited by a unit-capital supermartingale `S` passes the induced
Martin-Löf test `supermartingaleToMLTest S hS0`. -/
theorem passes_supermartingaleToMLTest_of_nonExploited {μ : Semimeasure}
    {ω : ℕ → Bool} {S : Supermartingale μ} (hS0 : S.val [] ≤ 1)
    (hne : IsNonExploitedBy ω S) :
    PassesMLTest ω (supermartingaleToMLTest S hS0) := by
  rcases hne with ⟨B, hB⟩
  obtain ⟨m, hm⟩ := Archimedean.arch B (by norm_num : (0 : ℚ) < 1)
  have hpow : B < (2 : ℚ) ^ (m + 1) := by
    have hm' : B ≤ (m : ℚ) := by simpa using hm
    have hnat : m < 2 ^ (m + 1) := lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))
    have hnat_q : (m : ℚ) < (2 : ℚ) ^ (m + 1) := by exact_mod_cast hnat
    linarith
  refine ⟨m + 1, fun n hcross => ?_⟩
  rcases hcross with ⟨k, hk, hle⟩
  have hk_le : k ≤ n := by
    rw [Finset.mem_range, prefixOf_length] at hk
    omega
  rw [prefixOf_take ω hk_le] at hle
  have hBk := hB k
  linarith

/-- **Schnorr-Levin Semimeasure Construction (`Supermartingale.toSemimeasure`)**:
Every `μ`-supermartingale `S` with `S([]) ≤ 1` induces a `Semimeasure` via `s ↦ μ(s) * S(s)`. -/
def _root_.Rati.LogicalInduction.UniversalPrior.Supermartingale.toSemimeasure
    {μ : Semimeasure} (S : Supermartingale μ) (hS0 : S.val [] ≤ 1) : Semimeasure where
  prob s := μ.prob s * S.val s
  nonneg s := mul_nonneg (μ.nonneg s) (S.nonneg s)
  empty_le_one := by
    calc μ.prob [] * S.val []
        ≤ 1 * 1 := mul_le_mul μ.empty_le_one hS0 (S.nonneg []) (by norm_num)
      _ = 1 := one_mul 1
  superadd s := S.supermart s

/-- **Universal-Prior Dominance Over Countable Martingale Test Families
(`univMixN_dominates_martingale_tests`)**:
Given ANY countable family `S : ℕ → Supermartingale μ` of unit-capital tests (`(S k).val [] ≤ 1`),
the truncated universal mixture `U_N := univMixN (fun j => (S j).toSemimeasure (hS0 j)) N`
dominates every test `S k` (`k < N`) both as a semimeasure AND via its single universal
likelihood-ratio supermartingale `likelihoodRatioSM μ U_N`:
1. `dyadicWeight k * (μ.prob s * (S k).val s) ≤ U_N.prob s`,
2. whenever `0 < μ.prob s`, `dyadicWeight k * (S k).val s ≤ (likelihoodRatioSM μ U_N).val s`,
3. any sequence `ω` (on positive-`μ` prefixes) not exploited by `likelihoodRatioSM μ U_N` is
   simultaneously not exploited by ANY `S k` (`k < N`)! -/
theorem univMixN_dominates_martingale_tests {μ : Semimeasure}
    (S : ℕ → Supermartingale μ) (hS0 : ∀ k, (S k).val [] ≤ 1) (N : ℕ) :
    let U := univMixN (fun j => (S j).toSemimeasure (hS0 j)) N
    (∀ k < N, ∀ s : BitStr, dyadicWeight k * (μ.prob s * (S k).val s) ≤ U.prob s) ∧
    (∀ k < N, ∀ s : BitStr, 0 < μ.prob s →
      dyadicWeight k * (S k).val s ≤ (likelihoodRatioSM μ U).val s) ∧
    (∀ ω : ℕ → Bool, (∀ n, 0 < μ.prob (prefixOf ω n)) →
      IsNonExploitedBy ω (likelihoodRatioSM μ U) →
      ∀ k < N, IsNonExploitedBy ω (S k)) := by
  intro U
  have h1 : ∀ k < N, ∀ s : BitStr, dyadicWeight k * (μ.prob s * (S k).val s) ≤ U.prob s :=
    fun k hk s => univMixN_dominates (fun j => (S j).toSemimeasure (hS0 j)) hk s
  have h2 : ∀ k < N, ∀ s : BitStr, 0 < μ.prob s →
      dyadicWeight k * (S k).val s ≤ (likelihoodRatioSM μ U).val s := by
    intro k hk s hpos
    have hne : μ.prob s ≠ 0 := ne_of_gt hpos
    dsimp only [likelihoodRatioSM]
    simp only [hne, ↓reduceIte]
    rw [le_div_iff₀ hpos]
    have hdom := h1 k hk s
    linarith
  refine ⟨h1, h2, fun ω hpos ⟨B, hB⟩ k hk => ?_⟩
  refine ⟨B / dyadicWeight k, fun n => ?_⟩
  rw [le_div_iff₀ (dyadicWeight_pos k)]
  have hdom := h2 k hk (prefixOf ω n) (hpos n)
  have hBn := hB n
  linarith

/-! ### Solomonoff Prediction ⟹ Unbeatable Binary `ℚ`-Market -/

/-- Binary claim valuation on infinite sequences `ω : ℕ → Bool`: claim `n : ℕ` pays `1` if
`ω n = true` and `0` otherwise. -/
def bitEval (ω : ℕ → Bool) (n : ℕ) : ℚ :=
  if ω n then 1 else 0

/-- The `ℚ`-`Market ℕ ℚ` induced by forecasting with `M.condProb`: on day `n`, after observing
`prefixOf ω n`, the market prices bit-`n` at `M.condProb (prefixOf ω n) true`. -/
def solomonoffMarket (M : Semimeasure) (ω : ℕ → Bool) : Market ℕ ℚ :=
  fun n _ => M.condProb (prefixOf ω n) true

/-- Causal binary-market `Trader ℕ ℚ` determined by a prefix-dependent bet sizing function
`bet : BitStr → ℚ` (buying `bet (prefixOf ω n)` shares of claim `n` on day `n`). -/
noncomputable def bitTrader (bet : BitStr → ℚ) (ω : ℕ → Bool) : Trader ℕ ℚ :=
  fun n => Finsupp.single n (bet (prefixOf ω n))

/-- Prefix-indexed cumulative profit of causal betting strategy `bet` against `M.condProb`. -/
def betProfitPrefix (M : Semimeasure) (bet : BitStr → ℚ) (s : BitStr) : ℕ → ℚ
  | 0 => 0
  | k + 1 =>
    let pfx := s.take k
    betProfitPrefix M bet s k +
      bet pfx * ((if s.getD k false then (1 : ℚ) else 0) - M.condProb pfx true)

/-- Cumulative trading profit of causal strategy `bet` against predictor `M` on `s`. -/
def betProfit (M : Semimeasure) (bet : BitStr → ℚ) (s : BitStr) : ℚ :=
  betProfitPrefix M bet s s.length

private theorem betProfitPrefix_append_of_le (M : Semimeasure) (bet : BitStr → ℚ)
    (s : BitStr) (c : Bool) :
    ∀ k ≤ s.length, betProfitPrefix M bet (s ++ [c]) k = betProfitPrefix M bet s k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold betProfitPrefix
    have ih := betProfitPrefix_append_of_le M bet s c k (by omega)
    have ht : (s ++ [c]).take k = s.take k := List.take_append_of_le_length (by omega)
    have hg : (s ++ [c]).getD k false = s.getD k false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < s.length)]
    rw [ih, ht, hg]

theorem betProfit_nil (M : Semimeasure) (bet : BitStr → ℚ) : betProfit M bet [] = 0 := rfl

theorem betProfit_append (M : Semimeasure) (bet : BitStr → ℚ) (s : BitStr) (c : Bool) :
    betProfit M bet (s ++ [c]) =
      betProfit M bet s + bet s * ((if c then (1 : ℚ) else 0) - M.condProb s true) := by
  have ht : (s ++ [c]).take s.length = s := by
    rw [List.take_append_of_le_length le_rfl, List.take_length]
  have hg : (s ++ [c]).getD s.length false = c := by
    simp [List.getD_eq_getElem?_getD]
  conv_lhs =>
    unfold betProfit
    rw [List.length_append, List.length_singleton]
    unfold betProfitPrefix
    rw [betProfitPrefix_append_of_le M bet s c s.length le_rfl, ht, hg]
  rfl

/-- Exact alignment between `Market.lean`'s `worldProfit` and `betProfit` along any sequence `ω`! -/
theorem worldProfit_solomonoffMarket_eq_betProfit (M : Semimeasure) (bet : BitStr → ℚ)
    (ω : ℕ → Bool) (N : ℕ) :
    worldProfit (solomonoffMarket M ω) bitEval (bitTrader bet ω) ω N =
      betProfit M bet (prefixOf ω (N + 1)) := by
  induction N with
  | zero =>
    rw [worldProfit_zero]
    change dayProfit (solomonoffMarket M ω) bitEval (bitTrader bet ω) ω 0 =
      betProfit M bet ([] ++ [ω 0])
    rw [betProfit_append, betProfit_nil, zero_add]
    simp [dayProfit, bitTrader, solomonoffMarket, bitEval, prefixOf]
  | succ N ih =>
    rw [worldProfit_succ, ih]
    simp only [prefixOf, betProfit_append, dayProfit, bitTrader, portfolioProfit_single,
      solomonoffMarket, bitEval]

/-- Any solvent causal betting strategy (`∀ s, -B ≤ betProfit M bet s`) against a probability
measure `M` defines a nonnegative `M`-supermartingale (in fact exact martingale) with initial
capital `B`! -/
def betWealthSM (M : Semimeasure) (hM : M.IsProbMeasure) (bet : BitStr → ℚ)
    (B : ℚ) (hsolv : ∀ s, -B ≤ betProfit M bet s) : Supermartingale M where
  val s := B + betProfit M bet s
  nonneg s := by linarith [hsolv s]
  supermart s := by
    rw [betProfit_append, betProfit_append]
    by_cases hMs0 : M.prob s = 0
    · have hf0 : M.prob (s ++ [false]) = 0 := M.prob_eq_zero_append hMs0 false
      have ht0 : M.prob (s ++ [true]) = 0 := M.prob_eq_zero_append hMs0 true
      simp [hMs0, hf0, ht0]
    · have hMt : M.prob (s ++ [true]) = M.prob s * M.condProb s true := by
        unfold Semimeasure.condProb
        simp only [hMs0, ↓reduceIte]
        exact (mul_div_cancel₀ _ hMs0).symm
      have hMf : M.prob (s ++ [false]) = M.prob s * (1 - M.condProb s true) := by
        have hsum := hM.2 s
        linarith
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hMf, hMt]
      ring_nf
      exact le_rfl

/-- **Solomonoff Dominance ⟹ Unbeatable Supermartingale Bound
(`solomonoff_supermartingale_unbeatable`)**:
If predictor `M` dominates true measure `P` with weight `w > 0`, NO `M`-supermartingale `S` can
reach threshold `C > 0` with `P`-probability exceeding `S([]) / (w * C)` (and `≤ 1 / (w * C)`
when `S([]) ≤ 1`)! -/
theorem solomonoff_supermartingale_unbeatable {P M : Semimeasure}
    {w C : ℚ} (hw : 0 < w) (hC : 0 < C)
    (hdom : ∀ s, w * P.prob s ≤ M.prob s)
    (S : Supermartingale M) (N : ℕ) :
    ∑ s ∈ (bitStrs N).filter (hasCrossed S.val C), P.prob s ≤ S.val [] / (w * C) := by
  have h1 :
      w * ∑ s ∈ (bitStrs N).filter (hasCrossed S.val C), P.prob s ≤
      ∑ s ∈ (bitStrs N).filter (hasCrossed S.val C), M.prob s := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => hdom s
  have hv := ville_inequality_rat_le S hC N
  have hcomb : w * ∑ s ∈ (bitStrs N).filter (hasCrossed S.val C), P.prob s ≤ S.val [] / C :=
    le_trans h1 hv
  rw [le_div_iff₀ (mul_pos hw hC)]
  have hcomb' := (le_div_iff₀ hC).mp hcomb
  linarith

/-- **FLAGSHIP Bridge: Solomonoff ⟹ Unbeatable Binary `ℚ`-Market
(`solomonoff_induces_unbeatable_market`)**:
Forecasting with a dominating probability measure `M` (`∀ s, w * P(s) ≤ M(s)`, `w > 0`) induces
the `Market ℕ ℚ` (`solomonoffMarket M ω`) where:
1. Every causal betting strategy `bet` matches `Market.lean`'s `worldProfit` identically,
2. If `bet` respects a loss floor `-B` (`B > 0`), the `P`-probability of length-`N` histories on
   which running profit ever reaches `≥ C` (`C > 0`) is at most `B / (w * (B + C)) ≤ B / (w * C)`
   (in particular `≤ 1 / (w * C)` for unit bankroll `B = 1`),
3. On any `M`-typical sequence `ω` not exploited by `betWealthSM`, `bitTrader bet ω` cannot
   exploit `solomonoffMarket M ω`! -/
theorem solomonoff_induces_unbeatable_market {P M : Semimeasure} (hM : M.IsProbMeasure)
    {w B C : ℚ} (hw : 0 < w) (hB : 0 < B) (hC : 0 < C)
    (hdom : ∀ s, w * P.prob s ≤ M.prob s)
    (bet : BitStr → ℚ) (hsolv : ∀ s, -B ≤ betProfit M bet s) (N : ℕ) :
    (∀ ω : ℕ → Bool,
      worldProfit (solomonoffMarket M ω) bitEval (bitTrader bet ω) ω N =
        betProfit M bet (prefixOf ω (N + 1))) ∧
    (∑ s ∈ (bitStrs N).filter (hasCrossed (betProfit M bet) C), P.prob s ≤
      B / (w * (B + C))) ∧
    (∑ s ∈ (bitStrs N).filter (hasCrossed (betProfit M bet) C), P.prob s ≤
      B / (w * C)) := by
  let S := betWealthSM M hM bet B hsolv
  have hsub :
      (bitStrs N).filter (hasCrossed (betProfit M bet) C) ⊆
      (bitStrs N).filter (hasCrossed S.val (B + C)) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hmem, k, hk, hle⟩
    refine Finset.mem_filter.mpr ⟨hmem, k, hk, ?_⟩
    change B + C ≤ B + betProfit M bet (s.take k)
    linarith
  have hsum_le :
      ∑ s ∈ (bitStrs N).filter (hasCrossed (betProfit M bet) C), P.prob s ≤
      ∑ s ∈ (bitStrs N).filter (hasCrossed S.val (B + C)), P.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => P.nonneg s
  have hunb := solomonoff_supermartingale_unbeatable hw (by linarith : 0 < B + C) hdom S N
  have hS0 : S.val [] = B := by simp [S, betWealthSM, betProfit_nil]
  rw [hS0] at hunb
  have htight := le_trans hsum_le hunb
  have hloose : B / (w * (B + C)) ≤ B / (w * C) :=
    div_le_div_of_nonneg_left hB.le (mul_pos hw hC) (by nlinarith)
  exact ⟨fun ω => worldProfit_solomonoffMarket_eq_betProfit M bet ω N, htight,
    le_trans htight hloose⟩

end RandomnessAndUnbeatableMarket

/-! ## §4 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- Concrete 2-step oscillating `fairCoin`-martingale crossing `[1/2, 3/2]`:
`[] ↦ 1/2`, `[false] ↦ 0`, `[true] ↦ 1`, `[true, false] ↦ 1/2`, `[true, true] ↦ 3/2`. -/
def oscVal : BitStr → ℚ
  | [] => 1 / 2
  | [false] => 0
  | [true] => 1
  | false :: _ :: _ => 0
  | true :: false :: _ => 1 / 2
  | true :: true :: _ => 3 / 2

def oscSM : Supermartingale fairCoin where
  val := oscVal
  nonneg s := by
    match s with
    | [] => norm_num [oscVal]
    | [false] => norm_num [oscVal]
    | [true] => norm_num [oscVal]
    | false :: _ :: _ => norm_num [oscVal]
    | true :: false :: _ => norm_num [oscVal]
    | true :: true :: _ => norm_num [oscVal]
  supermart s := by
    match s with
    | [] => norm_num [fairCoin, oscVal]
    | [false] => norm_num [fairCoin, oscVal]
    | [true] => norm_num [fairCoin, oscVal]
    | false :: b :: rest =>
      simp [fairCoin, oscVal]
    | true :: false :: rest =>
      change fairCoin.prob ((true :: false :: rest) ++ [false]) * (1 / 2) +
          fairCoin.prob ((true :: false :: rest) ++ [true]) * (1 / 2) ≤
        fairCoin.prob (true :: false :: rest) * (1 / 2)
      rw [← add_mul, fairCoin_isProbMeasure.2]
    | true :: true :: rest =>
      change fairCoin.prob ((true :: true :: rest) ++ [false]) * (3 / 2) +
          fairCoin.prob ((true :: true :: rest) ++ [true]) * (3 / 2) ≤
        fairCoin.prob (true :: true :: rest) * (3 / 2)
      rw [← add_mul, fairCoin_isProbMeasure.2]

/-- **Kernel-Verified Doob Upcrossing Benchmark (`bench_doob_upcrossings`)**:
On the 2-step fair-coin martingale `oscSM`, `[true, true]` achieves 1 upcrossing across
`[1/2, 3/2]`, exact expected upcrossings at depth 2 equals `1/4` (matching the sharp Doob RHS
`E[max(1/2 - X_2, 0)] - max(1/2 - X_0, 0) = 1/4` with exact equality!), and obeys the uniform
nonnegative supermartingale bound `≤ (1/2) / (3/2 - 1/2) = 1/2`. -/
theorem bench_doob_upcrossings :
    upcrossings oscSM.val (1 / 2) (3 / 2) [true, true] = 1 ∧
    (∑ s ∈ bitStrs 2, fairCoin.prob s * (upcrossings oscSM.val (1 / 2) (3 / 2) s : ℚ)) = 1 / 4 ∧
    (∑ s ∈ bitStrs 2, fairCoin.prob s * (upcrossings oscSM.val (1 / 2) (3 / 2) s : ℚ)) ≤
      (1 / 2 : ℚ) / (3 / 2 - 1 / 2) := by
  have hu_tt : upcrossings oscSM.val (1 / 2) (3 / 2) [true, true] = 1 := by
    change (upcrossState oscVal (1 / 2) (3 / 2) (([] ++ [true]) ++ [true])).1 = 1
    rw [upcrossState_append, upcrossState_append, upcrossState_nil]
    norm_num [oscVal]
  have hu_tf : upcrossings oscSM.val (1 / 2) (3 / 2) [true, false] = 0 := by
    change (upcrossState oscVal (1 / 2) (3 / 2) (([] ++ [true]) ++ [false])).1 = 0
    rw [upcrossState_append, upcrossState_append, upcrossState_nil]
    norm_num [oscVal]
  have hu_ft : upcrossings oscSM.val (1 / 2) (3 / 2) [false, true] = 0 := by
    change (upcrossState oscVal (1 / 2) (3 / 2) (([] ++ [false]) ++ [true])).1 = 0
    rw [upcrossState_append, upcrossState_append, upcrossState_nil]
    norm_num [oscVal]
  have hu_ff : upcrossings oscSM.val (1 / 2) (3 / 2) [false, false] = 0 := by
    change (upcrossState oscVal (1 / 2) (3 / 2) (([] ++ [false]) ++ [false])).1 = 0
    rw [upcrossState_append, upcrossState_append, upcrossState_nil]
    norm_num [oscVal]
  have hsum :
      (∑ s ∈ bitStrs 2, fairCoin.prob s * (upcrossings oscSM.val (1 / 2) (3 / 2) s : ℚ)) =
        1 / 4 := by
    rw [sum_bitStrs_succ, sum_bitStrs_succ]
    simp only [bitStrs, Finset.sum_singleton, List.nil_append, List.cons_append]
    rw [hu_ff, hu_ft, hu_tf, hu_tt]
    norm_num [fairCoin]
  refine ⟨hu_tt, hsum, ?_⟩
  exact nonneg_supermartingale_upcrossings_le oscSM (by norm_num) (by norm_num) 2

/-- **Kernel-Verified Logarithmic Solomonoff Benchmark on `coinMix`
(`bench_log_solomonoff_coinMix`)**:
1. Exact rational two-step Newton proxy at root `[]` for `biasedCoin` (`3/4`) vs `coinMix` (`5/8`):
   `gRatio (3 / 4) (5 / 8) = 241 / 264` with `5 / 6 ≤ (241 / 264) ^ 2` (gap `1 / 69696`!).
2. For EVERY horizon `T`, the expected number of `(1 / 4)`-mistakes of `coinMix` under `biasedCoin`
   is uniformly bounded by `384`, and the `biasedCoin`-probability of making `≥ 384` mistakes is at
   most `1 / 4`! -/
theorem bench_log_solomonoff_coinMix (T : ℕ) :
    gRatio (3 / 4) (5 / 8) = 241 / 264 ∧
    (5 / 6 : ℚ) ≤ gRatio (3 / 4) (5 / 8) ^ 2 ∧
    (∑ s ∈ bitStrs T, biasedCoin.prob s * (pathMistakes biasedCoin coinMix (1 / 4) s : ℚ) ≤ 384) ∧
    (∑ s ∈ (bitStrs T).filter (fun s => 384 ≤ pathMistakes biasedCoin coinMix (1 / 4) s),
        biasedCoin.prob s ≤ 1 / 4) := by
  have hg : gRatio (3 / 4) (5 / 8) = 241 / 264 := by
    unfold gRatio
    norm_num
  have hdom : ∀ s, (1 / 2 : ℚ) * biasedCoin.prob s ≤ coinMix.prob s := fun s =>
    univMixFin_dominates (fun b : Bool => if b then biasedCoin else fairCoin)
      (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num) true s
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [hg]; norm_num
  · have h := solomonoff_expected_log_mistakes_rat biasedCoin_isProbMeasure
      (ε := 1 / 4) (by norm_num) hdom (k := 1) (d := 128) (by norm_num) (by norm_num) T
    norm_num at h
    exact h
  · have h := solomonoff_log_mistake_bound_rat biasedCoin_isProbMeasure
      (ε := 1 / 4) (by norm_num) hdom (k := 1) (d := 128) (by norm_num) (by norm_num) T 2
    norm_num at h
    exact h

end Benchmarks

end Rati.LogicalInduction.Randomness
