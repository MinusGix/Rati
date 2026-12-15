/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.InfraLI

/-!
# Constructive `ℚ`-Exact Universal Prior, Ville's Inequality, & Infra-Solomonoff

This module develops a 100% `ℝ`-free, `log`-free, `√`-free theory of universal prediction over `ℚ`,
combining algorithmic probability (semimeasures, supermartingales, Ville's inequality, Solomonoff
dominance and finite-mistake convergence) with Kosoy's Infra-Bayesianism
(`Rati.Cartesian.InfraBayesian`):

## Architecture & Main Results

1. **§1 Constructive `ℚ`-Exact Semimeasures, Supermartingales, & Ville's Inequality**:
   * `BitStr := List Bool`, computable length-`n` prefix set `bitStrs n : Finset BitStr`
     (`card_bitStrs : (bitStrs n).card = 2 ^ n`, `sum_bitStrs_succ`).
   * `Semimeasure` (`0 ≤ prob s`, `prob [] ≤ 1`,
     `prob (s ++ [false]) + prob (s ++ [true]) ≤ prob s`) and `Semimeasure.IsProbMeasure` (`=`).
   * `Supermartingale μ`: nonnegative `val : BitStr → ℚ` satisfying the division-free inequality
     `μ(s0) * val(s0) + μ(s1) * val(s1) ≤ μ(s) * val(s)`.
   * Stopping-time construction `Supermartingale.stop M C hC` and **`ville_inequality_rat`**:
     for EVERY `C > 0` and EVERY horizon `n : ℕ`, the total `μ`-measure of length-`n` strings whose
     running maximum reaches `C` is at most `μ.prob [] * M.val [] / C ≤ M.val [] / C`!
   * Likelihood-ratio supermartingale `likelihoodRatioSM`: `M / P` is a `P`-supermartingale for
     any semimeasure `M` and semimeasure `P`, yielding `ville_likelihood_ratio_bound`.

2. **§2 Computable Universal Mixture Semimeasures & `ℝ`-Free Solomonoff Convergence**:
   * `univMixFin P w`: exact finite-pool universal mixture `∑ i, w i * P i` with exact ratio
     dominance **`univMixFin_dominates`**.
   * `univMixN P N`: computable truncated countable universal mixture with dyadic weights
     `dyadicWeight k = (1 / 2) ^ (k + 1)` and exact dominance **`univMixN_dominates`**.
   * **Zero-Log, Zero-`√` `χ²`-Potential Solomonoff Convergence**:
     - Potential `chiSqPot P M n := ∑ s ∈ bitStrs n, P(s)^2 / M(s)` satisfies
       `1 ≤ chiSqPot P M 0` and `chiSqPot P M n ≤ 1 / w` for all `n`.
     - Exact per-step lower bound `chiSqPot_step_ge` + weighted Cauchy–Schwarz
       `weighted_cauchy_schwarz` prove **`solomonoff_l1_sq_sum_bound_rat`**:
       `∑ n ∈ Finset.range T, (expectedL1Err P M n true) ^ 2 ≤ 1 / w - 1`
       for EVERY horizon `T` (completely independent of `T`, ZERO `ℝ`, ZERO `log`, ZERO `√`!),
       and `≤ (1 / 2) * (1 / w - 1)` when `M.IsProbMeasure` (`solomonoff_prob_l1_sq_sum_bound_rat`)!
     - **`solomonoff_univMixN_l1_sq_sum_bound_rat`**: for every true measure `P k` (`k < N`),
       `∑_{n < T} (E_{P k}[|p_n - q_n|]) ^ 2 ≤ 2 ^ (k + 1) - 1`!
     - **`solomonoff_mistake_count_bound_rat`**: for any `ε > 0`, the number of rounds `n < T`
       where expected `L1` error is `≥ ε` is at most `(1 / w - 1) / ε ^ 2` — uniformly in `T`!

3. **§3 Universal Infra-Bayesian Prior (`InfraSolomonoff`)**:
   * `infraUnivPrior Θ w hw0 : InfraDist E`: weighted Minkowski-sum Bayesian mixture of finite
     `InfraDist E` hypotheses with exact lower/upper expectation identities
     **`infraUnivPrior_eval_eq`** (`= ∑ i, w i * (Θ i).eval f`) and
     **`infraUnivPrior_upperEval_eq`**.
   * **`infraUnivPrior_dominates`**: universal infra-dominance
     `w i * (Θ i).eval f ≤ (infraUnivPrior Θ w hw0).eval f` for every hypothesis `i` and
     nonnegative utility `f` (under `0 ≤ b`).
   * `infraKnightianEnvelope Θ : InfraDist E`: Knightian union envelope capturing every hypothesis
     (`infraKnightianEnvelope_bounds`), nesting `infraUnivPrior` when `∑ w = 1`
     (`infraUnivPrior_nested_in_envelope`), and bridging to `BidAskMarket` Logical Induction
     (`infraUnivPrior_toBidAskMarket_isBidAskLI`).
   * `infraUnivPriorN Θ N`: truncated countable universal infra-prior with dyadic dominance
     `infraUnivPriorN_dominates`.

4. **§4 Kernel-Verified Concrete Rational Benchmarks**:
   * Concrete fair coin, biased `3/4`-coin, and `50/50` mixture semimeasure with kernel-verified
     Ville's inequality, `χ²`-potential Solomonoff bound, and `infraUnivPrior` evaluation on
     `CoinWorld`.
-/

namespace Rati.LogicalInduction.UniversalPrior

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction
  Rati.LogicalInduction.Imprecise Rati.LogicalInduction.InfraLI

/-! ## §1 Constructive `ℚ`-Exact Semimeasures, Supermartingales, & Ville's Inequality -/

section SemimeasuresAndVille

/-- Finite binary prefix strings (`List Bool`). -/
abbrev BitStr := List Bool

/-- Computable finite set of all binary strings of exact length `n`. -/
def bitStrs : ℕ → Finset BitStr
  | 0 => {[]}
  | n + 1 => (bitStrs n).biUnion fun s => {s ++ [false], s ++ [true]}

theorem mem_bitStrs_iff (n : ℕ) (s : BitStr) : s ∈ bitStrs n ↔ s.length = n := by
  induction n generalizing s with
  | zero =>
    simp [bitStrs]
  | succ n ih =>
    unfold bitStrs
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, hmem⟩
      have hlen : t.length = n := (ih t).mp ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp [hlen]
    · intro hlen
      have hne : s ≠ [] := by
        intro h; subst h; simp at hlen
      refine ⟨s.dropLast, (ih s.dropLast).mpr ?_, ?_⟩
      · simp [hlen]
      · have happ := List.dropLast_append_getLast hne
        simp only [Finset.mem_insert, Finset.mem_singleton]
        cases hlast : s.getLast hne
        · left; rw [← hlast]; exact happ.symm
        · right; rw [← hlast]; exact happ.symm

/-- Exact binary-tree recursion identity for sums over `bitStrs (n + 1)`. -/
theorem sum_bitStrs_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : BitStr → M) :
    ∑ s ∈ bitStrs (n + 1), f s =
      ∑ s ∈ bitStrs n, (f (s ++ [false]) + f (s ++ [true])) := by
  conv_lhs => unfold bitStrs
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair]
    intro h
    have h1 := List.append_cancel_left h
    simp at h1
  · intro s₁ _ s₂ _ hne
    change Disjoint {s₁ ++ [false], s₁ ++ [true]} {s₂ ++ [false], s₂ ++ [true]}
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
      exact hne (List.append_inj_left' h (by simp))

theorem card_bitStrs (n : ℕ) : (bitStrs n).card = 2 ^ n := by
  induction n with
  | zero => simp [bitStrs]
  | succ n ih =>
    rw [Finset.card_eq_sum_ones, sum_bitStrs_succ]
    simp only [Finset.sum_const, smul_eq_mul, ih, pow_succ]

/-- A `ℚ`-valued **semimeasure** on binary strings: nonnegative, total root mass `≤ 1`, and
superadditive under one-bit extensions `μ(s0) + μ(s1) ≤ μ(s)`. -/
structure Semimeasure where
  prob : BitStr → ℚ
  nonneg : ∀ s, 0 ≤ prob s
  empty_le_one : prob [] ≤ 1
  superadd : ∀ s, prob (s ++ [false]) + prob (s ++ [true]) ≤ prob s

namespace Semimeasure

/-- A semimeasure is a **probability measure** if `prob [] = 1` and
`prob (s ++ [false]) + prob (s ++ [true]) = prob s`. -/
def IsProbMeasure (μ : Semimeasure) : Prop :=
  μ.prob [] = 1 ∧ ∀ s, μ.prob (s ++ [false]) + μ.prob (s ++ [true]) = μ.prob s

theorem prob_append_le (μ : Semimeasure) (s : BitStr) (b : Bool) :
    μ.prob (s ++ [b]) ≤ μ.prob s := by
  have hsup := μ.superadd s
  cases b
  · linarith [μ.nonneg (s ++ [true])]
  · linarith [μ.nonneg (s ++ [false])]

theorem prob_eq_zero_append (μ : Semimeasure) {s : BitStr} (hs : μ.prob s = 0) (b : Bool) :
    μ.prob (s ++ [b]) = 0 := by
  have hle := μ.prob_append_le s b
  have hnn := μ.nonneg (s ++ [b])
  linarith

/-- Total mass of a semimeasure at depth `n` is `≤ μ.prob [] ≤ 1`. -/
theorem sum_bitStrs_le (μ : Semimeasure) (n : ℕ) :
    ∑ s ∈ bitStrs n, μ.prob s ≤ μ.prob [] := by
  induction n with
  | zero => simp [bitStrs]
  | succ n ih =>
    rw [sum_bitStrs_succ]
    exact le_trans (Finset.sum_le_sum fun s _ => μ.superadd s) ih

theorem sum_bitStrs_le_one (μ : Semimeasure) (n : ℕ) :
    ∑ s ∈ bitStrs n, μ.prob s ≤ 1 :=
  le_trans (μ.sum_bitStrs_le n) μ.empty_le_one

theorem sum_bitStrs_eq_one {μ : Semimeasure} (hμ : μ.IsProbMeasure) (n : ℕ) :
    ∑ s ∈ bitStrs n, μ.prob s = 1 := by
  induction n with
  | zero => simp [bitStrs, hμ.1]
  | succ n ih =>
    rw [sum_bitStrs_succ]
    calc ∑ s ∈ bitStrs n, (μ.prob (s ++ [false]) + μ.prob (s ++ [true]))
        = ∑ s ∈ bitStrs n, μ.prob s := Finset.sum_congr rfl fun s _ => hμ.2 s
      _ = 1 := ih

/-- Conditional predictive probability `μ(s · b | s) = μ(s ++ [b]) / μ(s)`
(defined as `0` if `μ(s) = 0`). -/
def condProb (μ : Semimeasure) (s : BitStr) (b : Bool) : ℚ :=
  if μ.prob s = 0 then 0 else μ.prob (s ++ [b]) / μ.prob s

theorem condProb_nonneg (μ : Semimeasure) (s : BitStr) (b : Bool) :
    0 ≤ μ.condProb s b := by
  unfold condProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (μ.nonneg _) (μ.nonneg _)

theorem condProb_sum_le_one (μ : Semimeasure) (s : BitStr) :
    μ.condProb s false + μ.condProb s true ≤ 1 := by
  unfold condProb
  split_ifs with hs
  · norm_num
  · have hpos : 0 < μ.prob s := lt_of_le_of_ne (μ.nonneg s) (Ne.symm hs)
    rw [← add_div, div_le_one hpos]
    exact μ.superadd s

theorem condProb_sum_eq_one {μ : Semimeasure} (hμ : μ.IsProbMeasure)
    {s : BitStr} (hs : μ.prob s ≠ 0) :
    μ.condProb s false + μ.condProb s true = 1 := by
  unfold condProb
  simp only [hs, ↓reduceIte]
  rw [← add_div, hμ.2 s]
  exact div_self hs

end Semimeasure

/-- A nonnegative `ℚ`-valued **`μ`-supermartingale** on binary strings, formulated without
division so zero-probability prefixes are handled automatically:
`μ(s0) * M(s0) + μ(s1) * M(s1) ≤ μ(s) * M(s)`. -/
structure Supermartingale (μ : Semimeasure) where
  val : BitStr → ℚ
  nonneg : ∀ s, 0 ≤ val s
  supermart : ∀ s,
    μ.prob (s ++ [false]) * val (s ++ [false]) +
      μ.prob (s ++ [true]) * val (s ++ [true]) ≤ μ.prob s * val s

/-- Predicate stating that `M` reaches threshold `C` on some prefix `s.take k` (`k ≤ s.length`). -/
def hasCrossed (M : BitStr → ℚ) (C : ℚ) (s : BitStr) : Prop :=
  ∃ k ∈ Finset.range (s.length + 1), C ≤ M (s.take k)

instance (M : BitStr → ℚ) (C : ℚ) : DecidablePred (hasCrossed M C) :=
  fun s => inferInstanceAs (Decidable (∃ k ∈ Finset.range (s.length + 1), C ≤ M (s.take k)))

theorem hasCrossed_append_singleton (M : BitStr → ℚ) (C : ℚ) (s : BitStr) (b : Bool) :
    hasCrossed M C (s ++ [b]) ↔ hasCrossed M C s ∨ C ≤ M (s ++ [b]) := by
  unfold hasCrossed
  simp only [List.length_append, List.length_singleton]
  constructor
  · rintro ⟨k, hk, hle⟩
    rw [Finset.mem_range] at hk
    by_cases hks : k ≤ s.length
    · left
      refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      rwa [List.take_append_of_le_length hks] at hle
    · right
      have hk_eq : k = s.length + 1 := by omega
      subst hk_eq
      rwa [List.take_of_length_le (by simp)] at hle
  · rintro (⟨k, hk, hle⟩ | hle)
    · rw [Finset.mem_range] at hk
      refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      rwa [List.take_append_of_le_length (by omega)]
    · refine ⟨s.length + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rwa [List.take_of_length_le (by simp)]

namespace Supermartingale

/-- Expected value of a supermartingale at depth `n` never exceeds `μ([]) * M([])`. -/
theorem expect_le {μ : Semimeasure} (M : Supermartingale μ) (n : ℕ) :
    ∑ s ∈ bitStrs n, μ.prob s * M.val s ≤ μ.prob [] * M.val [] := by
  induction n with
  | zero => simp [bitStrs]
  | succ n ih =>
    rw [sum_bitStrs_succ]
    exact le_trans (Finset.sum_le_sum fun s _ => M.supermart s) ih

/-- **Stopped Supermartingale** at threshold `C ≥ 0`: freezes at `C` once `hasCrossed M C`. -/
def stop {μ : Semimeasure} (M : Supermartingale μ) (C : ℚ) (hC : 0 ≤ C) :
    Supermartingale μ where
  val s := if hasCrossed M.val C s then C else M.val s
  nonneg s := by
    split_ifs
    · exact hC
    · exact M.nonneg s
  supermart s := by
    by_cases hs : hasCrossed M.val C s
    · have hf : hasCrossed M.val C (s ++ [false]) :=
        (hasCrossed_append_singleton M.val C s false).mpr (Or.inl hs)
      have ht : hasCrossed M.val C (s ++ [true]) :=
        (hasCrossed_append_singleton M.val C s true).mpr (Or.inl hs)
      simp only [hs, hf, ht, ↓reduceIte]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (μ.superadd s) hC
    · simp only [hs, ↓reduceIte]
      have hle_b : ∀ b : Bool,
          (if hasCrossed M.val C (s ++ [b]) then C else M.val (s ++ [b])) ≤
            M.val (s ++ [b]) := fun b => by
        split_ifs with hb
        · rcases (hasCrossed_append_singleton M.val C s b).mp hb with hprev | hnow
          · exact absurd hprev hs
          · exact hnow
        · exact le_rfl
      calc μ.prob (s ++ [false]) *
              (if hasCrossed M.val C (s ++ [false]) then C else M.val (s ++ [false])) +
            μ.prob (s ++ [true]) *
              (if hasCrossed M.val C (s ++ [true]) then C else M.val (s ++ [true]))
          ≤ μ.prob (s ++ [false]) * M.val (s ++ [false]) +
            μ.prob (s ++ [true]) * M.val (s ++ [true]) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hle_b false) (μ.nonneg _))
              (mul_le_mul_of_nonneg_left (hle_b true) (μ.nonneg _))
        _ ≤ μ.prob s * M.val s := M.supermart s

end Supermartingale

/-- **FLAGSHIP `ℚ`-EXACT VILLE'S INEQUALITY (`ville_inequality_rat`)**:
For ANY semimeasure `μ`, ANY nonnegative `μ`-supermartingale `M`, ANY threshold `C > 0`, and ANY
prefix length `n : ℕ`, the total `μ`-measure of length-`n` strings reaching `C` on some prefix
is at most `μ([]) * M([]) / C`! -/
theorem ville_inequality_rat {μ : Semimeasure} (M : Supermartingale μ)
    {C : ℚ} (hC : 0 < C) (n : ℕ) :
    ∑ s ∈ (bitStrs n).filter (hasCrossed M.val C), μ.prob s ≤ μ.prob [] * M.val [] / C := by
  let S := M.stop C hC.le
  have hS0 : S.val [] ≤ M.val [] := by
    dsimp only [S, Supermartingale.stop]
    split_ifs with h0
    · rcases h0 with ⟨k, hk, hle⟩
      simp only [List.length_nil, Nat.zero_add, Finset.mem_range, Nat.lt_one_iff] at hk
      subst hk
      simpa using hle
    · exact le_rfl
  have hexp : ∑ s ∈ bitStrs n, μ.prob s * S.val s ≤ μ.prob [] * M.val [] :=
    le_trans (S.expect_le n) (mul_le_mul_of_nonneg_left hS0 (μ.nonneg []))
  have hfilter_le :
      (∑ s ∈ (bitStrs n).filter (hasCrossed M.val C), μ.prob s) * C ≤
        ∑ s ∈ bitStrs n, μ.prob s * S.val s := by
    rw [Finset.sum_mul]
    calc ∑ s ∈ (bitStrs n).filter (hasCrossed M.val C), μ.prob s * C
        = ∑ s ∈ (bitStrs n).filter (hasCrossed M.val C), μ.prob s * S.val s := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hc : hasCrossed M.val C s := (Finset.mem_filter.mp hs).2
          simp [S, Supermartingale.stop, hc]
      _ ≤ ∑ s ∈ bitStrs n, μ.prob s * S.val s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun s _ _ => mul_nonneg (μ.nonneg s) (S.nonneg s)
  rw [le_div_iff₀ hC]
  exact le_trans hfilter_le hexp

/-- Corollary: `∑_{crossed} μ(s) ≤ M([]) / C` since `μ([]) ≤ 1`. -/
theorem ville_inequality_rat_le {μ : Semimeasure} (M : Supermartingale μ)
    {C : ℚ} (hC : 0 < C) (n : ℕ) :
    ∑ s ∈ (bitStrs n).filter (hasCrossed M.val C), μ.prob s ≤ M.val [] / C := by
  have h1 := ville_inequality_rat M hC n
  have h2 : μ.prob [] * M.val [] ≤ M.val [] := by
    have := mul_le_mul_of_nonneg_right μ.empty_le_one (M.nonneg [])
    linarith
  exact le_trans h1 (div_le_div_of_nonneg_right h2 hC.le)

/-- **Likelihood-Ratio Supermartingale**: for ANY two semimeasures `P` and `M`, the ratio
`L(s) = M(s) / P(s)` (defined as `0` where `P(s) = 0`) is a `P`-supermartingale! -/
def likelihoodRatioSM (P M : Semimeasure) : Supermartingale P where
  val s := if P.prob s = 0 then 0 else M.prob s / P.prob s
  nonneg s := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (M.nonneg s) (P.nonneg s)
  supermart s := by
    have hterm : ∀ t, P.prob t * (if P.prob t = 0 then 0 else M.prob t / P.prob t) ≤ M.prob t := by
      intro t
      split_ifs with ht
      · simp [ht, M.nonneg t]
      · rw [mul_div_cancel₀ _ ht]
    by_cases hs : P.prob s = 0
    · have hf : P.prob (s ++ [false]) = 0 := P.prob_eq_zero_append hs false
      have ht : P.prob (s ++ [true]) = 0 := P.prob_eq_zero_append hs true
      simp [hs, hf, ht]
    · simp only [hs, ↓reduceIte, mul_div_cancel₀ _ hs]
      exact le_trans (add_le_add (hterm _) (hterm _)) (M.superadd s)

/-- **Ville Likelihood-Ratio Bound**: under ANY semimeasure `P`, another semimeasure `M` can exceed
`C * P` at some prefix of length `≤ n` on strings of total `P`-measure at most `1 / C`! -/
theorem ville_likelihood_ratio_bound (P M : Semimeasure) {C : ℚ} (hC : 0 < C) (n : ℕ) :
    ∑ s ∈ (bitStrs n).filter (hasCrossed (likelihoodRatioSM P M).val C), P.prob s ≤ 1 / C := by
  have hv := ville_inequality_rat (likelihoodRatioSM P M) hC n
  have h0 : P.prob [] * (likelihoodRatioSM P M).val [] ≤ 1 := by
    dsimp only [likelihoodRatioSM]
    split_ifs with h
    · simp [h]
    · rw [mul_div_cancel₀ _ h]
      exact M.empty_le_one
  exact le_trans hv (div_le_div_of_nonneg_right h0 hC.le)

end SemimeasuresAndVille

/-! ## §2 Computable Universal Mixture Semimeasures & `ℝ`-Free Solomonoff Convergence -/

section UniversalMixtureAndSolomonoff

/-- Exact finite-pool universal mixture semimeasure `M(s) = ∑ i, w i * P i s`. -/
def univMixFin {ι : Type*} [Fintype ι] (P : ι → Semimeasure) (w : ι → ℚ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i ≤ 1) : Semimeasure where
  prob s := ∑ i : ι, w i * (P i).prob s
  nonneg s := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((P i).nonneg s)
  empty_le_one := by
    calc ∑ i : ι, w i * (P i).prob []
        ≤ ∑ i : ι, w i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P i).empty_le_one (hw0 i)
      _ = ∑ i : ι, w i := by simp
      _ ≤ 1 := hw1
  superadd s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((P i).superadd s) (hw0 i)

/-- **Exact Ratio Dominance for Finite Universal Mixtures (`univMixFin_dominates`)**:
`w i * (P i).prob s ≤ (univMixFin P w hw0 hw1).prob s` for every hypothesis `i` and prefix `s`! -/
theorem univMixFin_dominates {ι : Type*} [Fintype ι] (P : ι → Semimeasure) (w : ι → ℚ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i ≤ 1) (i : ι) (s : BitStr) :
    w i * (P i).prob s ≤ (univMixFin P w hw0 hw1).prob s :=
  Finset.single_le_sum
    (f := fun j => w j * (P j).prob s)
    (fun j _ => mul_nonneg (hw0 j) ((P j).nonneg s))
    (Finset.mem_univ i)

theorem univMixFin_isProbMeasure {ι : Type*} [Fintype ι] (P : ι → Semimeasure)
    (hP : ∀ i, (P i).IsProbMeasure) (w : ι → ℚ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) :
    (univMixFin P w hw0 hw1.le).IsProbMeasure := by
  constructor
  · change ∑ i : ι, w i * (P i).prob [] = 1
    simp_rw [fun i => (hP i).1, mul_one]
    exact hw1
  · intro s
    change (∑ i : ι, w i * (P i).prob (s ++ [false])) +
        (∑ i : ι, w i * (P i).prob (s ++ [true])) = ∑ i : ι, w i * (P i).prob s
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, (hP i).2 s]

/-- Computable dyadic prior weight `w_k = (1 / 2) ^ (k + 1)`. -/
def dyadicWeight (k : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ (k + 1)

theorem dyadicWeight_pos (k : ℕ) : 0 < dyadicWeight k := by
  unfold dyadicWeight; positivity

theorem sum_dyadicWeight_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, dyadicWeight k ≤ 1 := by
  cases N with
  | zero => simp
  | succ M =>
    unfold dyadicWeight
    rw [sum_half_pow_succ M]
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (M + 1) := by positivity
    linarith

/-- **Truncated Computable Countable Universal Mixture (`univMixN`)**:
`M_N(s) = ∑_{k < N} (1 / 2)^(k + 1) * P_k(s)`. -/
def univMixN (P : ℕ → Semimeasure) (N : ℕ) : Semimeasure where
  prob s := ∑ k ∈ Finset.range N, dyadicWeight k * (P k).prob s
  nonneg s := Finset.sum_nonneg fun k _ => mul_nonneg (dyadicWeight_pos k).le ((P k).nonneg s)
  empty_le_one := by
    calc ∑ k ∈ Finset.range N, dyadicWeight k * (P k).prob []
        ≤ ∑ k ∈ Finset.range N, dyadicWeight k * 1 :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (P k).empty_le_one (dyadicWeight_pos k).le
      _ = ∑ k ∈ Finset.range N, dyadicWeight k := by simp
      _ ≤ 1 := sum_dyadicWeight_le_one N
  superadd s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((P k).superadd s) (dyadicWeight_pos k).le

/-- **Exact Dyadic Dominance for `univMixN` (`univMixN_dominates`)**:
For every `k < N` and every finite prefix `s`, `(1 / 2)^(k + 1) * P_k(s) ≤ (univMixN P N)(s)`. -/
theorem univMixN_dominates (P : ℕ → Semimeasure) {N k : ℕ} (hk : k < N) (s : BitStr) :
    dyadicWeight k * (P k).prob s ≤ (univMixN P N).prob s :=
  Finset.single_le_sum
    (f := fun j => dyadicWeight j * (P j).prob s)
    (fun j _ => mul_nonneg (dyadicWeight_pos j).le ((P j).nonneg s))
    (Finset.mem_range.mpr hk)

theorem univMixN_mono (P : ℕ → Semimeasure) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (s : BitStr) :
    (univMixN P N₁).prob s ≤ (univMixN P N₂).prob s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
    fun k _ _ => mul_nonneg (dyadicWeight_pos k).le ((P k).nonneg s)

/-! ### `ℝ`-Free `χ²`-Potential & Log-Free Solomonoff Convergence -/

/-- Weighted Cauchy–Schwarz inequality over `ℚ` (zero `√`, zero double sums):
`(∑ u_s)^2 ≤ (∑ v_s) * (∑ u_s^2 / v_s)` whenever `v_s ≥ 0` and `v_s = 0 → u_s = 0`. -/
theorem weighted_cauchy_schwarz {α : Type*} (S : Finset α) (u v : α → ℚ)
    (hv : ∀ s ∈ S, 0 ≤ v s) (huv : ∀ s ∈ S, v s = 0 → u s = 0) :
    (∑ s ∈ S, u s) ^ 2 ≤
      (∑ s ∈ S, v s) * (∑ s ∈ S, if v s = 0 then 0 else u s ^ 2 / v s) := by
  set B := ∑ s ∈ S, u s
  set C := ∑ s ∈ S, v s
  set A := ∑ s ∈ S, if v s = 0 then 0 else u s ^ 2 / v s
  have hC_nn : 0 ≤ C := Finset.sum_nonneg hv
  by_cases hC0 : C = 0
  · have hv0 : ∀ s ∈ S, v s = 0 := (Finset.sum_eq_zero_iff_of_nonneg hv).mp hC0
    have hB0 : B = 0 := Finset.sum_eq_zero fun s hs => huv s hs (hv0 s hs)
    rw [hB0, hC0]; norm_num
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
    set t := B / C
    have hquad_nn : 0 ≤ ∑ s ∈ S, if v s = 0 then 0 else (u s - t * v s) ^ 2 / v s :=
      Finset.sum_nonneg fun s hs => by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (sq_nonneg _) (hv s hs)
    have hexpand :
        (∑ s ∈ S, if v s = 0 then 0 else (u s - t * v s) ^ 2 / v s) =
        A - 2 * t * B + t ^ 2 * C := by
      have hterm : ∀ s ∈ S,
          (if v s = 0 then 0 else (u s - t * v s) ^ 2 / v s) =
          (if v s = 0 then 0 else u s ^ 2 / v s) - 2 * t * u s + t ^ 2 * v s := by
        intro s hs
        by_cases hvs : v s = 0
        · simp [hvs, huv s hs hvs]
        · simp only [hvs, ↓reduceIte]
          field_simp [hvs]
          ring
      calc ∑ s ∈ S, (if v s = 0 then 0 else (u s - t * v s) ^ 2 / v s)
          = ∑ s ∈ S, ((if v s = 0 then 0 else u s ^ 2 / v s) - 2 * t * u s + t ^ 2 * v s) :=
            Finset.sum_congr rfl hterm
        _ = A - 2 * t * B + t ^ 2 * C := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
    have hsimp : A - 2 * t * B + t ^ 2 * C = A - B ^ 2 / C := by
      dsimp only [t]
      field_simp [hC0]
      ring
    have hle : B ^ 2 / C ≤ A := by linarith
    have hmul := (div_le_iff₀ hC_pos).mp hle
    linarith

/-- Per-string term `P(s)^2 / M(s)` of the `χ²`-divergence potential (or `0` when `M(s) = 0`). -/
def chiSqTerm (P M : Semimeasure) (s : BitStr) : ℚ :=
  if M.prob s = 0 then 0 else P.prob s ^ 2 / M.prob s

/-- **`χ²`-Divergence Potential** at depth `n`: `V_n = ∑_{|s| = n} P(s)^2 / M(s)`. -/
def chiSqPot (P M : Semimeasure) (n : ℕ) : ℚ :=
  ∑ s ∈ bitStrs n, chiSqTerm P M s

/-- Depth-`n` expected `L1` conditional-probability prediction error on bit `b` under true `P`:
`E_{P}[|P(s · b | s) - M(s · b | s)|]`. -/
def expectedL1Err (P M : Semimeasure) (n : ℕ) (b : Bool) : ℚ :=
  ∑ s ∈ bitStrs n, P.prob s * |P.condProb s b - M.condProb s b|

theorem chiSqPot_zero_ge_one {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w : ℚ} (hw : 0 < w) (hdom : ∀ s, w * P.prob s ≤ M.prob s) :
    1 ≤ chiSqPot P M 0 := by
  unfold chiSqPot chiSqTerm
  simp only [bitStrs, Finset.sum_singleton, hP.1, one_pow]
  have hM0_pos : 0 < M.prob [] := by
    have := hdom []
    rw [hP.1, mul_one] at this
    linarith
  simp only [ne_of_gt hM0_pos, ↓reduceIte]
  exact (one_le_div hM0_pos).mpr M.empty_le_one

theorem chiSqPot_le_inv {P M : Semimeasure} {w : ℚ} (hw : 0 < w)
    (hdom : ∀ s, w * P.prob s ≤ M.prob s) (n : ℕ) :
    chiSqPot P M n ≤ 1 / w := by
  unfold chiSqPot chiSqTerm
  calc ∑ s ∈ bitStrs n, (if M.prob s = 0 then 0 else P.prob s ^ 2 / M.prob s)
      ≤ ∑ s ∈ bitStrs n, P.prob s / w := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with hM0
        · exact div_nonneg (P.nonneg s) hw.le
        · have hMpos : 0 < M.prob s := lt_of_le_of_ne (M.nonneg s) (Ne.symm hM0)
          rw [div_le_div_iff₀ hMpos hw]
          have h1 := hdom s
          have hPnn := P.nonneg s
          nlinarith
    _ = (∑ s ∈ bitStrs n, P.prob s) / w := (Finset.sum_div _ _ _).symm
    _ ≤ 1 / w := div_le_div_of_nonneg_right (P.sum_bitStrs_le_one n) hw.le

/-- Elementary single-bit `χ²` lower bound handling `Mb = 0` cleanly with no division issues! -/
private theorem chiSq_bit_lower {Ps Ms Pb Mb : ℚ} (hMs : 0 < Ms) (hMb0 : 0 ≤ Mb)
    (hMb_le : Mb ≤ Ms) (hz : Mb = 0 → Pb = 0) :
    (Pb - Ps * (Mb / Ms)) ^ 2 / Ms ≤
      (if Mb = 0 then 0 else Pb ^ 2 / Mb) - 2 * Pb * (Ps / Ms) + Mb * (Ps / Ms) ^ 2 := by
  by_cases hMb : Mb = 0
  · have hPb : Pb = 0 := hz hMb
    simp [hMb, hPb]
  · have hMb_pos : 0 < Mb := lt_of_le_of_ne hMb0 (Ne.symm hMb)
    simp only [hMb, ↓reduceIte]
    have hid : Pb ^ 2 / Mb - 2 * Pb * (Ps / Ms) + Mb * (Ps / Ms) ^ 2 =
        (Pb - Ps * (Mb / Ms)) ^ 2 / Mb := by
      field_simp [hMb, ne_of_gt hMs]
      ring
    rw [hid]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hMb_pos hMb_le

/-- **Exact Single-Step `χ²`-Potential Telescoping Bound (`chiSqPot_step_ge`)**:
For ANY probability measure `P` and ANY semimeasure `M` dominating `P` with constant `w > 0`,
the `χ²`-potential increment `chiSqPot P M (n + 1) - chiSqPot P M n` dominates the sum of squared
expected `L1` errors for BOTH bits `false` and `true`! -/
theorem chiSqPot_step_ge {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w : ℚ} (hw : 0 < w) (hdom : ∀ s, w * P.prob s ≤ M.prob s) (n : ℕ) :
    expectedL1Err P M n false ^ 2 + expectedL1Err P M n true ^ 2 ≤
      chiSqPot P M (n + 1) - chiSqPot P M n := by
  have hzero : ∀ s, M.prob s = 0 → P.prob s = 0 := fun s hM0 => by
    have h1 := hdom s
    have hnn := P.nonneg s
    nlinarith
  -- Step 1: Per-string `χ²` increment lower bound
  have hlocal : ∀ s : BitStr,
      (if M.prob s = 0 then 0
       else P.prob s ^ 2 * (P.condProb s false - M.condProb s false) ^ 2 / M.prob s) +
      (if M.prob s = 0 then 0
       else P.prob s ^ 2 * (P.condProb s true - M.condProb s true) ^ 2 / M.prob s) ≤
      chiSqTerm P M (s ++ [false]) + chiSqTerm P M (s ++ [true]) - chiSqTerm P M s := by
    intro s
    by_cases hMs0 : M.prob s = 0
    · have hMf0 : M.prob (s ++ [false]) = 0 := M.prob_eq_zero_append hMs0 false
      have hMt0 : M.prob (s ++ [true]) = 0 := M.prob_eq_zero_append hMs0 true
      simp [hMs0, hMf0, hMt0, chiSqTerm]
    · have hMs_pos : 0 < M.prob s := lt_of_le_of_ne (M.nonneg s) (Ne.symm hMs0)
      simp only [hMs0, ↓reduceIte]
      have hbit : ∀ b : Bool,
          P.prob s ^ 2 * (P.condProb s b - M.condProb s b) ^ 2 / M.prob s =
            (P.prob (s ++ [b]) - P.prob s * (M.prob (s ++ [b]) / M.prob s)) ^ 2 / M.prob s := by
        intro b
        unfold Semimeasure.condProb
        simp only [hMs0, ↓reduceIte]
        by_cases hPs0 : P.prob s = 0
        · have hPb0 : P.prob (s ++ [b]) = 0 := P.prob_eq_zero_append hPs0 b
          simp [hPs0, hPb0]
        · simp only [hPs0, ↓reduceIte]
          congr 1
          have hlin : P.prob s * (P.prob (s ++ [b]) / P.prob s - M.prob (s ++ [b]) / M.prob s) =
              P.prob (s ++ [b]) - P.prob s * (M.prob (s ++ [b]) / M.prob s) := by
            field_simp [hPs0, hMs0]
          calc P.prob s ^ 2 * (P.prob (s ++ [b]) / P.prob s - M.prob (s ++ [b]) / M.prob s) ^ 2
              = (P.prob s * (P.prob (s ++ [b]) / P.prob s - M.prob (s ++ [b]) / M.prob s)) ^ 2 :=
                by ring
            _ = _ := by rw [hlin]
      rw [hbit false, hbit true]
      have hlf := chiSq_bit_lower (Ps := P.prob s) hMs_pos (M.nonneg _)
        (M.prob_append_le s false) (hzero (s ++ [false]))
      have hlt := chiSq_bit_lower (Ps := P.prob s) hMs_pos (M.nonneg _)
        (M.prob_append_le s true) (hzero (s ++ [true]))
      have hPsum : P.prob (s ++ [false]) + P.prob (s ++ [true]) = P.prob s := hP.2 s
      have hMsum : M.prob (s ++ [false]) + M.prob (s ++ [true]) ≤ M.prob s := M.superadd s
      have hdef_nn : 0 ≤ (M.prob s - M.prob (s ++ [false]) - M.prob (s ++ [true])) *
          (P.prob s / M.prob s) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hcomb :
          (chiSqTerm P M (s ++ [false]) - 2 * P.prob (s ++ [false]) * (P.prob s / M.prob s) +
              M.prob (s ++ [false]) * (P.prob s / M.prob s) ^ 2) +
          (chiSqTerm P M (s ++ [true]) - 2 * P.prob (s ++ [true]) * (P.prob s / M.prob s) +
              M.prob (s ++ [true]) * (P.prob s / M.prob s) ^ 2) +
          (M.prob s - M.prob (s ++ [false]) - M.prob (s ++ [true])) * (P.prob s / M.prob s) ^ 2 =
          chiSqTerm P M (s ++ [false]) + chiSqTerm P M (s ++ [true]) - chiSqTerm P M s := by
        unfold chiSqTerm
        simp only [hMs0, ↓reduceIte]
        have hPsum' : -2 * P.prob (s ++ [false]) * (P.prob s / M.prob s) -
            2 * P.prob (s ++ [true]) * (P.prob s / M.prob s) =
            -2 * P.prob s * (P.prob s / M.prob s) := by
          calc _ = -2 * (P.prob (s ++ [false]) + P.prob (s ++ [true])) * (P.prob s / M.prob s) :=
                  by ring
            _ = _ := by rw [hPsum]
        have hsq : -2 * P.prob s * (P.prob s / M.prob s) +
            M.prob s * (P.prob s / M.prob s) ^ 2 = -(P.prob s ^ 2 / M.prob s) := by
          field_simp [hMs0]
          ring
        linarith
      unfold chiSqTerm at hcomb ⊢
      linarith
  -- Step 2: Weighted Cauchy–Schwarz for each bit `b ∈ {false, true}`
  have hcs : ∀ b : Bool,
      expectedL1Err P M n b ^ 2 ≤
        ∑ s ∈ bitStrs n,
          if M.prob s = 0 then 0
          else P.prob s ^ 2 * (P.condProb s b - M.condProb s b) ^ 2 / M.prob s := by
    intro b
    have hraw := weighted_cauchy_schwarz (bitStrs n)
      (fun s => P.prob s * |P.condProb s b - M.condProb s b|)
      M.prob
      (fun s _ => M.nonneg s)
      (fun s _ hM0 => by simp [hzero s hM0])
    have hsq_eq :
        (∑ s ∈ bitStrs n,
          if M.prob s = 0 then 0
          else (P.prob s * |P.condProb s b - M.condProb s b|) ^ 2 / M.prob s) =
        ∑ s ∈ bitStrs n,
          if M.prob s = 0 then 0
          else P.prob s ^ 2 * (P.condProb s b - M.condProb s b) ^ 2 / M.prob s := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · rfl
      · rw [mul_pow, sq_abs]
    rw [hsq_eq] at hraw
    have hrhs_nn : 0 ≤ ∑ s ∈ bitStrs n,
        if M.prob s = 0 then 0
        else P.prob s ^ 2 * (P.condProb s b - M.condProb s b) ^ 2 / M.prob s :=
      Finset.sum_nonneg fun s _ => by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (M.nonneg s)
    calc expectedL1Err P M n b ^ 2
        ≤ (∑ s ∈ bitStrs n, M.prob s) *
            (∑ s ∈ bitStrs n,
              if M.prob s = 0 then 0
              else P.prob s ^ 2 * (P.condProb s b - M.condProb s b) ^ 2 / M.prob s) := hraw
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (M.sum_bitStrs_le_one n) hrhs_nn
      _ = _ := one_mul _
  -- Step 3: Combine via `sum_bitStrs_succ`
  calc expectedL1Err P M n false ^ 2 + expectedL1Err P M n true ^ 2
      ≤ (∑ s ∈ bitStrs n,
            if M.prob s = 0 then 0
            else P.prob s ^ 2 * (P.condProb s false - M.condProb s false) ^ 2 / M.prob s) +
        (∑ s ∈ bitStrs n,
            if M.prob s = 0 then 0
            else P.prob s ^ 2 * (P.condProb s true - M.condProb s true) ^ 2 / M.prob s) :=
        add_le_add (hcs false) (hcs true)
    _ = ∑ s ∈ bitStrs n,
          ((if M.prob s = 0 then 0
            else P.prob s ^ 2 * (P.condProb s false - M.condProb s false) ^ 2 / M.prob s) +
           (if M.prob s = 0 then 0
            else P.prob s ^ 2 * (P.condProb s true - M.condProb s true) ^ 2 / M.prob s)) :=
        (Finset.sum_add_distrib).symm
    _ ≤ ∑ s ∈ bitStrs n,
          (chiSqTerm P M (s ++ [false]) + chiSqTerm P M (s ++ [true]) - chiSqTerm P M s) :=
        Finset.sum_le_sum fun s _ => hlocal s
    _ = chiSqPot P M (n + 1) - chiSqPot P M n := by
        unfold chiSqPot
        rw [sum_bitStrs_succ, Finset.sum_sub_distrib]

/-- **FLAGSHIP `ℝ`-FREE SOLOMONOFF CONVERGENCE BOUND (`solomonoff_both_l1_sq_sum_bound_rat`)**:
For ANY true probability measure `P` and ANY semimeasure `M` dominating `P` with constant `w > 0`,
across EVERY horizon `T : ℕ` simultaneously:
`∑_{n < T} (E_P[|q_n(0) - p_n(0)|]^2 + E_P[|q_n(1) - p_n(1)|]^2) ≤ 1 / w - 1`! -/
theorem solomonoff_both_l1_sq_sum_bound_rat {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w : ℚ} (hw : 0 < w) (hdom : ∀ s, w * P.prob s ≤ M.prob s) (T : ℕ) :
    ∑ n ∈ Finset.range T, (expectedL1Err P M n false ^ 2 + expectedL1Err P M n true ^ 2) ≤
      1 / w - 1 := by
  have htele :
      ∑ n ∈ Finset.range T, (expectedL1Err P M n false ^ 2 + expectedL1Err P M n true ^ 2) ≤
        chiSqPot P M T - chiSqPot P M 0 := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hstep := chiSqPot_step_ge hP hw hdom T
      linarith
  have h0 := chiSqPot_zero_ge_one hP hw hdom
  have hT := chiSqPot_le_inv hw hdom T
  linarith

/-- **Single-Bit `ℝ`-Free Solomonoff Bound (`solomonoff_l1_sq_sum_bound_rat`)**:
`∑_{n < T} (E_P[|P(s·1 | s) - M(s·1 | s)|])^2 ≤ 1 / w - 1`, independent of `T`! -/
theorem solomonoff_l1_sq_sum_bound_rat {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w : ℚ} (hw : 0 < w) (hdom : ∀ s, w * P.prob s ≤ M.prob s) (T : ℕ) :
    ∑ n ∈ Finset.range T, expectedL1Err P M n true ^ 2 ≤ 1 / w - 1 := by
  have hboth := solomonoff_both_l1_sq_sum_bound_rat hP hw hdom T
  have hle : ∑ n ∈ Finset.range T, expectedL1Err P M n true ^ 2 ≤
      ∑ n ∈ Finset.range T, (expectedL1Err P M n false ^ 2 + expectedL1Err P M n true ^ 2) :=
    Finset.sum_le_sum fun n _ => by linarith [sq_nonneg (expectedL1Err P M n false)]
  exact le_trans hle hboth

/-- Sharper factor-`1/2` Solomonoff bound when the predictor `M` is itself a probability measure! -/
theorem solomonoff_prob_l1_sq_sum_bound_rat {P M : Semimeasure}
    (hP : P.IsProbMeasure) (hM : M.IsProbMeasure)
    {w : ℚ} (hw : 0 < w) (hdom : ∀ s, w * P.prob s ≤ M.prob s) (T : ℕ) :
    ∑ n ∈ Finset.range T, expectedL1Err P M n true ^ 2 ≤ (1 / 2 : ℚ) * (1 / w - 1) := by
  have heq : ∀ n, expectedL1Err P M n false = expectedL1Err P M n true := by
    intro n
    unfold expectedL1Err
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hPs : P.prob s = 0
    · simp [hPs]
    · have hMs : M.prob s ≠ 0 := by
        intro h0
        have h1 := hdom s
        have hnn := P.nonneg s
        have hpos : 0 < P.prob s := lt_of_le_of_ne hnn (Ne.symm hPs)
        nlinarith
      have hP1 := Semimeasure.condProb_sum_eq_one hP hPs
      have hM1 := Semimeasure.condProb_sum_eq_one hM hMs
      have hdiff : P.condProb s false - M.condProb s false =
          -(P.condProb s true - M.condProb s true) := by linarith
      rw [hdiff, abs_neg]
  have hboth := solomonoff_both_l1_sq_sum_bound_rat hP hw hdom T
  have hdouble :
      ∑ n ∈ Finset.range T, (expectedL1Err P M n false ^ 2 + expectedL1Err P M n true ^ 2) =
        2 * ∑ n ∈ Finset.range T, expectedL1Err P M n true ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [heq n]; ring
  linarith

/-- **Solomonoff Convergence for `univMixN`**:
For ANY countable sequence `P : ℕ → Semimeasure` and ANY true probability measure `P k` (`k < N`),
the computable universal mixture `univMixN P N` has cumulative squared expected `L1` error
`≤ 2 ^ (k + 1) - 1` across EVERY horizon `T`! -/
theorem solomonoff_univMixN_l1_sq_sum_bound_rat (P : ℕ → Semimeasure)
    {N k : ℕ} (hk : k < N) (hPk : (P k).IsProbMeasure) (T : ℕ) :
    ∑ n ∈ Finset.range T, expectedL1Err (P k) (univMixN P N) n true ^ 2 ≤
      (2 : ℚ) ^ (k + 1) - 1 := by
  have h := solomonoff_l1_sq_sum_bound_rat hPk (dyadicWeight_pos k)
    (fun s => univMixN_dominates P hk s) T
  have hinv : 1 / dyadicWeight k = (2 : ℚ) ^ (k + 1) := by
    unfold dyadicWeight
    field_simp
    rw [← mul_pow]
    norm_num
  rwa [hinv] at h

/-- **Finite-Mistake Solomonoff Bound over `ℚ` (`solomonoff_mistake_count_bound_rat`)**:
For ANY tolerance `ε > 0` and ANY horizon `T`, the number of rounds `n < T` on which the universal
predictor incurs expected `L1` error `≥ ε` is at most `(1 / w - 1) / ε ^ 2`, independent of `T`! -/
theorem solomonoff_mistake_count_bound_rat {P M : Semimeasure} (hP : P.IsProbMeasure)
    {w : ℚ} (hw : 0 < w) (hdom : ∀ s, w * P.prob s ≤ M.prob s)
    {ε : ℚ} (hε : 0 < ε) (T : ℕ) :
    (((Finset.range T).filter fun n => ε ≤ expectedL1Err P M n true).card : ℚ) ≤
      (1 / w - 1) / ε ^ 2 := by
  set bad := (Finset.range T).filter fun n => ε ≤ expectedL1Err P M n true
  have hcard : (bad.card : ℚ) * ε ^ 2 ≤ ∑ n ∈ Finset.range T, expectedL1Err P M n true ^ 2 := by
    calc (bad.card : ℚ) * ε ^ 2
        = ∑ _n ∈ bad, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, expectedL1Err P M n true ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hge : ε ≤ expectedL1Err P M n true := (Finset.mem_filter.mp hn).2
          nlinarith
      _ ≤ ∑ n ∈ Finset.range T, expectedL1Err P M n true ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _
  have hsum := solomonoff_l1_sq_sum_bound_rat hP hw hdom T
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  exact le_trans hcard hsum

end UniversalMixtureAndSolomonoff

/-! ## §3 Universal Infra-Bayesian Prior (`InfraSolomonoff`) -/

section InfraSolomonoff

variable {E : Type}

/-- **Universal Infra-Bayesian Mixture Prior (`infraUnivPrior`)**:
Weighted Minkowski sum `∑_i w_i • Θ_i` of a finite family of `InfraDist E` hypotheses with
nonnegative rational weights `w : ι → ℚ`. -/
def infraUnivPrior {ι : Type} [Fintype ι] [DecidableEq ι] (Θ : ι → InfraDist E)
    (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) : InfraDist E where
  Idx := (i : ι) → (Θ i).Idx
  idxFintype := inferInstance
  idxNonempty := ⟨fun i => Classical.arbitrary (Θ i).Idx⟩
  val choice :=
    { m := fun e => ∑ i : ι, w i * ((Θ i).val (choice i)).m e
      b := ∑ i : ι, w i * ((Θ i).val (choice i)).b
      m_nonneg := fun e =>
        Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (((Θ i).val (choice i)).m_nonneg e) }

theorem infraUnivPrior_val_eval [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Θ : ι → InfraDist E) (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i)
    (choice : (infraUnivPrior Θ w hw0).Idx) (f : E → ℚ) :
    ((infraUnivPrior Θ w hw0).val choice).eval f =
      ∑ i : ι, w i * ((Θ i).val (choice i)).eval f := by
  unfold infraUnivPrior AMeasure.eval
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => by ring

/-- **Exact Lower-Expectation Decomposition (`infraUnivPrior_eval_eq`)**:
The lower expectation of `infraUnivPrior Θ w` equals `∑ i, w i * (Θ i).eval f`! -/
theorem infraUnivPrior_eval_eq [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Θ : ι → InfraDist E) (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) (f : E → ℚ) :
    (infraUnivPrior Θ w hw0).eval f = ∑ i : ι, w i * (Θ i).eval f := by
  apply le_antisymm
  · have hex : ∀ i : ι, ∃ j : (Θ i).Idx, (Θ i).eval f = ((Θ i).val j).eval f :=
      fun i => (Θ i).eval_exists f
    choose choice hchoice using hex
    calc (infraUnivPrior Θ w hw0).eval f
        ≤ ((infraUnivPrior Θ w hw0).val choice).eval f :=
          (infraUnivPrior Θ w hw0).eval_le f choice
      _ = ∑ i : ι, w i * ((Θ i).val (choice i)).eval f :=
          infraUnivPrior_val_eval Θ w hw0 choice f
      _ = ∑ i : ι, w i * (Θ i).eval f :=
          Finset.sum_congr rfl fun i _ => by rw [← hchoice i]
  · rw [InfraDist.le_eval_iff]
    intro choice
    rw [infraUnivPrior_val_eval]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((Θ i).eval_le f (choice i)) (hw0 i)

/-- **Exact Upper-Expectation Decomposition (`infraUnivPrior_upperEval_eq`)**:
The upper expectation of `infraUnivPrior Θ w` equals `∑ i, w i * (Θ i).upperEval f`! -/
theorem infraUnivPrior_upperEval_eq [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Θ : ι → InfraDist E) (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) (f : E → ℚ) :
    (infraUnivPrior Θ w hw0).upperEval f = ∑ i : ι, w i * (Θ i).upperEval f := by
  apply le_antisymm
  · unfold InfraDist.upperEval
    rw [finMax_le_iff]
    intro choice
    rw [infraUnivPrior_val_eval]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_finMax (fun j => ((Θ i).val j).eval f) (choice i)) (hw0 i)
  · have hex : ∀ i : ι, ∃ j : (Θ i).Idx, (Θ i).upperEval f = ((Θ i).val j).eval f :=
      fun i => finMax_exists (fun j => ((Θ i).val j).eval f)
    choose choice hchoice using hex
    calc ∑ i : ι, w i * (Θ i).upperEval f
        = ∑ i : ι, w i * ((Θ i).val (choice i)).eval f :=
          Finset.sum_congr rfl fun i _ => by rw [← hchoice i]
      _ = ((infraUnivPrior Θ w hw0).val choice).eval f :=
          (infraUnivPrior_val_eval Θ w hw0 choice f).symm
      _ ≤ (infraUnivPrior Θ w hw0).upperEval f :=
          le_finMax (fun c => ((infraUnivPrior Θ w hw0).val c).eval f) choice

/-- **Universal Infra-Dominance (`infraUnivPrior_dominates`)**:
For EVERY hypothesis `i` and EVERY nonnegative utility `f : E → ℚ` (whenever all `sa`-measures have
`0 ≤ b`, in particular for all crisp `b = 0` credal sets), the universal infra-prior's lower
expectation dominates `w i * (Θ i).eval f`! -/
theorem infraUnivPrior_dominates [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Θ : ι → InfraDist E) (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i)
    (hb0 : ∀ i (j : (Θ i).Idx), 0 ≤ ((Θ i).val j).b)
    {f : E → ℚ} (hf0 : ∀ e, 0 ≤ f e) (i : ι) :
    w i * (Θ i).eval f ≤ (infraUnivPrior Θ w hw0).eval f := by
  rw [infraUnivPrior_eval_eq]
  refine Finset.single_le_sum (f := fun k => w k * (Θ k).eval f) (fun k _ => ?_) (Finset.mem_univ i)
  refine mul_nonneg (hw0 k) ?_
  rw [InfraDist.le_eval_iff]
  intro j
  unfold AMeasure.eval
  exact add_nonneg
    (Finset.sum_nonneg fun e _ => mul_nonneg (((Θ k).val j).m_nonneg e) (hf0 e))
    (hb0 k j)

/-- **Knightian Union Envelope (`infraKnightianEnvelope`)**:
Disjoint union of all `sa`-measures across a nonempty finite family `Θ : ι → InfraDist E`,
representing full Knightian ambiguity across all hypotheses. -/
def infraKnightianEnvelope {ι : Type} [Fintype ι] [Nonempty ι] (Θ : ι → InfraDist E) :
    InfraDist E where
  Idx := Σ i : ι, (Θ i).Idx
  idxFintype := inferInstance
  idxNonempty := ⟨⟨Classical.arbitrary ι, Classical.arbitrary (Θ (Classical.arbitrary ι)).Idx⟩⟩
  val p := (Θ p.1).val p.2

/-- Every component hypothesis `Θ i` sits inside `infraKnightianEnvelope Θ` (both lower and upper
expectations)! -/
theorem infraKnightianEnvelope_bounds [Fintype E] {ι : Type} [Fintype ι] [Nonempty ι]
    (Θ : ι → InfraDist E) (i : ι) (f : E → ℚ) :
    (infraKnightianEnvelope Θ).eval f ≤ (Θ i).eval f ∧
    (Θ i).upperEval f ≤ (infraKnightianEnvelope Θ).upperEval f := by
  constructor
  · rw [InfraDist.le_eval_iff]
    intro j
    exact (infraKnightianEnvelope Θ).eval_le f ⟨i, j⟩
  · unfold InfraDist.upperEval
    rw [finMax_le_iff]
    intro j
    have : Nonempty (Σ k : ι, (Θ k).Idx) := (infraKnightianEnvelope Θ).idxNonempty
    exact le_finMax (fun p : (infraKnightianEnvelope Θ).Idx =>
      ((infraKnightianEnvelope Θ).val p).eval f) ⟨i, j⟩

/-- When `∑ i, w i = 1`, the Bayesian mixture `infraUnivPrior Θ w` sits inside the Knightian
envelope `infraKnightianEnvelope Θ` on every utility function `f`! -/
theorem infraUnivPrior_within_envelope [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (Θ : ι → InfraDist E) (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (f : E → ℚ) :
    (infraKnightianEnvelope Θ).eval f ≤ (infraUnivPrior Θ w hw0).eval f ∧
    (infraUnivPrior Θ w hw0).upperEval f ≤ (infraKnightianEnvelope Θ).upperEval f := by
  rw [infraUnivPrior_eval_eq, infraUnivPrior_upperEval_eq]
  constructor
  · calc (infraKnightianEnvelope Θ).eval f
        = (∑ i : ι, w i) * (infraKnightianEnvelope Θ).eval f := by rw [hw1, one_mul]
      _ = ∑ i : ι, w i * (infraKnightianEnvelope Θ).eval f := Finset.sum_mul _ _ _
      _ ≤ ∑ i : ι, w i * (Θ i).eval f :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (infraKnightianEnvelope_bounds Θ i f).1 (hw0 i)
  · calc ∑ i : ι, w i * (Θ i).upperEval f
        ≤ ∑ i : ι, w i * (infraKnightianEnvelope Θ).upperEval f :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (infraKnightianEnvelope_bounds Θ i f).2 (hw0 i)
      _ = (∑ i : ι, w i) * (infraKnightianEnvelope Θ).upperEval f := (Finset.sum_mul _ _ _).symm
      _ = (infraKnightianEnvelope Θ).upperEval f := by rw [hw1, one_mul]

/-- Direct bridge to `InfraLI.Nested`: the Bid-Ask market of `infraUnivPrior` is nested inside
the Bid-Ask market of `infraKnightianEnvelope` (and is itself a Bid-Ask Logical Inductor)! -/
theorem infraUnivPrior_nested_in_envelope [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Φ : Type*} (Θ : ι → InfraDist E) (w : ι → ℚ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) (claimVal : E → Φ → ℚ) :
    Nested ((infraUnivPrior Θ w hw0).toBidAskMarket claimVal)
      ((infraKnightianEnvelope Θ).toBidAskMarket claimVal) := by
  intro _ φ
  exact infraUnivPrior_within_envelope Θ w hw0 hw1 (fun e => claimVal e φ)

theorem infraUnivPrior_toBidAskMarket_isBidAskLI [Fintype E] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Φ : Type*} (Θ : ι → InfraDist E) (w : ι → ℚ) (hw0 : ∀ i, 0 ≤ w i)
    (claimVal : E → Φ → ℚ) :
    IsBidAskLogicalInductor
      (WorldStream.const (Set.univ : Set (infraUnivPrior Θ w hw0).Idx))
      (fun choice φ => ((infraUnivPrior Θ w hw0).val choice).eval (fun e => claimVal e φ))
      Set.univ
      ((infraUnivPrior Θ w hw0).toBidAskMarket claimVal) :=
  (infraUnivPrior Θ w hw0).toBidAskMarket_isBidAskLI claimVal

/-- **Truncated Countable Universal Infra-Prior (`infraUnivPriorN`)**:
Dyadic mixture `∑_{k < N} (1/2)^(k+1) • Θ_k` over the first `N` infra-Bayesian hypotheses. -/
def infraUnivPriorN (Θ : ℕ → InfraDist E) (N : ℕ) : InfraDist E :=
  infraUnivPrior (fun k : Fin N => Θ k.val) (fun k : Fin N => dyadicWeight k.val)
    (fun k => (dyadicWeight_pos k.val).le)

/-- **Dyadic Dominance for `infraUnivPriorN`**:
`(1 / 2)^(k + 1) * (Θ k).eval f ≤ (infraUnivPriorN Θ N).eval f` for every `k < N`! -/
theorem infraUnivPriorN_dominates [Fintype E] (Θ : ℕ → InfraDist E) {N k : ℕ} (hk : k < N)
    (hb0 : ∀ i < N, ∀ j : (Θ i).Idx, 0 ≤ ((Θ i).val j).b)
    {f : E → ℚ} (hf0 : ∀ e, 0 ≤ f e) :
    dyadicWeight k * (Θ k).eval f ≤ (infraUnivPriorN Θ N).eval f :=
  infraUnivPrior_dominates (fun i : Fin N => Θ i.val) (fun i : Fin N => dyadicWeight i.val)
    (fun i => (dyadicWeight_pos i.val).le)
    (fun i j => hb0 i.val i.isLt j) hf0 ⟨k, hk⟩

end InfraSolomonoff

/-! ## §4 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- Fair Bernoulli(`1/2`) coin measure on binary strings. -/
def fairCoin : Semimeasure where
  prob s := (1 / 2 : ℚ) ^ s.length
  nonneg s := by positivity
  empty_le_one := by simp
  superadd s := by
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring_nf
    exact le_rfl

theorem fairCoin_isProbMeasure : fairCoin.IsProbMeasure := by
  refine ⟨by simp [fairCoin], fun s => ?_⟩
  simp only [fairCoin, List.length_append, List.length_singleton, pow_succ]
  ring

/-- Biased Bernoulli(`3/4` for `true`, `1/4` for `false`) coin measure on binary strings. -/
def biasedCoinProb : BitStr → ℚ
  | [] => 1
  | b :: bs => (if b then (3 / 4 : ℚ) else 1 / 4) * biasedCoinProb bs

theorem biasedCoinProb_nonneg (s : BitStr) : 0 ≤ biasedCoinProb s := by
  induction s with
  | nil => simp [biasedCoinProb]
  | cons b bs ih =>
    unfold biasedCoinProb
    exact mul_nonneg (by cases b <;> norm_num) ih

theorem biasedCoinProb_append (s : BitStr) (b : Bool) :
    biasedCoinProb (s ++ [b]) = biasedCoinProb s * (if b then (3 / 4 : ℚ) else 1 / 4) := by
  induction s with
  | nil => simp [biasedCoinProb]
  | cons a as ih =>
    simp only [List.cons_append, biasedCoinProb, ih]
    ring

def biasedCoin : Semimeasure where
  prob := biasedCoinProb
  nonneg := biasedCoinProb_nonneg
  empty_le_one := by simp [biasedCoinProb]
  superadd s := by
    rw [biasedCoinProb_append, biasedCoinProb_append]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring_nf
    exact le_rfl

theorem biasedCoin_isProbMeasure : biasedCoin.IsProbMeasure := by
  refine ⟨rfl, fun s => ?_⟩
  change biasedCoinProb (s ++ [false]) + biasedCoinProb (s ++ [true]) = biasedCoinProb s
  rw [biasedCoinProb_append, biasedCoinProb_append]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- `50/50` universal mixture of `fairCoin` and `biasedCoin`. -/
def coinMix : Semimeasure :=
  univMixFin (fun b : Bool => if b then biasedCoin else fairCoin) (fun _ => 1 / 2)
    (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)

/-- Kernel-verified Ville's inequality & exact `χ²`-potential Solomonoff convergence benchmark! -/
theorem bench_ville_and_solomonoff :
    (∑ s ∈ (bitStrs 2).filter (hasCrossed (likelihoodRatioSM fairCoin biasedCoin).val 2),
        fairCoin.prob s ≤ 1 / 2) ∧
    (∑ n ∈ Finset.range 3, expectedL1Err biasedCoin coinMix n true ^ 2 ≤ 1 / 2) ∧
    (expectedL1Err biasedCoin coinMix 0 true = 1 / 8) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ville_likelihood_ratio_bound fairCoin biasedCoin (C := 2) (by norm_num) 2
    simpa using h
  · have hMprob : coinMix.IsProbMeasure :=
      univMixFin_isProbMeasure _
        (fun b => by
          cases b
          · exact fairCoin_isProbMeasure
          · exact biasedCoin_isProbMeasure)
        (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
    have hdom : ∀ s, (1 / 2 : ℚ) * biasedCoin.prob s ≤ coinMix.prob s := fun s =>
      univMixFin_dominates (fun b : Bool => if b then biasedCoin else fairCoin)
        (fun _ => 1 / 2) (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num) true s
    have h := solomonoff_prob_l1_sq_sum_bound_rat biasedCoin_isProbMeasure hMprob
      (by norm_num) hdom 3
    norm_num at h
    exact h
  · unfold expectedL1Err bitStrs Semimeasure.condProb coinMix univMixFin
    simp only [Finset.sum_singleton, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      biasedCoin, fairCoin, biasedCoinProb, List.nil_append, List.length_nil,
      List.length_singleton]
    norm_num

/-- Kernel-verified `infraUnivPrior` benchmark on `CoinWorld`:
`50/50` mixture of `coinCredal` (`eval (betA 0) = 1/6`) and `dirac H₁` (`eval (betA 0) = 2/3`)
has exact lower expectation `5/12` and dominates `(1/2) * (1/6) = 1/12`! -/
theorem bench_infraUnivPrior_coinWorld :
    let Θ : Bool → InfraDist CoinWorld := fun b =>
      if b then coinCredal else InfraDist.singleton (AMeasure.dirac .H₁)
    let U := infraUnivPrior Θ (fun _ => 1 / 2) (fun _ => by norm_num)
    U.eval (betA 0) = 5 / 12 ∧ (1 / 2 : ℚ) * coinCredal.eval (betA 0) ≤ U.eval (betA 0) := by
  intro Θ U
  have heval : U.eval (betA 0) = 5 / 12 := by
    rw [infraUnivPrior_eval_eq, Fintype.sum_bool]
    dsimp only [Θ]
    simp only [↓reduceIte, Bool.false_eq_true, InfraDist.eval_singleton, AMeasure.eval_dirac, betA]
    rw [credal_bayes_reverses_preference.1]
    norm_num
  refine ⟨heval, ?_⟩
  rw [credal_bayes_reverses_preference.1, heval]
  norm_num

end Benchmarks

end Rati.LogicalInduction.UniversalPrior
