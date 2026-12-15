/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Rati.Math.FinExtrema
import Rati.LogicalInduction.CoTrainedLIA

/-!
# Multi-Claim Coupled Bid-Ask Co-Training & the `1 / m` Collapse Cliff

In `CoTrainedLIA.lean`, we proved that single-claim Bid-Ask minimax co-training
`worstArb L U b a + λ * (a - b)` exhibits a sharp phase transition at **`λ = 1/2`**:
- `0 < λ < 1/2` uniquely recovers the exact Walley envelope `(L, U)`;
- `λ > 1/2` collapses the spread to the exploitable sharp midpoint.

What happens when a single predictor outputs Bid-Ask quotes across `m + 1` **logically coupled**
claims `(φ_0, …, φ_m)` evaluated over a finite logical theory `W` (`eval : W → Fin (m + 1) → ℚ`)?

This module proves an exact scaling law — 100% `ℝ`-free over `ℚ` — showing **both** why naive
sum-of-spreads regularization suffers a **`1 / (m + 1)` catastrophic collapse cliff** AND how
scale-invariant average-spread regularization cures it completely for all `m` and all logical
theories `W`!

## Architecture & Main Results

1. **§1 Multi-Claim Logical Theories, Walley Envelopes, & Joint Trader Norms (`L₁` vs. `L∞`)**:
   * `walleyL`, `walleyU`, `jointBidAskProfit`, `worstArbL1` (`∑ |q_i| ≤ 1`), and `worstArbLinf`
     (`∀ i, |q_i| ≤ 1`).
   * **`worstArbL1_eq_sup`**, **`worstArbLinf_eq_sup`**, **`worstArbL1_le_worstArbLinf`**, and
     **`worstArbL1_eq_zero_iff` / `worstArbLinf_eq_zero_iff`**.

2. **§2 The `1 / m` Multi-Claim Collapse Cliff & Exact `L₁` / `L∞` Recovery Thresholds**:
   * **`coupled_L1_unique_walley_below_inv_2m`** & **`coupled_Linf_unique_walley_below_inv_2m`**:
     Under ANY finite logical theory `eval` on `m + 1` claims, `0 < λ < 1 / (2 * (m + 1))`
     guarantees that BOTH `coTrainL1` and `coTrainLinf` are **uniquely minimized at the exact
     coherent Walley envelope `(walleyL eval, walleyU eval)`**!
   * **`exclusive_partition_L1_collapse_above_inv_2m`** (**Tightness of `1 / (2 * (m + 1))`**):
     On the `(m + 1)`-way exclusive partition `oneHotEval`, whenever `λ > 1 / (2 * (m + 1))`, the
     sharp midpoint `(1/2, 1/2)` strictly beats the Walley envelope `(0, 1)` under `coTrainL1`!
   * **`exclusive_partition_Linf_collapse_above_inv_m`** (**The `1 / (m + 1)` Collapse Cliff!**):
     Even under **stronger `L∞` joint traders (`∀ i, |q_i| ≤ 1`)**, on the `(m + 1)`-way exclusive
     partition `oneHotEval`, for EVERY **`λ > 1 / (m + 1)`** (including the entire single-claim-safe
     band `1 / (m + 1) < λ < 1 / 2` for `m ≥ 2`!), the **absurd all-zero sharp predictor `(0, 0)`**
     strictly beats the exact Walley envelope `(0, 1)` (`1 < (m + 1) * λ`)!

3. **§3 Scale-Invariant Average-Spread Regularization & Automatic Logical Coherence**:
   * **`scaleInv_recovers_walley_all_m`**: Normalizing the spread penalty to the **average spread**
     `(λ / (m + 1)) * ∑ (a_i - b_i)` restores the universal **`0 < λ < 1/2`** unique Walley
     envelope recovery theorem for **EVERY `m : ℕ`** and **EVERY logical theory `eval`** under
     BOTH `L₁` and `L∞` trader norms!
   * **`coupled_walley_enforces_logical_coherence`**: The recovered Walley envelope automatically
     satisfies entailment monotonicity, negation conjugacy, modus-ponens lower bounds, and
     exclusive-partition normalization (`∑ L_i ≤ 1 ≤ ∑ U_i`).

4. **§4 Joint Dutch-Book Synergy Separation & Kernel-Verified Benchmarks**:
   * **`single_claim_no_guaranteed_profit_in_envelope`**: NO single-claim trader can earn strictly
     positive profit in every world once `(b_i, a_i)` lies inside `[walleyL i, walleyU i]`.
   * **`joint_dutchBook_beats_every_single_claim_trader`**: On the 3-claim Modus Ponens theory
     at `(4/5, 9/10, 3/10)` (every claim strictly inside `[0, 1]`), every single-claim trader
     loses or breaks even in some world, yet the joint Dutch-book `(-1, -1, +1)` earns
     `≥ +2/5 > 0` in **EVERY** world simultaneously!
   * **`bench_3way_partition_collapse_vs_scaleInv`**: Concrete 3-way exclusive partition at
     `λ = 2/5 < 1/2` verifying `coTrainLinf (0, 0) = 1 < 6/5 = coTrainLinf (0, 1)` (catastrophic
     collapse!) vs. `coTrainScaleInvLinf (0, 1) = 2/5 < 1 = coTrainScaleInvLinf (0, 0)` (exact
     recovery!).
-/

namespace Rati.LogicalInduction.CoupledCoTraining

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.CoTrainedLIA

/-! ## §1 Multi-Claim Logical Theories, Walley Envelopes, & Joint Trader Norms -/

section MultiClaimCore

variable {W : Type*} [Fintype W] [Nonempty W]

/-- Exact coherent Walley lower prevision of claim `i` over logical theory
`eval : W → Fin (m + 1) → ℚ`. -/
def walleyL {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (i : Fin (m + 1)) : ℚ :=
  finMin (fun w : W => eval w i)

/-- Exact coherent Walley upper prevision of claim `i` over logical theory
`eval : W → Fin (m + 1) → ℚ`. -/
def walleyU {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (i : Fin (m + 1)) : ℚ :=
  finMax (fun w : W => eval w i)

theorem walleyL_le_eval {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (w : W) (i : Fin (m + 1)) :
    walleyL eval i ≤ eval w i :=
  finMin_le (fun u : W => eval u i) w

theorem eval_le_walleyU {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (w : W) (i : Fin (m + 1)) :
    eval w i ≤ walleyU eval i :=
  le_finMax (fun u : W => eval u i) w

theorem walleyL_le_walleyU {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (i : Fin (m + 1)) :
    walleyL eval i ≤ walleyU eval i := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  exact le_trans (walleyL_le_eval eval w₀ i) (eval_le_walleyU eval w₀ i)

/-- Joint Bid-Ask profit of portfolio `q : Fin (m + 1) → ℚ` against multi-claim Bid-Ask quotes
`(b, a)` in world `w`. -/
def jointBidAskProfit {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    (b a : Fin (m + 1) → ℚ) (w : W) (q : Fin (m + 1) → ℚ) : ℚ :=
  ∑ i : Fin (m + 1), bidAskPayoff (b i) (a i) (eval w i) (q i)

/-- Per-claim worst-case `L₁`-budgeted arbitrage (`∑ |q_i| ≤ 1`): maximum single-claim violation
over all claims `i : Fin (m + 1)`. -/
def worstArbL1 {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) : ℚ :=
  finMax (fun i : Fin (m + 1) => worstArb (walleyL eval i) (walleyU eval i) (b i) (a i))

/-- Joint `L∞`-budgeted arbitrage (`∀ i, |q_i| ≤ 1`): worst-case world sum of per-claim positive
violations realized simultaneously in the SAME world `w : W`! -/
def worstArbLinf {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) : ℚ :=
  finMax (fun w : W =>
    ∑ i : Fin (m + 1), max (max (eval w i - a i) (b i - eval w i)) 0)

theorem worstArbL1_nonneg {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) :
    0 ≤ worstArbL1 eval b a :=
  le_trans (worstArb_nonneg _ _ _ _)
    (le_finMax (fun i : Fin (m + 1) =>
      worstArb (walleyL eval i) (walleyU eval i) (b i) (a i)) (0 : Fin (m + 1)))

theorem worstArbLinf_nonneg {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ) :
    0 ≤ worstArbLinf eval b a := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hsum : 0 ≤ ∑ i : Fin (m + 1), max (max (eval w₀ i - a i) (b i - eval w₀ i)) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  exact le_trans hsum (le_finMax (fun w : W =>
    ∑ i : Fin (m + 1), max (max (eval w i - a i) (b i - eval w i)) 0) w₀)

/-- Helper: single-claim `bidAskPayoff` is bounded by `|q| * max(max(x - a, b - x), 0)`. -/
theorem bidAskPayoff_le_abs_mul (b a x q : ℚ) :
    bidAskPayoff b a x q ≤ |q| * max (max (x - a) (b - x)) 0 := by
  unfold bidAskPayoff
  split_ifs with hq
  · rw [abs_of_nonneg hq]
    have h1 : x - a ≤ max (max (x - a) (b - x)) 0 :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left h1 hq
  · have hqneg : q < 0 := lt_of_not_ge hq
    have habs : |q| = -q := abs_of_neg hqneg
    rw [habs]
    have h1 : b - x ≤ max (max (x - a) (b - x)) 0 :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ -q)
    linarith

/-- **EXACT `L₁` SUPREMUM CHARACTERIZATION (`worstArbL1_eq_sup`)**:
For every `w : W` and every `L₁`-bounded portfolio `q` (`∑ |q_i| ≤ 1`),
`jointBidAskProfit eval b a w q ≤ worstArbL1 eval b a`, AND there exists an explicit `L₁`-bounded
portfolio `q*` and world `w*` attaining `worstArbL1 eval b a`! -/
theorem worstArbL1_eq_sup {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    (b a : Fin (m + 1) → ℚ) :
    (∀ (w : W) (q : Fin (m + 1) → ℚ), (∑ i : Fin (m + 1), |q i|) ≤ 1 →
      jointBidAskProfit eval b a w q ≤ worstArbL1 eval b a) ∧
    (∃ (w : W) (q : Fin (m + 1) → ℚ), (∑ i : Fin (m + 1), |q i|) ≤ 1 ∧
      jointBidAskProfit eval b a w q = worstArbL1 eval b a) := by
  constructor
  · intro w q hq1
    unfold jointBidAskProfit
    have hstep : ∀ i : Fin (m + 1),
        bidAskPayoff (b i) (a i) (eval w i) (q i) ≤ |q i| * worstArbL1 eval b a := by
      intro i
      have h1 := bidAskPayoff_le_abs_mul (b i) (a i) (eval w i) (q i)
      have h2 : max (max (eval w i - a i) (b i - eval w i)) 0 ≤
          worstArb (walleyL eval i) (walleyU eval i) (b i) (a i) := by
        unfold worstArb
        have hlo := walleyL_le_eval eval w i
        have hhi := eval_le_walleyU eval w i
        refine max_le (max_le ?_ ?_) (le_trans (le_max_right _ _) (le_max_left _ _))
        · exact le_trans (le_max_left _ _) (le_max_left _ _) |>.trans' (by linarith)
        · exact le_trans (le_max_left _ _) (le_max_right _ _) |>.trans' (by linarith)
      have h3 : worstArb (walleyL eval i) (walleyU eval i) (b i) (a i) ≤ worstArbL1 eval b a :=
        le_finMax (fun j : Fin (m + 1) =>
          worstArb (walleyL eval j) (walleyU eval j) (b j) (a j)) i
      exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 h3) (abs_nonneg _))
    calc ∑ i : Fin (m + 1), bidAskPayoff (b i) (a i) (eval w i) (q i)
        ≤ ∑ i : Fin (m + 1), |q i| * worstArbL1 eval b a := Finset.sum_le_sum fun i _ => hstep i
      _ = (∑ i : Fin (m + 1), |q i|) * worstArbL1 eval b a := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * worstArbL1 eval b a :=
          mul_le_mul_of_nonneg_right hq1 (worstArbL1_nonneg eval b a)
      _ = worstArbL1 eval b a := one_mul _
  · obtain ⟨i₀, hi₀⟩ := finMax_exists
      (fun i : Fin (m + 1) => worstArb (walleyL eval i) (walleyU eval i) (b i) (a i))
    obtain ⟨wU, hwU⟩ := finMax_exists (fun w : W => eval w i₀)
    obtain ⟨wL, hwL⟩ := finMin_exists (fun w : W => eval w i₀)
    have htop : worstArbL1 eval b a =
        max (max (walleyU eval i₀ - a i₀) 0) (max (b i₀ - walleyL eval i₀) 0) := hi₀
    by_cases hzero : worstArbL1 eval b a = 0
    · obtain ⟨w₀⟩ := ‹Nonempty W›
      refine ⟨w₀, fun _ => 0, by simp, ?_⟩
      simp [jointBidAskProfit, bidAskPayoff, hzero]
    · have hpos : 0 < worstArbL1 eval b a :=
        lt_of_le_of_ne (worstArbL1_nonneg eval b a) (Ne.symm hzero)
      by_cases hside : max (b i₀ - walleyL eval i₀) 0 ≤ max (walleyU eval i₀ - a i₀) 0
      · have heq : worstArbL1 eval b a = walleyU eval i₀ - a i₀ := by
          rw [htop, max_eq_left hside]
          have hpos' : 0 < max (walleyU eval i₀ - a i₀) 0 := by linarith [htop, max_eq_left hside]
          exact max_eq_left (by
            by_contra hlt; push Not at hlt
            rw [max_eq_right (le_of_lt hlt)] at hpos'; exact lt_irrefl 0 hpos')
        refine ⟨wU, fun i => if i = i₀ then 1 else 0, ?_, ?_⟩
        · have habs : ∀ x : Fin (m + 1), |(if x = i₀ then (1 : ℚ) else 0)| =
              if x = i₀ then 1 else 0 := fun x => by split_ifs <;> norm_num
          simp_rw [habs]
          rw [Finset.sum_ite_eq' Finset.univ i₀]; simp
        · unfold jointBidAskProfit
          have hterm : ∀ i : Fin (m + 1),
              bidAskPayoff (b i) (a i) (eval wU i) (if i = i₀ then 1 else 0) =
              if i = i₀ then eval wU i₀ - a i₀ else 0 := fun i => by
            split_ifs with h
            · subst h; simp [bidAskPayoff]
            · simp [bidAskPayoff]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ i₀]
          simp only [Finset.mem_univ, ↓reduceIte]
          change eval wU i₀ - a i₀ = worstArbL1 eval b a
          have hwU' : walleyU eval i₀ = eval wU i₀ := hwU
          linarith
      · have hside' : max (walleyU eval i₀ - a i₀) 0 ≤ max (b i₀ - walleyL eval i₀) 0 :=
          le_of_lt (lt_of_not_ge hside)
        have heq : worstArbL1 eval b a = b i₀ - walleyL eval i₀ := by
          rw [htop, max_eq_right hside']
          have hpos' : 0 < max (b i₀ - walleyL eval i₀) 0 := by linarith [htop, max_eq_right hside']
          exact max_eq_left (by
            by_contra hlt; push Not at hlt
            rw [max_eq_right (le_of_lt hlt)] at hpos'; exact lt_irrefl 0 hpos')
        refine ⟨wL, fun i => if i = i₀ then -1 else 0, ?_, ?_⟩
        · have habs : ∀ x : Fin (m + 1), |(if x = i₀ then (-1 : ℚ) else 0)| =
              if x = i₀ then 1 else 0 := fun x => by split_ifs <;> norm_num
          simp_rw [habs]
          rw [Finset.sum_ite_eq' Finset.univ i₀]; simp
        · unfold jointBidAskProfit
          have hterm : ∀ i : Fin (m + 1),
              bidAskPayoff (b i) (a i) (eval wL i) (if i = i₀ then -1 else 0) =
              if i = i₀ then b i₀ - eval wL i₀ else 0 := fun i => by
            split_ifs with h
            · subst h; simp [bidAskPayoff]
            · simp [bidAskPayoff]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ i₀]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hwL' : walleyL eval i₀ = eval wL i₀ := hwL
          linarith

/-- **EXACT `L∞` SUPREMUM CHARACTERIZATION (`worstArbLinf_eq_sup`)**:
For every `w : W` and every `L∞`-bounded portfolio `q` (`∀ i, |q_i| ≤ 1`),
`jointBidAskProfit eval b a w q ≤ worstArbLinf eval b a`, AND attained by an explicit `L∞`-bounded
joint portfolio `q*` and world `w*`! -/
theorem worstArbLinf_eq_sup {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    (b a : Fin (m + 1) → ℚ) (hba : ∀ i, b i ≤ a i) :
    (∀ (w : W) (q : Fin (m + 1) → ℚ), (∀ i, |q i| ≤ 1) →
      jointBidAskProfit eval b a w q ≤ worstArbLinf eval b a) ∧
    (∃ (w : W) (q : Fin (m + 1) → ℚ), (∀ i, |q i| ≤ 1) ∧
      jointBidAskProfit eval b a w q = worstArbLinf eval b a) := by
  constructor
  · intro w q hq
    unfold jointBidAskProfit
    have hsum : ∑ i : Fin (m + 1), bidAskPayoff (b i) (a i) (eval w i) (q i) ≤
        ∑ i : Fin (m + 1), max (max (eval w i - a i) (b i - eval w i)) 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc bidAskPayoff (b i) (a i) (eval w i) (q i)
          ≤ |q i| * max (max (eval w i - a i) (b i - eval w i)) 0 :=
            bidAskPayoff_le_abs_mul (b i) (a i) (eval w i) (q i)
        _ ≤ 1 * max (max (eval w i - a i) (b i - eval w i)) 0 :=
            mul_le_mul_of_nonneg_right (hq i) (le_max_right _ _)
        _ = max (max (eval w i - a i) (b i - eval w i)) 0 := one_mul _
    exact le_trans hsum (le_finMax (fun u : W =>
      ∑ i : Fin (m + 1), max (max (eval u i - a i) (b i - eval u i)) 0) w)
  · obtain ⟨w₀, hw₀⟩ := finMax_exists (fun w : W =>
      ∑ i : Fin (m + 1), max (max (eval w i - a i) (b i - eval w i)) 0)
    let q : Fin (m + 1) → ℚ := fun i =>
      if a i < eval w₀ i then 1 else if eval w₀ i < b i then -1 else 0
    refine ⟨w₀, q, fun i => by dsimp only [q]; split_ifs <;> norm_num, ?_⟩
    rw [show worstArbLinf eval b a = _ from hw₀]
    unfold jointBidAskProfit
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [q]
    have hle := hba i
    split_ifs with h1 h2
    · simp only [bidAskPayoff, show (0 : ℚ) ≤ 1 by norm_num, ↓reduceIte, one_mul]
      have hgt : b i - eval w₀ i ≤ eval w₀ i - a i := by linarith
      rw [max_eq_left hgt, max_eq_left (by linarith)]
    · simp only [bidAskPayoff, show ¬ ((0 : ℚ) ≤ -1) by norm_num, ↓reduceIte]
      have hgt : eval w₀ i - a i ≤ b i - eval w₀ i := by linarith
      rw [max_eq_right hgt, max_eq_left (by linarith)]; ring
    · simp only [bidAskPayoff, le_rfl, ↓reduceIte, zero_mul]
      have hle1 : eval w₀ i - a i ≤ 0 := by linarith
      have hle2 : b i - eval w₀ i ≤ 0 := by linarith
      rw [max_eq_right (max_le hle1 hle2)]

/-- `L∞` joint traders ALWAYS extract at least as much arbitrage as `L₁`-budgeted traders! -/
theorem worstArbL1_le_worstArbLinf {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    (b a : Fin (m + 1) → ℚ) (hba : ∀ i, b i ≤ a i) :
    worstArbL1 eval b a ≤ worstArbLinf eval b a := by
  obtain ⟨w, q, hq1, hqeq⟩ := (worstArbL1_eq_sup eval b a).2
  rw [← hqeq]
  refine (worstArbLinf_eq_sup eval b a hba).1 w q fun i => ?_
  have hle : |q i| ≤ ∑ j : Fin (m + 1), |q j| :=
    Finset.single_le_sum (f := fun j => |q j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact le_trans hle hq1

theorem worstArbL1_at_walley {m : ℕ} (eval : W → Fin (m + 1) → ℚ) :
    worstArbL1 eval (walleyL eval) (walleyU eval) = 0 := by
  unfold worstArbL1
  have hfn : (fun i : Fin (m + 1) =>
      worstArb (walleyL eval i) (walleyU eval i) (walleyL eval i) (walleyU eval i)) =
      fun _ => 0 := funext fun i => by simp [worstArb]
  rw [hfn]
  exact finMax_const 0

theorem worstArbLinf_at_walley {m : ℕ} (eval : W → Fin (m + 1) → ℚ) :
    worstArbLinf eval (walleyL eval) (walleyU eval) = 0 := by
  unfold worstArbLinf
  have hfn : (fun w : W => ∑ i : Fin (m + 1),
      max (max (eval w i - walleyU eval i) (walleyL eval i - eval w i)) 0) =
      fun _ => 0 := funext fun w => Finset.sum_eq_zero fun i _ => by
    have h1 : eval w i - walleyU eval i ≤ 0 := sub_nonpos.mpr (eval_le_walleyU eval w i)
    have h2 : walleyL eval i - eval w i ≤ 0 := sub_nonpos.mpr (walleyL_le_eval eval w i)
    exact max_eq_right (max_le h1 h2)
  rw [hfn]
  exact finMax_const 0

end MultiClaimCore

/-! ## §2 The `1 / m` Multi-Claim Collapse Cliff & Exact `L₁` / `L∞` Recovery Thresholds -/

section ScalingAndCollapseCliff

variable {W : Type*} [Fintype W] [Nonempty W]

/-- Sum of bid-ask spreads across all `m + 1` claims. -/
def sumSpread {m : ℕ} (b a : Fin (m + 1) → ℚ) : ℚ :=
  ∑ i : Fin (m + 1), (a i - b i)

/-- Unnormalized sum-of-spreads `L₁` co-training objective. -/
def coTrainL1 {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (lam : ℚ)
    (b a : Fin (m + 1) → ℚ) : ℚ :=
  worstArbL1 eval b a + lam * sumSpread b a

/-- Unnormalized sum-of-spreads `L∞` co-training objective. -/
def coTrainLinf {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (lam : ℚ)
    (b a : Fin (m + 1) → ℚ) : ℚ :=
  worstArbLinf eval b a + lam * sumSpread b a

/-- Key multi-claim lower bound: `worstArbL1` dominates `1 / (2 * (m + 1))` times the total
envelope deficit `∑ (max (U_i - a_i) 0 + max (b_i - L_i) 0)`! -/
theorem sum_deficit_le_two_mul_m_worstArbL1 {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    (b a : Fin (m + 1) → ℚ) :
    ∑ i : Fin (m + 1), (max (walleyU eval i - a i) 0 + max (b i - walleyL eval i) 0) ≤
      2 * ((m + 1 : ℕ) : ℚ) * worstArbL1 eval b a := by
  have hterm : ∀ i : Fin (m + 1),
      max (walleyU eval i - a i) 0 + max (b i - walleyL eval i) 0 ≤
        2 * worstArbL1 eval b a := fun i => by
    have h1 : max (walleyU eval i - a i) 0 ≤
        worstArb (walleyL eval i) (walleyU eval i) (b i) (a i) := le_max_left _ _
    have h2 : max (b i - walleyL eval i) 0 ≤
        worstArb (walleyL eval i) (walleyU eval i) (b i) (a i) := le_max_right _ _
    have h3 : worstArb (walleyL eval i) (walleyU eval i) (b i) (a i) ≤ worstArbL1 eval b a :=
      le_finMax (fun j : Fin (m + 1) =>
        worstArb (walleyL eval j) (walleyU eval j) (b j) (a j)) i
    linarith
  calc ∑ i : Fin (m + 1), (max (walleyU eval i - a i) 0 + max (b i - walleyL eval i) 0)
      ≤ ∑ _i : Fin (m + 1), (2 * worstArbL1 eval b a) := Finset.sum_le_sum fun i _ => hterm i
    _ = ((m + 1 : ℕ) : ℚ) * (2 * worstArbL1 eval b a) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * ((m + 1 : ℕ) : ℚ) * worstArbL1 eval b a := by ring

/-- **POSITIVE RECOVERY THEOREM A (`coupled_L1_unique_walley_below_inv_2m`)**:
Under ANY finite logical theory `eval` on `m + 1` claims and ANY **`0 < lam < 1 / (2 * (m + 1))`**,
the exact coherent Walley envelope `(walleyL eval, walleyU eval)` is the **UNIQUE minimizer** of
`coTrainL1 eval lam` across ALL multi-claim Bid-Ask quotes `(b, a)` (`∀ i, b i ≤ a i`)! -/
theorem coupled_L1_unique_walley_below_inv_2m {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / (2 * ((m + 1 : ℕ) : ℚ)))
    (b a : Fin (m + 1) → ℚ) :
    coTrainL1 eval lam (walleyL eval) (walleyU eval) ≤ coTrainL1 eval lam b a ∧
    (coTrainL1 eval lam b a = coTrainL1 eval lam (walleyL eval) (walleyU eval) →
      b = walleyL eval ∧ a = walleyU eval) := by
  have hm : (0 : ℚ) < 2 * ((m + 1 : ℕ) : ℚ) := by positivity
  have h2mlam : 2 * ((m + 1 : ℕ) : ℚ) * lam < 1 := by
    have h := (lt_div_iff₀ hm).mp hlam1; linarith
  let defSum : ℚ := ∑ i : Fin (m + 1),
    (max (walleyU eval i - a i) 0 + max (b i - walleyL eval i) 0)
  have hdef_nn : 0 ≤ defSum :=
    Finset.sum_nonneg fun _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hdef_le : defSum ≤ 2 * ((m + 1 : ℕ) : ℚ) * worstArbL1 eval b a :=
    sum_deficit_le_two_mul_m_worstArbL1 eval b a
  have hgeom : sumSpread (walleyL eval) (walleyU eval) ≤ sumSpread b a + defSum := by
    unfold sumSpread
    dsimp only [defSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : walleyU eval i - a i ≤ max (walleyU eval i - a i) 0 := le_max_left _ _
    have h2 : b i - walleyL eval i ≤ max (b i - walleyL eval i) 0 := le_max_left _ _
    linarith
  have hwalley : coTrainL1 eval lam (walleyL eval) (walleyU eval) =
      lam * sumSpread (walleyL eval) (walleyU eval) := by
    unfold coTrainL1; rw [worstArbL1_at_walley, zero_add]
  have hlam_def : lam * defSum ≤ worstArbL1 eval b a := by
    have h1 : lam * defSum ≤ lam * (2 * ((m + 1 : ℕ) : ℚ) * worstArbL1 eval b a) :=
      mul_le_mul_of_nonneg_left hdef_le (le_of_lt hlam0)
    have h2 : lam * (2 * ((m + 1 : ℕ) : ℚ) * worstArbL1 eval b a) =
        (2 * ((m + 1 : ℕ) : ℚ) * lam) * worstArbL1 eval b a := by ring
    have h3 : (2 * ((m + 1 : ℕ) : ℚ) * lam) * worstArbL1 eval b a ≤ 1 * worstArbL1 eval b a :=
      mul_le_mul_of_nonneg_right (le_of_lt h2mlam) (worstArbL1_nonneg eval b a)
    linarith
  have hle : coTrainL1 eval lam (walleyL eval) (walleyU eval) ≤ coTrainL1 eval lam b a := by
    rw [hwalley]
    unfold coTrainL1
    have hmul := mul_le_mul_of_nonneg_left hgeom (le_of_lt hlam0)
    linarith
  refine ⟨hle, fun heq => ?_⟩
  -- Equality forces `worstArbL1 eval b a = 0` AND `sumSpread b a = sumSpread (walleyL) (walleyU)`!
  have harb0 : worstArbL1 eval b a = 0 := by
    by_contra hne
    have hpos : 0 < worstArbL1 eval b a := lt_of_le_of_ne (worstArbL1_nonneg eval b a) (Ne.symm hne)
    have hstrict : lam * defSum < worstArbL1 eval b a := by
      have h1 : lam * defSum ≤ (2 * ((m + 1 : ℕ) : ℚ) * lam) * worstArbL1 eval b a := by
        have h := mul_le_mul_of_nonneg_left hdef_le (le_of_lt hlam0)
        linarith
      have h2 : (2 * ((m + 1 : ℕ) : ℚ) * lam) * worstArbL1 eval b a < 1 * worstArbL1 eval b a :=
        mul_lt_mul_of_pos_right h2mlam hpos
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgeom (le_of_lt hlam0)
    rw [hwalley] at heq
    unfold coTrainL1 at heq
    linarith
  have hdef0 : defSum = 0 := by
    rw [harb0, mul_zero] at hdef_le
    exact le_antisymm hdef_le hdef_nn
  have heach_def0 : ∀ i : Fin (m + 1),
      max (walleyU eval i - a i) 0 + max (b i - walleyL eval i) 0 = 0 := fun i => by
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => add_nonneg (le_max_right _ _) (le_max_right _ _))).mp hdef0
    exact hsum0 i (Finset.mem_univ i)
  have henc : ∀ i : Fin (m + 1), b i ≤ walleyL eval i ∧ walleyU eval i ≤ a i := fun i => by
    have h0 := heach_def0 i
    have h1 : 0 ≤ max (walleyU eval i - a i) 0 := le_max_right _ _
    have h2 : 0 ≤ max (b i - walleyL eval i) 0 := le_max_right _ _
    have hu : walleyU eval i - a i ≤ 0 := by linarith [le_max_left (walleyU eval i - a i) 0]
    have hl : b i - walleyL eval i ≤ 0 := by linarith [le_max_left (b i - walleyL eval i) 0]
    exact ⟨by linarith, by linarith⟩
  have hsp_eq : sumSpread b a = sumSpread (walleyL eval) (walleyU eval) := by
    rw [hwalley] at heq
    unfold coTrainL1 at heq
    rw [harb0, zero_add] at heq
    exact mul_left_cancel₀ (ne_of_gt hlam0) heq
  have hsp_each : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      walleyU eval i - walleyL eval i ≤ a i - b i := fun i _ => by
    have h := henc i; linarith
  have heach_eq := (Finset.sum_eq_sum_iff_of_le hsp_each).mp hsp_eq.symm
  constructor <;> funext i
  · have h1 := henc i
    have h2 := heach_eq i (Finset.mem_univ i)
    linarith
  · have h1 := henc i
    have h2 := heach_eq i (Finset.mem_univ i)
    linarith

/-- **POSITIVE RECOVERY THEOREM B (`coupled_Linf_unique_walley_below_inv_2m`)**:
Because `worstArbL1 ≤ worstArbLinf`, ANY `0 < lam < 1 / (2 * (m + 1))` ALSO makes the exact
Walley envelope `(walleyL eval, walleyU eval)` the unique minimizer of `coTrainLinf eval lam`! -/
theorem coupled_Linf_unique_walley_below_inv_2m {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / (2 * ((m + 1 : ℕ) : ℚ)))
    (b a : Fin (m + 1) → ℚ) (hba : ∀ i, b i ≤ a i) :
    coTrainLinf eval lam (walleyL eval) (walleyU eval) ≤ coTrainLinf eval lam b a ∧
    (coTrainLinf eval lam b a = coTrainLinf eval lam (walleyL eval) (walleyU eval) →
      b = walleyL eval ∧ a = walleyU eval) := by
  have h1 := coupled_L1_unique_walley_below_inv_2m eval hlam0 hlam1 b a
  have hle_arb : worstArbL1 eval b a ≤ worstArbLinf eval b a :=
    worstArbL1_le_worstArbLinf eval b a hba
  have hw_eq : coTrainLinf eval lam (walleyL eval) (walleyU eval) =
      coTrainL1 eval lam (walleyL eval) (walleyU eval) := by
    unfold coTrainLinf coTrainL1
    rw [worstArbLinf_at_walley, worstArbL1_at_walley]
  have hle_obj : coTrainL1 eval lam b a ≤ coTrainLinf eval lam b a := by
    unfold coTrainL1 coTrainLinf; linarith
  refine ⟨by linarith [h1.1], fun heq => h1.2 (le_antisymm (by linarith) h1.1)⟩

/-! ### The `(m + 1)`-Way Exclusive Partition: Proof of the `1 / (m + 1)` Collapse Cliff! -/

/-- The `(m + 1)`-way mutually exclusive partition logical theory (`W = Fin (m + 1)`): in world `w`,
claim `w` is `1` and all other claims `i ≠ w` are `0`. -/
def oneHotEval {m : ℕ} (w i : Fin (m + 1)) : ℚ :=
  if w = i then 1 else 0

theorem oneHotEval_walley {m : ℕ} (hm : 0 < m) (i : Fin (m + 1)) :
    walleyL (oneHotEval (m := m)) i = 0 ∧ walleyU (oneHotEval (m := m)) i = 1 := by
  constructor
  · apply le_antisymm
    · -- Pick a world `w ≠ i` (exists since `0 < m`):
      let w : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      have hwi : w ≠ i := by
        intro h
        have hv : (i.val + 1) % (m + 1) = i.val := congrArg Fin.val h
        by_cases hlast : i.val + 1 < m + 1
        · rw [Nat.mod_eq_of_lt hlast] at hv; omega
        · have heq : i.val + 1 = m + 1 := by omega
          rw [heq, Nat.mod_self] at hv; omega
      have hle := walleyL_le_eval (oneHotEval (m := m)) w i
      simp only [oneHotEval, hwi, ↓reduceIte] at hle
      exact hle
    · obtain ⟨w, hw⟩ := finMin_exists (fun u : Fin (m + 1) => oneHotEval u i)
      unfold walleyL; rw [hw]; unfold oneHotEval; split_ifs <;> norm_num
  · apply le_antisymm
    · obtain ⟨w, hw⟩ := finMax_exists (fun u : Fin (m + 1) => oneHotEval u i)
      unfold walleyU; rw [hw]; unfold oneHotEval; split_ifs <;> norm_num
    · have hge := eval_le_walleyU (oneHotEval (m := m)) i i
      simp only [oneHotEval, ↓reduceIte] at hge
      exact hge

/-- **EXACT TIGHTNESS OF `1 / (2 * (m + 1))` FOR `L₁`
(`exclusive_partition_L1_collapse_above_inv_2m`)**:
On the `(m + 1)`-way exclusive partition (`m ≥ 1`), for EVERY **`lam > 1 / (2 * (m + 1))`**,
the exploitable sharp midpoint `(1/2, 1/2)` strictly beats the exact Walley envelope `(0, 1)`
under `coTrainL1`! -/
theorem exclusive_partition_L1_collapse_above_inv_2m {m : ℕ} (hm : 0 < m)
    {lam : ℚ} (hlam : 1 / (2 * ((m + 1 : ℕ) : ℚ)) < lam) :
    coTrainL1 (oneHotEval (m := m)) lam (fun _ => 1 / 2) (fun _ => 1 / 2) <
      coTrainL1 (oneHotEval (m := m)) lam
        (walleyL (oneHotEval (m := m))) (walleyU (oneHotEval (m := m))) := by
  have hmpos : (0 : ℚ) < 2 * ((m + 1 : ℕ) : ℚ) := by positivity
  have hgt : 1 < 2 * ((m + 1 : ℕ) : ℚ) * lam := by
    have h := (div_lt_iff₀ hmpos).mp hlam; linarith
  have hmid_arb : worstArbL1 (oneHotEval (m := m)) (fun _ => 1 / 2) (fun _ => 1 / 2) = 1 / 2 := by
    unfold worstArbL1
    have hfn : (fun i : Fin (m + 1) =>
        worstArb (walleyL (oneHotEval (m := m)) i) (walleyU (oneHotEval (m := m)) i)
          (1 / 2) (1 / 2)) = fun _ => 1 / 2 := funext fun i => by
      have ⟨hL, hU⟩ := oneHotEval_walley hm i
      rw [hL, hU]; unfold worstArb; norm_num
    rw [hfn]; exact finMax_const (1 / 2)
  have hwal_sp : sumSpread (walleyL (oneHotEval (m := m))) (walleyU (oneHotEval (m := m))) =
      ((m + 1 : ℕ) : ℚ) := by
    unfold sumSpread
    have hfn : ∀ i : Fin (m + 1),
        walleyU (oneHotEval (m := m)) i - walleyL (oneHotEval (m := m)) i = 1 := fun i => by
      have ⟨hL, hU⟩ := oneHotEval_walley hm i; rw [hL, hU]; norm_num
    simp_rw [hfn]
    simp [Finset.sum_const, nsmul_eq_mul]
  unfold coTrainL1
  rw [hmid_arb, worstArbL1_at_walley, hwal_sp]
  have hsp0 : sumSpread (fun _ : Fin (m + 1) => (1 / 2 : ℚ)) (fun _ => 1 / 2) = 0 := by
    simp [sumSpread]
  rw [hsp0]
  linarith

/-- **FLAGSHIP `1 / (m + 1)` COLLAPSE CLIFF FOR `L∞` JOINT TRADERS
(`exclusive_partition_Linf_collapse_above_inv_m`)**:
Even under stronger `L∞` joint traders (`∀ i, |q_i| ≤ 1`), on the `(m + 1)`-way exclusive
partition (`m ≥ 1`), for **EVERY `lam > 1 / (m + 1)`** (including `1 / (m + 1) < lam < 1 / 2`
for all `m ≥ 2`!), the **absurd all-zero sharp predictor `(0, 0)`** (`coTrainLinf = 1`)
STRICTLY BEATS the exact coherent Walley envelope `(0, 1)` (`coTrainLinf = (m + 1) * lam`)! -/
theorem exclusive_partition_Linf_collapse_above_inv_m {m : ℕ} (hm : 0 < m)
    {lam : ℚ} (hlam : 1 / ((m + 1 : ℕ) : ℚ) < lam) :
    coTrainLinf (oneHotEval (m := m)) lam (fun _ => 0) (fun _ => 0) = 1 ∧
    coTrainLinf (oneHotEval (m := m)) lam
      (walleyL (oneHotEval (m := m))) (walleyU (oneHotEval (m := m))) =
      ((m + 1 : ℕ) : ℚ) * lam ∧
    coTrainLinf (oneHotEval (m := m)) lam (fun _ => 0) (fun _ => 0) <
      coTrainLinf (oneHotEval (m := m)) lam
        (walleyL (oneHotEval (m := m))) (walleyU (oneHotEval (m := m))) := by
  have hmpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
  have hgt : 1 < ((m + 1 : ℕ) : ℚ) * lam := by
    have h := (div_lt_iff₀ hmpos).mp hlam; linarith
  have hzero_arb : worstArbLinf (oneHotEval (m := m)) (fun _ => 0) (fun _ => 0) = 1 := by
    unfold worstArbLinf
    have hfn : (fun w : Fin (m + 1) =>
        ∑ i : Fin (m + 1), max (max (oneHotEval w i - 0) (0 - oneHotEval w i)) 0) =
        fun _ => 1 := funext fun w => by
      have hterm : ∀ i : Fin (m + 1),
          max (max (oneHotEval w i - 0) (0 - oneHotEval w i)) 0 = if w = i then 1 else 0 := by
        intro i; unfold oneHotEval; split_ifs <;> norm_num
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ w]
      simp
    rw [hfn]
    exact finMax_const 1
  have hwal_sp : sumSpread (walleyL (oneHotEval (m := m))) (walleyU (oneHotEval (m := m))) =
      ((m + 1 : ℕ) : ℚ) := by
    unfold sumSpread
    have hfn : ∀ i : Fin (m + 1),
        walleyU (oneHotEval (m := m)) i - walleyL (oneHotEval (m := m)) i = 1 := fun i => by
      have ⟨hL, hU⟩ := oneHotEval_walley hm i; rw [hL, hU]; norm_num
    simp_rw [hfn]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsp0 : sumSpread (fun _ : Fin (m + 1) => (0 : ℚ)) (fun _ => 0) = 0 := by
    simp [sumSpread]
  have h1 : coTrainLinf (oneHotEval (m := m)) lam (fun _ => 0) (fun _ => 0) = 1 := by
    unfold coTrainLinf; rw [hzero_arb, hsp0]; ring
  have h2 : coTrainLinf (oneHotEval (m := m)) lam
      (walleyL (oneHotEval (m := m))) (walleyU (oneHotEval (m := m))) =
      ((m + 1 : ℕ) : ℚ) * lam := by
    unfold coTrainLinf; rw [worstArbLinf_at_walley, hwal_sp]; ring
  exact ⟨h1, h2, by linarith⟩

end ScalingAndCollapseCliff

/-! ## §3 Scale-Invariant Average-Spread Regularization & Automatic Logical Coherence -/

section ScaleInvariantFix

variable {W : Type*} [Fintype W] [Nonempty W]

/-- **Scale-Invariant Average-Spread `L₁` Co-Training Objective**: penalizes average spread
`(lam / (m + 1)) * ∑ (a_i - b_i)` instead of unnormalized sum of spreads! -/
def coTrainScaleInvL1 {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (lam : ℚ)
    (b a : Fin (m + 1) → ℚ) : ℚ :=
  coTrainL1 eval (lam / ((m + 1 : ℕ) : ℚ)) b a

/-- **Scale-Invariant Average-Spread `L∞` Co-Training Objective**. -/
def coTrainScaleInvLinf {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (lam : ℚ)
    (b a : Fin (m + 1) → ℚ) : ℚ :=
  coTrainLinf eval (lam / ((m + 1 : ℕ) : ℚ)) b a

/-- **FLAGSHIP SCALE-INVARIANT RECOVERY THEOREM (`scaleInv_recovers_walley_all_m`)**:
Under average-spread regularization `(λ / (m + 1)) * ∑ (a_i - b_i)`, the universal single-claim
range **`0 < lam < 1 / 2`** uniquely recovers the exact coherent Walley envelope
`(walleyL eval, walleyU eval)` for **EVERY dimension `m : ℕ`** and **EVERY logical theory `eval`**,
under BOTH `L₁` and `L∞` trader norms — completely eliminating the `1 / (m + 1)` collapse cliff! -/
theorem scaleInv_recovers_walley_all_m {m : ℕ} (eval : W → Fin (m + 1) → ℚ)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (b a : Fin (m + 1) → ℚ) (hba : ∀ i, b i ≤ a i) :
    (coTrainScaleInvL1 eval lam (walleyL eval) (walleyU eval) ≤ coTrainScaleInvL1 eval lam b a ∧
     (coTrainScaleInvL1 eval lam b a = coTrainScaleInvL1 eval lam (walleyL eval) (walleyU eval) →
       b = walleyL eval ∧ a = walleyU eval)) ∧
    (coTrainScaleInvLinf eval lam (walleyL eval) (walleyU eval) ≤ coTrainScaleInvLinf eval lam b a ∧
     (coTrainScaleInvLinf eval lam b a =
        coTrainScaleInvLinf eval lam (walleyL eval) (walleyU eval) →
       b = walleyL eval ∧ a = walleyU eval)) := by
  have hmpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
  have hlam0' : 0 < lam / ((m + 1 : ℕ) : ℚ) := div_pos hlam0 hmpos
  have hlam1' : lam / ((m + 1 : ℕ) : ℚ) < 1 / (2 * ((m + 1 : ℕ) : ℚ)) := by
    rw [div_lt_div_iff₀ hmpos (by positivity : (0 : ℚ) < 2 * ((m + 1 : ℕ) : ℚ))]
    nlinarith
  exact ⟨coupled_L1_unique_walley_below_inv_2m eval hlam0' hlam1' b a,
    coupled_Linf_unique_walley_below_inv_2m eval hlam0' hlam1' b a hba⟩

/-- **AUTOMATIC LOGICAL COHERENCE OF RECOVERED WALLEY ENVELOPES
(`coupled_walley_enforces_logical_coherence`)**:
The unique Walley envelope `(walleyL eval, walleyU eval)` recovered by scale-invariant co-training
automatically satisfies all global logical coherence laws of the theory `eval`:
1. **Entailment monotonicity**: `eval w i ≤ eval w j` ⇒ `L_i ≤ L_j ∧ U_i ≤ U_j`;
2. **Negation conjugacy**: `eval w i + eval w j = 1` ⇒ `L_i + U_j = 1 ∧ U_i + L_j = 1`;
3. **Modus ponens coherence**: `eval w i + eval w j - 1 ≤ eval w k` ⇒ `L_i + L_j - 1 ≤ L_k`;
4. **Exclusive-partition normalization**: `∑_i eval w i = 1` ⇒ `∑_i L_i ≤ 1 ∧ 1 ≤ ∑_i U_i`! -/
theorem coupled_walley_enforces_logical_coherence {m : ℕ} (eval : W → Fin (m + 1) → ℚ) :
    (∀ i j, (∀ w, eval w i ≤ eval w j) →
      walleyL eval i ≤ walleyL eval j ∧ walleyU eval i ≤ walleyU eval j) ∧
    (∀ i j, (∀ w, eval w i + eval w j = 1) →
      walleyL eval i + walleyU eval j = 1 ∧ walleyU eval i + walleyL eval j = 1) ∧
    (∀ i j k, (∀ w, eval w i + eval w j - 1 ≤ eval w k) →
      walleyL eval i + walleyL eval j - 1 ≤ walleyL eval k) ∧
    ((∀ w, ∑ i : Fin (m + 1), eval w i = 1) →
      (∑ i : Fin (m + 1), walleyL eval i) ≤ 1 ∧ 1 ≤ ∑ i : Fin (m + 1), walleyU eval i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    constructor
    · obtain ⟨w, hw⟩ := finMin_exists (fun u : W => eval u j)
      unfold walleyL; rw [hw]
      exact le_trans (walleyL_le_eval eval w i) (hij w)
    · obtain ⟨w, hw⟩ := finMax_exists (fun u : W => eval u i)
      unfold walleyU; rw [hw]
      exact le_trans (hij w) (eval_le_walleyU eval w j)
  · intro i j hneg
    have h1 : walleyL eval i + walleyU eval j = 1 := by
      apply le_antisymm
      · obtain ⟨w, hw⟩ := finMax_exists (fun u : W => eval u j)
        have hL := walleyL_le_eval eval w i
        have hU : walleyU eval j = eval w j := hw
        linarith [hneg w]
      · obtain ⟨w, hw⟩ := finMin_exists (fun u : W => eval u i)
        have hU := eval_le_walleyU eval w j
        have hL : walleyL eval i = eval w i := hw
        linarith [hneg w]
    have h2 : walleyU eval i + walleyL eval j = 1 := by
      apply le_antisymm
      · obtain ⟨w, hw⟩ := finMax_exists (fun u : W => eval u i)
        have hL := walleyL_le_eval eval w j
        have hU : walleyU eval i = eval w i := hw
        linarith [hneg w]
      · obtain ⟨w, hw⟩ := finMin_exists (fun u : W => eval u j)
        have hU := eval_le_walleyU eval w i
        have hL : walleyL eval j = eval w j := hw
        linarith [hneg w]
    exact ⟨h1, h2⟩
  · intro i j k hmp
    obtain ⟨w, hw⟩ := finMin_exists (fun u : W => eval u k)
    have hLi := walleyL_le_eval eval w i
    have hLj := walleyL_le_eval eval w j
    have hLk : walleyL eval k = eval w k := hw
    linarith [hmp w]
  · intro hpart
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have h1 : ∑ i : Fin (m + 1), walleyL eval i ≤ ∑ i : Fin (m + 1), eval w₀ i :=
      Finset.sum_le_sum fun i _ => walleyL_le_eval eval w₀ i
    have h2 : ∑ i : Fin (m + 1), eval w₀ i ≤ ∑ i : Fin (m + 1), walleyU eval i :=
      Finset.sum_le_sum fun i _ => eval_le_walleyU eval w₀ i
    rw [hpart w₀] at h1 h2
    exact ⟨h1, h2⟩

end ScaleInvariantFix

/-! ## §4 Joint Dutch-Book Synergy Separation & Kernel-Verified Benchmarks -/

section SynergyAndBenchmarks

/-- **NO SINGLE-CLAIM GUARANTEED LABEL-FREE PROFIT INSIDE THE ENVELOPE
(`single_claim_no_guaranteed_profit_in_envelope`)**:
If claim `i₀`'s Bid-Ask quote lies inside the coherent Walley range
(`walleyL eval i₀ ≤ b i₀ ≤ a i₀ ≤ walleyU eval i₀`), then **NO** single-claim portfolio
supported only on `i₀` can earn strictly positive profit in every world `w : W`! -/
theorem single_claim_no_guaranteed_profit_in_envelope {W : Type*} [Fintype W] [Nonempty W]
    {m : ℕ} (eval : W → Fin (m + 1) → ℚ) (b a : Fin (m + 1) → ℚ)
    (i₀ : Fin (m + 1)) (hL : walleyL eval i₀ ≤ b i₀) (hba : b i₀ ≤ a i₀)
    (hU : a i₀ ≤ walleyU eval i₀) (q₀ : ℚ) :
    ∃ w : W, jointBidAskProfit eval b a w (fun i => if i = i₀ then q₀ else 0) ≤ 0 := by
  have hsingle : ∀ w : W,
      jointBidAskProfit eval b a w (fun i => if i = i₀ then q₀ else 0) =
        bidAskPayoff (b i₀) (a i₀) (eval w i₀) q₀ := fun w => by
    unfold jointBidAskProfit
    have hterm : ∀ i : Fin (m + 1),
        bidAskPayoff (b i) (a i) (eval w i) (if i = i₀ then q₀ else 0) =
        if i = i₀ then bidAskPayoff (b i₀) (a i₀) (eval w i₀) q₀ else 0 := fun i => by
      split_ifs with h
      · subst h; rfl
      · simp [bidAskPayoff]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ i₀]
    simp
  by_cases hq : 0 ≤ q₀
  · obtain ⟨wL, hwL⟩ := finMin_exists (fun w : W => eval w i₀)
    refine ⟨wL, ?_⟩
    rw [hsingle wL]
    simp only [bidAskPayoff, hq, ↓reduceIte]
    have h1 : eval wL i₀ - a i₀ ≤ 0 := by
      have : walleyL eval i₀ = eval wL i₀ := hwL; linarith
    exact mul_nonpos_of_nonneg_of_nonpos hq h1
  · obtain ⟨wU, hwU⟩ := finMax_exists (fun w : W => eval w i₀)
    refine ⟨wU, ?_⟩
    rw [hsingle wU]
    simp only [bidAskPayoff, hq, ↓reduceIte]
    have hqneg : q₀ < 0 := lt_of_not_ge hq
    have h1 : 0 ≤ eval wU i₀ - b i₀ := by
      have : walleyU eval i₀ = eval wU i₀ := hwU; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hqneg) h1

/-- 3-claim Modus Ponens theory (`W = Bool × Bool`, claims `0 = A`, `1 = A → B`, `2 = B`). -/
def mpFinEval (w : Bool × Bool) : Fin 3 → ℚ
  | 0 => if w.1 then 1 else 0
  | 1 => if !w.1 || w.2 then 1 else 0
  | 2 => if w.2 then 1 else 0

/-- **JOINT DUTCH-BOOK SYNERGY SEPARATION (`joint_dutchBook_beats_every_single_claim_trader`)**:
On the 3-claim Modus Ponens theory `mpFinEval` at inconsistent sharp quotes
`p = ![4/5, 9/10, 3/10]` (every single claim strictly inside `[0, 1]`!):
1. **NO single-claim trader** (`q` supported on any single `i₀ : Fin 3`) can earn strictly
   positive profit in every consistent world `w : Bool × Bool`;
2. Yet the **joint `L∞`-bounded Dutch-book portfolio** `q_joint = ![-1, -1, 1]` (`∀ i, |q_i| ≤ 1`)
   earns **strictly positive guaranteed profit `≥ +2/5 > 0` in EVERY consistent world**
   simultaneously — ZERO ground-truth labels required! -/
theorem joint_dutchBook_beats_every_single_claim_trader :
    let p : Fin 3 → ℚ := ![4 / 5, 9 / 10, 3 / 10]
    let q_joint : Fin 3 → ℚ := ![-1, -1, 1]
    (∀ (i₀ : Fin 3) (q₀ : ℚ),
      ∃ w : Bool × Bool,
        jointBidAskProfit mpFinEval p p w (fun i => if i = i₀ then q₀ else 0) ≤ 0) ∧
    (∀ i : Fin 3, |q_joint i| ≤ 1) ∧
    (∀ w : Bool × Bool, (2 / 5 : ℚ) ≤ jointBidAskProfit mpFinEval p p w q_joint) := by
  have hwal : ∀ i : Fin 3, walleyL mpFinEval i = 0 ∧ walleyU mpFinEval i = 1 := by
    intro i
    fin_cases i
    · constructor
      · change walleyL mpFinEval 0 = 0
        apply le_antisymm
        · exact le_trans (walleyL_le_eval mpFinEval (false, false) 0) (by norm_num [mpFinEval])
        · obtain ⟨w, hw⟩ := finMin_exists (fun u : Bool × Bool => mpFinEval u 0)
          unfold walleyL; rw [hw]; rcases w with ⟨a, b⟩; cases a <;> norm_num [mpFinEval]
      · change walleyU mpFinEval 0 = 1
        apply le_antisymm
        · obtain ⟨w, hw⟩ := finMax_exists (fun u : Bool × Bool => mpFinEval u 0)
          unfold walleyU; rw [hw]; rcases w with ⟨a, b⟩; cases a <;> norm_num [mpFinEval]
        · exact le_trans (by norm_num [mpFinEval]) (eval_le_walleyU mpFinEval (true, true) 0)
    · constructor
      · change walleyL mpFinEval 1 = 0
        apply le_antisymm
        · exact le_trans (walleyL_le_eval mpFinEval (true, false) 1) (by norm_num [mpFinEval])
        · obtain ⟨w, hw⟩ := finMin_exists (fun u : Bool × Bool => mpFinEval u 1)
          unfold walleyL; rw [hw]; rcases w with ⟨a, b⟩
          cases a <;> cases b <;> norm_num [mpFinEval]
      · change walleyU mpFinEval 1 = 1
        apply le_antisymm
        · obtain ⟨w, hw⟩ := finMax_exists (fun u : Bool × Bool => mpFinEval u 1)
          unfold walleyU; rw [hw]; rcases w with ⟨a, b⟩
          cases a <;> cases b <;> norm_num [mpFinEval]
        · exact le_trans (by norm_num [mpFinEval]) (eval_le_walleyU mpFinEval (true, true) 1)
    · constructor
      · change walleyL mpFinEval 2 = 0
        apply le_antisymm
        · exact le_trans (walleyL_le_eval mpFinEval (false, false) 2) (by norm_num [mpFinEval])
        · obtain ⟨w, hw⟩ := finMin_exists (fun u : Bool × Bool => mpFinEval u 2)
          unfold walleyL; rw [hw]; rcases w with ⟨a, b⟩; cases b <;> norm_num [mpFinEval]
      · change walleyU mpFinEval 2 = 1
        apply le_antisymm
        · obtain ⟨w, hw⟩ := finMax_exists (fun u : Bool × Bool => mpFinEval u 2)
          unfold walleyU; rw [hw]; rcases w with ⟨a, b⟩; cases b <;> norm_num [mpFinEval]
        · exact le_trans (by norm_num [mpFinEval]) (eval_le_walleyU mpFinEval (true, true) 2)
  refine ⟨?_, ?_, ?_⟩
  · intro i₀ q₀
    refine single_claim_no_guaranteed_profit_in_envelope mpFinEval
      ![4 / 5, 9 / 10, 3 / 10] ![4 / 5, 9 / 10, 3 / 10] i₀ ?_ le_rfl ?_ q₀
    · rw [(hwal i₀).1]; fin_cases i₀ <;> norm_num
    · rw [(hwal i₀).2]; fin_cases i₀ <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro w
    rcases w with ⟨a, b⟩
    cases a <;> cases b <;>
      simp [jointBidAskProfit, bidAskPayoff, mpFinEval, Fin.sum_univ_three] <;> norm_num

/-- **KERNEL-VERIFIED BENCHMARK: 3-WAY PARTITION COLLAPSE CLIFF VS. SCALE-INVARIANT FIX
(`bench_3way_partition_collapse_vs_scaleInv`)**:
On the 3-way exclusive partition (`m = 2`, `Fin 3`) at `λ = 2/5` (`0 < 2/5 < 1/2`, which was safe
for single-claim co-training!):
1. **Unnormalized `coTrainLinf` collapses**: the absurd all-zero predictor `(0, 0)` scores **`1`**
   strictly beating the exact Walley envelope `(0, 1)` at **`6/5`**!
2. **Scale-invariant `coTrainScaleInvLinf` cures it**: the exact Walley envelope `(0, 1)` scores
   **`2/5`** strictly beating `(0, 0)` at **`1`** (and uniquely minimizing
   `coTrainScaleInvLinf`)! -/
theorem bench_3way_partition_collapse_vs_scaleInv :
    let e := oneHotEval (m := 2)
    coTrainLinf e (2 / 5) (fun _ => 0) (fun _ => 0) = 1 ∧
    coTrainLinf e (2 / 5) (walleyL e) (walleyU e) = 6 / 5 ∧
    coTrainLinf e (2 / 5) (fun _ => 0) (fun _ => 0) <
      coTrainLinf e (2 / 5) (walleyL e) (walleyU e) ∧
    coTrainScaleInvLinf e (2 / 5) (walleyL e) (walleyU e) = 2 / 5 ∧
    coTrainScaleInvLinf e (2 / 5) (fun _ => 0) (fun _ => 0) = 1 ∧
    coTrainScaleInvLinf e (2 / 5) (walleyL e) (walleyU e) <
      coTrainScaleInvLinf e (2 / 5) (fun _ => 0) (fun _ => 0) := by
  have hcol := exclusive_partition_Linf_collapse_above_inv_m (m := 2) (by omega)
    (lam := 2 / 5) (by norm_num)
  have h1 : coTrainLinf (oneHotEval (m := 2)) (2 / 5) (fun _ => 0) (fun _ => 0) = 1 := hcol.1
  have h2 : coTrainLinf (oneHotEval (m := 2)) (2 / 5)
      (walleyL (oneHotEval (m := 2))) (walleyU (oneHotEval (m := 2))) = 6 / 5 := by
    rw [hcol.2.1]; norm_num
  have h4 : coTrainScaleInvLinf (oneHotEval (m := 2)) (2 / 5)
      (walleyL (oneHotEval (m := 2))) (walleyU (oneHotEval (m := 2))) = 2 / 5 := by
    unfold coTrainScaleInvLinf coTrainLinf
    rw [worstArbLinf_at_walley]
    have hsp : sumSpread (walleyL (oneHotEval (m := 2))) (walleyU (oneHotEval (m := 2))) = 3 := by
      unfold sumSpread
      have hfn : ∀ i : Fin 3,
          walleyU (oneHotEval (m := 2)) i - walleyL (oneHotEval (m := 2)) i = 1 := fun i => by
        have ⟨hL, hU⟩ := oneHotEval_walley (m := 2) (by omega) i; rw [hL, hU]; norm_num
      simp_rw [hfn]; norm_num
    rw [hsp]; norm_num
  have h5 : coTrainScaleInvLinf (oneHotEval (m := 2)) (2 / 5) (fun _ => 0) (fun _ => 0) = 1 := by
    unfold coTrainScaleInvLinf
    have hcol' := exclusive_partition_Linf_collapse_above_inv_m (m := 2) (by omega)
      (lam := 1 / 2) (by norm_num)
    -- `worstArbLinf` does not depend on `lam`, and `sumSpread 0 0 = 0`:
    unfold coTrainLinf at hcol' ⊢
    have hsp0 : sumSpread (fun _ : Fin 3 => (0 : ℚ)) (fun _ => 0) = 0 := by simp [sumSpread]
    rw [hsp0] at hcol' ⊢
    linarith [hcol'.1]
  exact ⟨h1, h2, by linarith, h4, h5, by linarith⟩

end SynergyAndBenchmarks

end Rati.LogicalInduction.CoupledCoTraining
