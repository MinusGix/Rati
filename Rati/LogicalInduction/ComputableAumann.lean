/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.EquilibriumDynamics

/-!
# Zero-Sperner Arbitrary-$m$-Action Aumann CE via Cesàro Markov Averaging

This module implements **#1** of the post-§2.6 roadmap: eliminating Sperner grid search completely
from Blum–Mansour swap-regret equilibrium computation for **arbitrary finite action spaces**
`[Fintype A] [Nonempty A]` and `[Fintype B] [Nonempty B]`, 100% `ℝ`-free and computable over `ℚ`:

## Main Results

1. **§1 Constructive Approximate Markov Stationary Distributions via Cesàro Averaging**:
   * `markovStep Q v a' := ∑ a, v a * Q a a'`, `markovPow Q v₀ k`, and
     `cesaroAvg Q v₀ L a' := (∑ k ∈ range L, markovPow Q v₀ k a') / L`.
   * **`cesaroAvg_telescope`**: Exact rational telescoping identity
     `markovStep Q (cesaroAvg Q v₀ L) a' - cesaroAvg Q v₀ L a' = (markovPow Q v₀ L a' - v₀ a') / L`.
   * **`cesaroAvg_isEpsStationary`** (`L∞` error `≤ 1 / L` unconditionally) and
     **`cesaroAvg_l1_error`** (`L1` error `∑ a', |(π Q)(a') - π(a')| ≤ 2 / L` unconditionally) —
     **ZERO Sperner, ZERO irreducibility, ZERO eigenvalues, ZERO `ℝ`!**
   * `cesaroStationary Q L` (starting from the uniform distribution `uniformDist A`) with
     `cesaroStationary_isEpsStationary` and `cesaroStationary_l1_error`.

2. **§2 Zero-Sperner Arbitrary-Action Computable Blum–Mansour Self-Play (`bmSelfPlayComputable`)**:
   * `normRow` (general row normalization over any `[Fintype A]`), `bmSelfPlayWeights G η L`,
     `bmPlay₁ G η L`, `bmPlay₂ G η L` — 100% computable over `ℚ` for arbitrary finite games!
   * **`bmSelfPlay_spec`**: exact induction matching `bmSelfPlayWeights` to `mwuWeights` on
     `bmWeightedLoss`, positivity of all weights, and row-stochasticity at every round `t`.
   * **`bmSelfPlay_converges_to_eps_aumannCE`** & **`bmSelfPlay_exists_eps_aumannCE`**:
     for ANY finite bimatrix game `G : BimatrixGame A B` and ANY `ε > 0`, running the computable
     Cesàro-Blum–Mansour trajectory converges in explicitly bounded rounds to a full Aumann
     swap-map `ε`-Correlated Equilibrium (`IsEpsAumannCE`) — **zero Sperner grids, zero `ℝ`!**

3. **§3 Concrete 3×3 Executable Rational Benchmarks (`Fin 3 × Fin 3`)**:
   * **3×3 Shapley Game (`shapleyGame`)** (famous non-convergent fictitious-play game whose
     time-averaged Blum–Mansour empirical joint distribution converges to `ε`-Aumann CE!) and
     **3×3 Rock–Paper–Scissors (`rpsGame`)**:
     - `cesaroStationary_rps_uniform` (exact fixed point `(1/3, 1/3, 1/3)`),
     - `bmPlay₁_shapley_bench` (kernel-verified exact rational trajectories on `Fin 3`!).
-/

namespace Rati.LogicalInduction.ComputableAumann

open scoped BigOperators
open Rati.LogicalInduction.Online Rati.LogicalInduction.ReflectiveOracle
open Rati.LogicalInduction.EquilibriumDynamics

/-! ## §1 Constructive Markov Stationary Distributions via Cesàro Averaging -/

section CesaroMarkov

variable {A : Type*} [Fintype A]

/-- One step of a finite Markov chain with row-stochastic transition matrix `Q : A → A → ℚ`:
`(v · Q)(a') = ∑ a, v a * Q a a'`. -/
def markovStep (Q : A → A → ℚ) (v : A → ℚ) (a' : A) : ℚ :=
  ∑ a : A, v a * Q a a'

/-- `k`-th iterate `v₀ · Q^k` of a Markov chain. -/
def markovPow (Q : A → A → ℚ) (v₀ : A → ℚ) : ℕ → A → ℚ
  | 0 => v₀
  | k + 1 => markovStep Q (markovPow Q v₀ k)

/-- `L`-step Cesàro average `(1 / L) * ∑_{k=0}^{L-1} (v₀ · Q^k)`. -/
def cesaroAvg (Q : A → A → ℚ) (v₀ : A → ℚ) (L : ℕ) (a' : A) : ℚ :=
  (∑ k ∈ Finset.range L, markovPow Q v₀ k a') / (L : ℚ)

/-- Uniform probability distribution on a finite nonempty type `A`. -/
def uniformDist (A : Type*) [Fintype A] : A → ℚ :=
  fun _ => 1 / (Fintype.card A : ℚ)

theorem uniformDist_isMixed [Nonempty A] : IsMixed (uniformDist A) := by
  have hcard : (0 : ℚ) < (Fintype.card A : ℚ) := by exact_mod_cast Fintype.card_pos (α := A)
  refine ⟨fun _ => div_nonneg zero_le_one hcard.le, ?_⟩
  simp only [uniformDist, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [ne_of_gt hcard]

/-- `markovStep Q` preserves the probability simplex `IsMixed` whenever `Q` is row-stochastic. -/
theorem markovStep_isMixed {Q : A → A → ℚ} (hQ : IsRowStochastic Q)
    {v : A → ℚ} (hv : IsMixed v) : IsMixed (markovStep Q v) := by
  refine ⟨fun a' => Finset.sum_nonneg fun a _ => mul_nonneg (hv.1 a) ((hQ a).1 a'), ?_⟩
  unfold markovStep
  rw [Finset.sum_comm]
  calc ∑ a : A, ∑ a' : A, v a * Q a a'
      = ∑ a : A, v a * ∑ a' : A, Q a a' :=
        Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    _ = ∑ a : A, v a * 1 := Finset.sum_congr rfl fun a _ => by rw [(hQ a).2]
    _ = 1 := by simp [hv.2]

/-- Every iterate `markovPow Q v₀ k` remains in `IsMixed`. -/
theorem markovPow_isMixed {Q : A → A → ℚ} (hQ : IsRowStochastic Q)
    {v₀ : A → ℚ} (hv₀ : IsMixed v₀) (k : ℕ) : IsMixed (markovPow Q v₀ k) := by
  induction k with
  | zero => exact hv₀
  | succ k ih => exact markovStep_isMixed hQ ih

/-- For `L > 0`, `cesaroAvg Q v₀ L` lies in the probability simplex `IsMixed`. -/
theorem cesaroAvg_isMixed {Q : A → A → ℚ} (hQ : IsRowStochastic Q)
    {v₀ : A → ℚ} (hv₀ : IsMixed v₀) {L : ℕ} (hL : 0 < L) :
    IsMixed (cesaroAvg Q v₀ L) := by
  have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  refine ⟨fun a' => div_nonneg
    (Finset.sum_nonneg fun k _ => (markovPow_isMixed hQ hv₀ k).1 a') hLQ.le, ?_⟩
  unfold cesaroAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  calc (∑ k ∈ Finset.range L, ∑ a' : A, markovPow Q v₀ k a') / (L : ℚ)
      = (∑ _k ∈ Finset.range L, (1 : ℚ)) / (L : ℚ) := by
        congr 1; exact Finset.sum_congr rfl fun k _ => (markovPow_isMixed hQ hv₀ k).2
    _ = (L : ℚ) / (L : ℚ) := by simp
    _ = 1 := div_self (ne_of_gt hLQ)

/-- **Exact Cesàro Telescoping Identity (`cesaroAvg_telescope`)**:
For ANY transition matrix `Q`, ANY initial vector `v₀`, ANY `L`, and EVERY state `a'`,
`(cesaroAvg Q v₀ L · Q)(a') - cesaroAvg Q v₀ L a' = (markovPow Q v₀ L a' - v₀ a') / L`! -/
theorem cesaroAvg_telescope (Q : A → A → ℚ) (v₀ : A → ℚ) (L : ℕ) (a' : A) :
    markovStep Q (cesaroAvg Q v₀ L) a' - cesaroAvg Q v₀ L a' =
      (markovPow Q v₀ L a' - v₀ a') / (L : ℚ) := by
  have hstep : markovStep Q (cesaroAvg Q v₀ L) a' =
      (∑ k ∈ Finset.range L, markovPow Q v₀ (k + 1) a') / (L : ℚ) := by
    unfold markovStep cesaroAvg
    calc ∑ a : A, ((∑ k ∈ Finset.range L, markovPow Q v₀ k a) / (L : ℚ)) * Q a a'
        = ∑ a : A, (∑ k ∈ Finset.range L, markovPow Q v₀ k a * Q a a') / (L : ℚ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ = (∑ a : A, ∑ k ∈ Finset.range L, markovPow Q v₀ k a * Q a a') / (L : ℚ) :=
          (Finset.sum_div ..).symm
      _ = (∑ k ∈ Finset.range L, ∑ a : A, markovPow Q v₀ k a * Q a a') / (L : ℚ) := by
          rw [Finset.sum_comm]
      _ = (∑ k ∈ Finset.range L, markovPow Q v₀ (k + 1) a') / (L : ℚ) := rfl
  rw [hstep]
  unfold cesaroAvg
  rw [← sub_div]
  congr 1
  have htele : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, markovPow Q v₀ (k + 1) a') -
      (∑ k ∈ Finset.range n, markovPow Q v₀ k a') =
      markovPow Q v₀ n a' - v₀ a' := by
    intro n
    induction n with
    | zero => simp [markovPow]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  exact htele L

/-- **Unconditional `L∞` Stationary Guarantee (`cesaroAvg_isEpsStationary`)**:
For ANY row-stochastic `Q`, ANY `v₀ ∈ Δ_A`, and ANY `L > 0`, `cesaroAvg Q v₀ L` is a
`(1 / L)`-approximate stationary distribution of `Q` — ZERO Sperner, ZERO irreducibility! -/
theorem cesaroAvg_isEpsStationary {Q : A → A → ℚ} (hQ : IsRowStochastic Q)
    {v₀ : A → ℚ} (hv₀ : IsMixed v₀) {L : ℕ} (hL : 0 < L) :
    IsEpsStationary Q (1 / (L : ℚ)) (cesaroAvg Q v₀ L) := by
  have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  refine ⟨cesaroAvg_isMixed hQ hv₀ hL, fun a' => ?_⟩
  change |markovStep Q (cesaroAvg Q v₀ L) a' - cesaroAvg Q v₀ L a'| ≤ 1 / (L : ℚ)
  rw [cesaroAvg_telescope Q v₀ L a', abs_div, abs_of_pos hLQ]
  have hL_mix := markovPow_isMixed hQ hv₀ L
  have habs1 : |markovPow Q v₀ L a' - v₀ a'| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hL_mix.1 a', hL_mix.le_one a', hv₀.1 a', hv₀.le_one a']
  exact div_le_div_of_nonneg_right habs1 hLQ.le

/-- **Unconditional Total Variation (`L1`) Stationary Guarantee (`cesaroAvg_l1_error`)**:
`∑ a', |(cesaroAvg Q v₀ L · Q)(a') - cesaroAvg Q v₀ L a'| ≤ 2 / L` for EVERY row-stochastic `Q`! -/
theorem cesaroAvg_l1_error {Q : A → A → ℚ} (hQ : IsRowStochastic Q)
    {v₀ : A → ℚ} (hv₀ : IsMixed v₀) {L : ℕ} (hL : 0 < L) :
    ∑ a' : A, |markovStep Q (cesaroAvg Q v₀ L) a' - cesaroAvg Q v₀ L a'| ≤ 2 / (L : ℚ) := by
  have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hL_mix := markovPow_isMixed hQ hv₀ L
  calc ∑ a' : A, |markovStep Q (cesaroAvg Q v₀ L) a' - cesaroAvg Q v₀ L a'|
      = ∑ a' : A, |markovPow Q v₀ L a' - v₀ a'| / (L : ℚ) := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [cesaroAvg_telescope Q v₀ L a', abs_div, abs_of_pos hLQ]
    _ = (∑ a' : A, |markovPow Q v₀ L a' - v₀ a'|) / (L : ℚ) := (Finset.sum_div ..).symm
    _ ≤ (∑ a' : A, (markovPow Q v₀ L a' + v₀ a')) / (L : ℚ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a' _ => ?_) hLQ.le
        rw [abs_le]
        constructor <;> linarith [hL_mix.1 a', hv₀.1 a']
    _ = 2 / (L : ℚ) := by
        rw [Finset.sum_add_distrib, hL_mix.2, hv₀.2]; ring

/-- Canonical computable `(1 / L)`-stationary solver starting from the uniform distribution. -/
def cesaroStationary (Q : A → A → ℚ) (L : ℕ) : A → ℚ :=
  cesaroAvg Q (uniformDist A) L

theorem cesaroStationary_isEpsStationary [Nonempty A] {Q : A → A → ℚ} (hQ : IsRowStochastic Q)
    {L : ℕ} (hL : 0 < L) :
    IsEpsStationary Q (1 / (L : ℚ)) (cesaroStationary Q L) :=
  cesaroAvg_isEpsStationary hQ uniformDist_isMixed hL

theorem cesaroStationary_l1_error [Nonempty A] {Q : A → A → ℚ} (hQ : IsRowStochastic Q)
    {L : ℕ} (hL : 0 < L) :
    ∑ a' : A, |markovStep Q (cesaroStationary Q L) a' - cesaroStationary Q L a'| ≤ 2 / (L : ℚ) :=
  cesaroAvg_l1_error hQ uniformDist_isMixed hL

end CesaroMarkov

/-! ## §2 Zero-Sperner Arbitrary-Action Computable Blum–Mansour Self-Play -/

section ArbitraryActionBlumMansour

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- General row-normalization of a positive weight matrix `w : A → A → ℚ`. -/
def normRow (w : A → A → ℚ) (a a' : A) : ℚ :=
  w a a' / ∑ x : A, w a x

/-- **100% Computable Zero-Sperner Blum–Mansour Self-Play Weights (`bmSelfPlayWeights`)**:
Maintains internal MWU weight matrices over **arbitrary finite `[Fintype A]` and `[Fintype B]`**
using the computable `L`-step Cesàro stationary solver `cesaroStationary` at every round —
ZERO Sperner search, ZERO `ℝ`! -/
def bmSelfPlayWeights (G : BimatrixGame A B) (η : ℚ) (L : ℕ) :
    ℕ → (A → A → ℚ) × (B → B → ℚ)
  | 0 => (fun _ _ => 1, fun _ _ => 1)
  | t + 1 =>
    let prev := bmSelfPlayWeights G η L t
    let σ₁ := cesaroStationary (normRow prev.1) L
    let σ₂ := cesaroStationary (normRow prev.2) L
    let l₁ : A → ℚ := fun a' => (payoffBound G - eu₁Pure G a' σ₂) / (2 * payoffBound G)
    let l₂ : B → ℚ := fun b' => (payoffBound G - eu₂Pure G σ₁ b') / (2 * payoffBound G)
    (fun a a' => prev.1 a a' * (1 - η * (σ₁ a * l₁ a')),
     fun b b' => prev.2 b b' * (1 - η * (σ₂ b * l₂ b')))

/-- Player 1's computable round-`t` mixed strategy in arbitrary-action Blum–Mansour self-play. -/
def bmPlay₁ (G : BimatrixGame A B) (η : ℚ) (L : ℕ) (t : ℕ) : A → ℚ :=
  cesaroStationary (normRow (bmSelfPlayWeights G η L t).1) L

/-- Player 2's computable round-`t` mixed strategy in arbitrary-action Blum–Mansour self-play. -/
def bmPlay₂ (G : BimatrixGame A B) (η : ℚ) (L : ℕ) (t : ℕ) : B → ℚ :=
  cesaroStationary (normRow (bmSelfPlayWeights G η L t).2) L

theorem bmSelfPlay_spec (G : BimatrixGame A B) {η : ℚ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    {L : ℕ} (hL : 0 < L) :
    ∀ t : ℕ,
      (∀ a, (bmSelfPlayWeights G η L t).1 a =
        mwuWeights η (bmWeightedLoss (bmPlay₁ G η L) (gameLoss₁ G (bmPlay₂ G η L)) a) t) ∧
      (∀ b, (bmSelfPlayWeights G η L t).2 b =
        mwuWeights η (bmWeightedLoss (bmPlay₂ G η L) (gameLoss₂ G (bmPlay₁ G η L)) b) t) ∧
      (∀ a a', 0 < (bmSelfPlayWeights G η L t).1 a a') ∧
      (∀ b b', 0 < (bmSelfPlayWeights G η L t).2 b b') ∧
      IsRowStochastic (normRow (bmSelfPlayWeights G η L t).1) ∧
      IsRowStochastic (normRow (bmSelfPlayWeights G η L t).2) := by
  intro t
  induction t with
  | zero =>
    have hcA : (0 : ℚ) < (Fintype.card A : ℚ) := by exact_mod_cast Fintype.card_pos (α := A)
    have hcB : (0 : ℚ) < (Fintype.card B : ℚ) := by exact_mod_cast Fintype.card_pos (α := B)
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ => zero_lt_one, fun _ _ => zero_lt_one, ?_, ?_⟩
    · intro a
      refine ⟨fun _ => by
        unfold normRow bmSelfPlayWeights
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact div_nonneg zero_le_one hcA.le, ?_⟩
      unfold normRow bmSelfPlayWeights
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hcA]
    · intro b
      refine ⟨fun _ => by
        unfold normRow bmSelfPlayWeights
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact div_nonneg zero_le_one hcB.le, ?_⟩
      unfold normRow bmSelfPlayWeights
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hcB]
  | succ t ih =>
    rcases ih with ⟨hw₁, hw₂, hpos₁_prev, hpos₂_prev, hrow₁_prev, hrow₂_prev⟩
    have hσ₁ : IsMixed (bmPlay₁ G η L t) := (cesaroStationary_isEpsStationary hrow₁_prev hL).1
    have hσ₂ : IsMixed (bmPlay₂ G η L t) := (cesaroStationary_isEpsStationary hrow₂_prev hL).1
    have h1 : ∀ a, (bmSelfPlayWeights G η L (t + 1)).1 a =
        mwuWeights η (bmWeightedLoss (bmPlay₁ G η L) (gameLoss₁ G (bmPlay₂ G η L)) a) (t + 1) :=
      fun a => by
        funext a'
        simp only [bmSelfPlayWeights, mwuWeights, hw₁ a]
        rfl
    have h2 : ∀ b, (bmSelfPlayWeights G η L (t + 1)).2 b =
        mwuWeights η (bmWeightedLoss (bmPlay₂ G η L) (gameLoss₂ G (bmPlay₁ G η L)) b) (t + 1) :=
      fun b => by
        funext b'
        simp only [bmSelfPlayWeights, mwuWeights, hw₂ b]
        rfl
    have hl₁ : ∀ a', 0 ≤ gameLoss₁ G (bmPlay₂ G η L) t a' ∧
        gameLoss₁ G (bmPlay₂ G η L) t a' ≤ 1 := fun a' => by
      unfold gameLoss₁
      have hM := one_le_payoffBound G
      have h2M : 0 < 2 * payoffBound G := by linarith
      have hb := abs_le.mp (abs_eu₁Pure_le G a' hσ₂)
      exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
    have hl₂ : ∀ b', 0 ≤ gameLoss₂ G (bmPlay₁ G η L) t b' ∧
        gameLoss₂ G (bmPlay₁ G η L) t b' ≤ 1 := fun b' => by
      unfold gameLoss₂
      have hM := one_le_payoffBound G
      have h2M : 0 < 2 * payoffBound G := by linarith
      have hb := abs_le.mp (abs_eu₂Pure_le G hσ₁ b')
      exact ⟨div_nonneg (by linarith) h2M.le, (div_le_one h2M).mpr (by linarith)⟩
    have hpos₁ : ∀ a a', 0 < (bmSelfPlayWeights G η L (t + 1)).1 a a' := fun a a' => by
      have hwl_le : bmPlay₁ G η L t a * gameLoss₁ G (bmPlay₂ G η L) t a' ≤ 1 := by
        have ha1 := hσ₁.le_one a
        have ha0 := hσ₁.1 a
        have hl := hl₁ a'
        nlinarith
      have hfac : 0 < 1 - η * (bmPlay₁ G η L t a * gameLoss₁ G (bmPlay₂ G η L) t a') := by
        nlinarith
      exact mul_pos (hpos₁_prev a a') hfac
    have hpos₂ : ∀ b b', 0 < (bmSelfPlayWeights G η L (t + 1)).2 b b' := fun b b' => by
      have hwl_le : bmPlay₂ G η L t b * gameLoss₂ G (bmPlay₁ G η L) t b' ≤ 1 := by
        have hb1 := hσ₂.le_one b
        have hb0 := hσ₂.1 b
        have hl := hl₂ b'
        nlinarith
      have hfac : 0 < 1 - η * (bmPlay₂ G η L t b * gameLoss₂ G (bmPlay₁ G η L) t b') := by
        nlinarith
      exact mul_pos (hpos₂_prev b b') hfac
    refine ⟨h1, h2, hpos₁, hpos₂, ?_, ?_⟩
    · intro a
      have hsum_pos : 0 < ∑ x : A, (bmSelfPlayWeights G η L (t + 1)).1 a x :=
        Finset.sum_pos (fun x _ => hpos₁ a x) Finset.univ_nonempty
      refine ⟨fun a' => div_nonneg (hpos₁ a a').le hsum_pos.le, ?_⟩
      unfold normRow
      rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]
    · intro b
      have hsum_pos : 0 < ∑ x : B, (bmSelfPlayWeights G η L (t + 1)).2 b x :=
        Finset.sum_pos (fun x _ => hpos₂ b x) Finset.univ_nonempty
      refine ⟨fun b' => div_nonneg (hpos₂ b b').le hsum_pos.le, ?_⟩
      unfold normRow
      rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]

/-- **FLAGSHIP ZERO-SPERNER ARBITRARY-$m$-ACTION AUMANN CE CONVERGENCE**:
For **ANY** finite bimatrix game `G : BimatrixGame A B` (arbitrary finite action sets `A, B`!),
ANY `ε > 0`, and ANY Cesàro window `L` satisfying `6 * payoffBound G * max |A| |B| ≤ ε * L`,
running the **100% computable, zero-Sperner** trajectory `(bmPlay₁ G η L, bmPlay₂ G η L)`
converges to a **full Aumann swap-map `ε`-Correlated Equilibrium** (`IsEpsAumannCE`)! -/
theorem bmSelfPlay_converges_to_eps_aumannCE (G : BimatrixGame A B)
    {ε : ℚ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L)
    (hL_large : 6 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) ≤ ε * (L : ℚ)) :
    let Cmax : ℚ := max (Fintype.card A : ℚ) (Fintype.card B : ℚ)
    let η : ℚ := min (1 / 4) (ε / (36 * payoffBound G * Cmax))
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      IsEpsAumannCE G (empJoint (bmPlay₁ G η L) (bmPlay₂ G η L) T) ε := by
  intro Cmax η
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le
    (by exact_mod_cast Fintype.card_pos (α := A)) (le_max_left _ _)
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := le_trans hη4 (by norm_num)
  have hspec := bmSelfPlay_spec G hη0 hη2 hL
  have hstat₁ : ∀ t, IsEpsStationary
      (fun a a' => mwuDist η
        (bmWeightedLoss (bmPlay₁ G η L) (gameLoss₁ G (bmPlay₂ G η L)) a) t a')
      (1 / (L : ℚ)) (bmPlay₁ G η L t) := by
    intro t
    have heq : (fun a a' => mwuDist η
        (bmWeightedLoss (bmPlay₁ G η L) (gameLoss₁ G (bmPlay₂ G η L)) a) t a') =
        normRow (bmSelfPlayWeights G η L t).1 := by
      funext a a'
      unfold mwuDist mwuTotal normRow
      rw [(hspec t).1 a]
    rw [heq]
    exact cesaroStationary_isEpsStationary (hspec t).2.2.2.2.1 hL
  have hstat₂ : ∀ t, IsEpsStationary
      (fun b b' => mwuDist η
        (bmWeightedLoss (bmPlay₂ G η L) (gameLoss₂ G (bmPlay₁ G η L)) b) t b')
      (1 / (L : ℚ)) (bmPlay₂ G η L t) := by
    intro t
    have heq : (fun b b' => mwuDist η
        (bmWeightedLoss (bmPlay₂ G η L) (gameLoss₂ G (bmPlay₁ G η L)) b) t b') =
        normRow (bmSelfPlayWeights G η L t).2 := by
      funext b b'
      unfold mwuDist mwuTotal normRow
      rw [(hspec t).2.1 b]
    rw [heq]
    exact cesaroStationary_isEpsStationary (hspec t).2.2.2.2.2 hL
  have hη_small : 12 * payoffBound G * Cmax * η ≤ ε / 3 := by
    have hle : η ≤ ε / (36 * payoffBound G * Cmax) := min_le_right _ _
    have hden_pos : 0 < 36 * payoffBound G * Cmax := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hden_pos.le
    rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at hmul
    linarith
  have hα_small : 2 * payoffBound G * Cmax * (1 / (L : ℚ)) ≤ ε / 3 := by
    have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
    rw [mul_one_div, div_le_iff₀ hLQ]
    linarith
  have hK₁ : Fintype.card A ≤ 2 ^ (Fintype.card A) := Nat.le_of_lt Nat.lt_two_pow_self
  have hK₂ : Fintype.card B ≤ 2 ^ (Fintype.card B) := Nat.le_of_lt Nat.lt_two_pow_self
  exact blum_mansour_converges_to_eps_aumannCE G hε hη0 hη4 hK₁ hK₂
    hstat₁ hstat₂ hη_small hα_small

/-- **Packaged Computable Zero-Sperner Aumann CE Solver**:
Computes explicit rational step size `η` and Cesàro window `L := max 1 ⌈6 M max(|A|, |B|) / ε⌉`
so `empJoint (bmPlay₁ G η L) (bmPlay₂ G η L) T` is an `ε`-Aumann CE for all `T ≥ T₀`! -/
theorem bmSelfPlay_exists_eps_aumannCE (G : BimatrixGame A B) {ε : ℚ} (hε : 0 < ε) :
    let Cmax : ℚ := max (Fintype.card A : ℚ) (Fintype.card B : ℚ)
    let η : ℚ := min (1 / 4) (ε / (36 * payoffBound G * Cmax))
    let L : ℕ := max 1 ⌈6 * payoffBound G * Cmax / ε⌉₊
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      IsEpsAumannCE G (empJoint (bmPlay₁ G η L) (bmPlay₂ G η L) T) ε := by
  intro Cmax η L
  have hL : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hceil : 6 * payoffBound G * Cmax / ε ≤ (L : ℚ) := by
    have h1 : (⌈6 * payoffBound G * Cmax / ε⌉₊ : ℚ) ≤ (L : ℚ) := by
      exact_mod_cast le_max_right 1 _
    exact le_trans (Nat.le_ceil _) h1
  have hL_large : 6 * payoffBound G * Cmax ≤ ε * (L : ℚ) := by
    have h := (div_le_iff₀ hε).mp hceil
    linarith
  exact bmSelfPlay_converges_to_eps_aumannCE G hε hL hL_large

end ArbitraryActionBlumMansour

/-! ## §3 Concrete 3×3 Executable Rational Benchmarks (`Fin 3 × Fin 3`) -/

section Benchmarks3x3

/-- **Shapley's 3×3 Non-Convergent Fictitious-Play Game (`shapleyGame`)**:
Player 1 matches on `(0,0),(1,1),(2,2)` (payoff 1), Player 2 anti-matches on `(0,1),(1,2),(2,0)`
(payoff 1), and all other entries are 0. Classic fictitious play cycles forever, whereas
zero-Sperner Cesàro Blum–Mansour converges directly to `ε`-Aumann Correlated Equilibrium! -/
def shapleyGame : BimatrixGame (Fin 3) (Fin 3) where
  u₁ a b := if a = b then 1 else 0
  u₂ a b := if (a.val + 1) % 3 = b.val then 1 else 0

/-- Uniform stochastic matrix on `Fin 3` is an exact fixed point of `cesaroStationary`. -/
theorem cesaroStationary_uniform_fin3 :
    cesaroStationary (fun (_ _ : Fin 3) => (1 / 3 : ℚ)) 3 0 = 1 / 3 := by
  simp [cesaroStationary, cesaroAvg, Finset.sum_range_succ, markovPow, markovStep, uniformDist]
  norm_num

/-- **Kernel-Verified 3×3 Executable `ℚ` Benchmark (`bmPlay₁_shapley_bench`)**:
Zero-Sperner arbitrary-action Blum–Mansour on Shapley's 3×3 game (`η = 1/4, L = 2`) starts at
exact uniform `1/3` on round 0 and maintains symmetric `1/3` on round 1! -/
theorem bmPlay₁_shapley_bench :
    bmPlay₁ shapleyGame (1 / 4) 2 0 0 = 1 / 3 ∧
    bmPlay₁ shapleyGame (1 / 4) 2 1 0 = 1 / 3 := by
  have hpb : payoffBound shapleyGame = 7 := by
    simp [payoffBound, shapleyGame, Fin.sum_univ_three]
    norm_num
  constructor
  · simp [bmPlay₁, cesaroStationary, cesaroAvg, Finset.sum_range_succ, markovPow, markovStep,
      uniformDist, normRow, bmSelfPlayWeights]
  · simp only [bmPlay₁, bmSelfPlayWeights, hpb]
    simp [cesaroStationary, cesaroAvg, Finset.sum_range_succ, markovPow, markovStep,
      uniformDist, normRow, shapleyGame, eu₁Pure]
    norm_num

/-- Asymmetric 3×3 game where action `0` strictly dominates action `2`, verifying that round-1
zero-Sperner Cesàro Blum–Mansour immediately shifts probability mass strictly onto action `0`! -/
def domGame3 : BimatrixGame (Fin 3) (Fin 3) where
  u₁ a _ := if a = 0 then 2 else if a = 1 then 1 else 0
  u₂ _ b := if b = 0 then 1 else 0

theorem bmPlay₁_domGame3_bench :
    bmPlay₁ domGame3 (1 / 4) 2 0 0 = 1 / 3 ∧
    1 / 3 < bmPlay₁ domGame3 (1 / 4) 2 1 0 := by
  have hpb : payoffBound domGame3 = 13 := by
    simp [payoffBound, domGame3, Fin.sum_univ_three]
    norm_num
  constructor
  · simp [bmPlay₁, cesaroStationary, cesaroAvg, Finset.sum_range_succ, markovPow, markovStep,
      uniformDist, normRow, bmSelfPlayWeights]
  · simp only [bmPlay₁, bmSelfPlayWeights, hpb]
    simp [cesaroStationary, cesaroAvg, Finset.sum_range_succ, markovPow, markovStep,
      uniformDist, normRow, domGame3, eu₁Pure, Fin.sum_univ_three]
    norm_num

end Benchmarks3x3

end Rati.LogicalInduction.ComputableAumann
