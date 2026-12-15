/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.Sperner
import Rati.LogicalInduction.ReflectiveOracle

/-!
# Constructive `ℝ`-Free Gale–Nikaido–Debreu, Farkas/Separation, & FTC Oracle → Nash

This module implements items **#4** and **#6** of §2.6 of `docs/MODAL_AND_LI_DIRECTIONS.md`,
**100% `ℝ`-free over `ℚ`**:

## Main Results

1. **§1 Constructive `ℝ`-Free Gale–Nikaido–Debreu (Walrasian Market Clearing) over `ℚ` (#6a)**:
   * **`gale_nikaido_debreu_rat`**: For any `L`-Lipschitz excess-demand map `z : Δ^d → ℚ^{d+1}`
     bounded by `|z p i| ≤ M` and satisfying **Walras's Law** (`∑ i, p i * z p i ≤ 0`), for
     every rational `ε > 0` there exists a rational market-clearing price vector `p* ∈ Δ^d` with
     `∀ i, z p* i ≤ ε`!
   * Proved directly from `Rati.Math.Sperner.approx_brouwer_simplex_rat` via the excess-demand
     update `F p i = (p i + max 0 (z p i)) / (1 + ∑ j, max 0 (z p j))` and the exact quadratic
     excess-demand bound `gnd_gain_sq_le_of_approx_fix`.

2. **§2 Constructive `ℝ`-Free Approximate Ville, Farkas, & Polytope Separation over `ℚ` (#6b)**:
   * **`approx_ville_alternative_rat`**: For any finite rational matrix `A : I → J → ℚ` and `ε > 0`,
     either `∃ x ∈ Δ_I, ∀ j, -ε ≤ ∑ i, x i * A i j` or `∃ y ∈ Δ_J, ∀ i, ∑ j, y j * A i j < 0`.
   * **`approx_farkas_rat`**: Approximate affine Farkas' Lemma (`b j - ε ≤ ∑ i, x i * A i j` vs.
     strictly separating dual `y ∈ Δ_J` with `∑ j, y j * A i j < ∑ j, y j * b j`).
   * **`approx_polytope_separation_rat`**: Constructive `ℝ`-free Separating Hyperplane Theorem
     for finite rational polytopes: either `q` lies within `ℓ_∞`-distance `ε` of `conv(P)`, or
     there exists an `ℓ_1`-normalized rational functional `w : J → ℚ` strictly separating `q`
     from every vertex `P i`!

3. **§3 Fallenstein–Taylor–Christiano Reduction (`OracleProg` → Nash) & Reflective Payor (#4)**:
   * **Reflective Payor Uniqueness Collapse**: Contrasts `reflFairBotArena_continuum_fixed` (every
     `(c, c)` for `c ∈ [0, 1]` is an exact `0`-reflective oracle!) with **`reflPayorArena`**
     (`flip p (ret true) (query other ...)`): for ANY `0 < p ≤ 1`, every `ε`-reflective oracle
     satisfies **`1 - ε / p ≤ O true ∧ 1 - ε / p ≤ O false`** (`reflPayorArena_approx_near_one`),
     uniquely collapsing to `(1, 1)` at `ε = 0` (`reflPayorArena_unique_one`)!
   * **Threshold-Oracle Probability Estimator (`oracleEst`) & `OracleProg` Realization**:
     Proves `abs_oracleEst_sub_le` (`|oracleEst K O q - prob O q| ≤ δ + 1 / K + γ` for any
     `(δ, γ)`-threshold oracle on the `K`-grid) and realizes `oracleEst` directly as a concrete
     probabilistic oracle program `estProg K q : OracleProg (Q × Fin K)` (`estProg_eval`).
   * **`ftc_threshold_oracle_br_is_nash`** & **`ftc_oracle_nash_exists_rat`**: The foundational
     Fallenstein–Taylor–Christiano (2015) reduction — any `(δ, γ)`-threshold reflective oracle
     paired with `ε_br`-best-response play against `oracleEst` automatically yields an `ε`-Nash
     equilibrium of ANY finite 2-player rational game `G`, and such a rational threshold oracle +
     equilibrium profile exists for every `ε > 0`!
-/

namespace Rati.LogicalInduction.Foundations

open scoped BigOperators
open Rati.Math Rati.Math.Sperner Rati.LogicalInduction Rati.LogicalInduction.ReflectiveOracle

/-! ## §1 Constructive `ℝ`-Free Gale–Nikaido–Debreu (Walrasian Market Clearing) over `ℚ` -/

section GaleNikaidoDebreu

/-- Positive excess-demand update `gndMap z p i = (p i + max 0 (z p i)) / (1 + ∑ j, max 0 (z p j))`
on the unit simplex `Δ^d`. -/
def gndMap {d : ℕ} (z : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ))
    (p : Fin (d + 1) → ℚ) (i : Fin (d + 1)) : ℚ :=
  (p i + max 0 (z p i)) / (1 + ∑ j : Fin (d + 1), max 0 (z p j))

theorem gndMap_inSimplex {d : ℕ} (z : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ))
    {p : Fin (d + 1) → ℚ} (hp : InSimplex p) :
    InSimplex (gndMap z p) := by
  have hgnn : ∀ j, 0 ≤ max 0 (z p j) := fun _ => le_max_left 0 _
  have hsum_nn : 0 ≤ ∑ j : Fin (d + 1), max 0 (z p j) := Finset.sum_nonneg fun j _ => hgnn j
  have hden_pos : 0 < 1 + ∑ j : Fin (d + 1), max 0 (z p j) := by linarith
  refine ⟨fun i => div_nonneg (add_nonneg (hp.1 i) (hgnn i)) hden_pos.le, ?_⟩
  unfold gndMap
  rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, div_self (ne_of_gt hden_pos)]

theorem gndMap_lip {d : ℕ} (z : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ))
    {L : ℚ}
    (hz_lip : ∀ p₁ p₂, InSimplex p₁ → InSimplex p₂ → ∀ δ : ℚ,
      (∀ i, |p₁ i - p₂ i| ≤ δ) → ∀ i, |z p₁ i - z p₂ i| ≤ L * δ)
    {p₁ p₂ : Fin (d + 1) → ℚ} (hp₁ : InSimplex p₁) (hp₂ : InSimplex p₂)
    {δ : ℚ} (hδ : ∀ i, |p₁ i - p₂ i| ≤ δ) (i : Fin (d + 1)) :
    |gndMap z p₁ i - gndMap z p₂ i| ≤ (1 + (1 + ((d + 1 : ℕ) : ℚ)) * L) * δ := by
  have hglip : ∀ j, |max 0 (z p₁ j) - max 0 (z p₂ j)| ≤ L * δ := fun j =>
    le_trans (abs_max_zero_sub_le _ _) (hz_lip p₁ p₂ hp₁ hp₂ δ hδ j)
  set n₁ := p₁ i + max 0 (z p₁ i)
  set n₂ := p₂ i + max 0 (z p₂ i)
  set d₁ := 1 + ∑ j : Fin (d + 1), max 0 (z p₁ j)
  set d₂ := 1 + ∑ j : Fin (d + 1), max 0 (z p₂ j)
  have hgnn₁ : ∀ j, 0 ≤ max 0 (z p₁ j) := fun _ => le_max_left 0 _
  have hgnn₂ : ∀ j, 0 ≤ max 0 (z p₂ j) := fun _ => le_max_left 0 _
  have hd₁ : 1 ≤ d₁ := by
    have : 0 ≤ ∑ j : Fin (d + 1), max 0 (z p₁ j) := Finset.sum_nonneg fun j _ => hgnn₁ j
    linarith
  have hd₂ : 1 ≤ d₂ := by
    have : 0 ≤ ∑ j : Fin (d + 1), max 0 (z p₂ j) := Finset.sum_nonneg fun j _ => hgnn₂ j
    linarith
  have hp₂_le1 : p₂ i ≤ 1 := by
    have h1 : p₂ i ≤ ∑ j : Fin (d + 1), p₂ j :=
      Finset.single_le_sum (fun j _ => hp₂.1 j) (Finset.mem_univ i)
    linarith [hp₂.2]
  have hn₂_nn : 0 ≤ n₂ := add_nonneg (hp₂.1 i) (hgnn₂ i)
  have hn₂_le : n₂ ≤ d₂ := by
    have hg_le : max 0 (z p₂ i) ≤ ∑ j : Fin (d + 1), max 0 (z p₂ j) :=
      Finset.single_le_sum (fun j _ => hgnn₂ j) (Finset.mem_univ i)
    linarith
  have hnum : |n₁ - n₂| ≤ δ + L * δ := by
    have hsub : n₁ - n₂ = (p₁ i - p₂ i) + (max 0 (z p₁ i) - max 0 (z p₂ i)) := by
      dsimp [n₁, n₂]; ring
    rw [hsub]
    exact le_trans (abs_add_le _ _) (add_le_add (hδ i) (hglip i))
  have hden : |d₁ - d₂| ≤ ((d + 1 : ℕ) : ℚ) * (L * δ) := by
    have hsub : d₁ - d₂ = ∑ j : Fin (d + 1), (max 0 (z p₁ j) - max 0 (z p₂ j)) := by
      dsimp [d₁, d₂]; rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    calc |∑ j : Fin (d + 1), (max 0 (z p₁ j) - max 0 (z p₂ j))|
        ≤ ∑ j : Fin (d + 1), |max 0 (z p₁ j) - max 0 (z p₂ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (d + 1), (L * δ) := Finset.sum_le_sum fun j _ => hglip j
      _ = ((d + 1 : ℕ) : ℚ) * (L * δ) := by simp
  have hmain := abs_div_sub_div_le (n₁ := n₁) (n₂ := n₂) (d₁ := d₁) (d₂ := d₂)
    hn₂_nn hn₂_le hd₁ hd₂
  change |n₁ / d₁ - n₂ / d₂| ≤ _
  have hrhs : δ + L * δ + ((d + 1 : ℕ) : ℚ) * (L * δ) =
      (1 + (1 + ((d + 1 : ℕ) : ℚ)) * L) * δ := by ring
  linarith

/-- Quantitative quadratic excess-demand bound at a `γ`-approximate fixed point of `gndMap` under
Walras's law `∑ i, p i * z p i ≤ 0`. -/
theorem gnd_gain_sq_le_of_approx_fix {d : ℕ}
    (z : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ))
    {p : Fin (d + 1) → ℚ} (hp : InSimplex p)
    (hwalras : ∑ i : Fin (d + 1), p i * z p i ≤ 0)
    {M : ℚ} (hM : 0 ≤ M) (hbound : ∀ i, |z p i| ≤ M)
    {γ : ℚ} (hγ : 0 ≤ γ)
    (hfix : ∀ i, |gndMap z p i - p i| ≤ γ) (i₀ : Fin (d + 1)) :
    (max 0 (z p i₀)) ^ 2 ≤
      γ * (1 + ((d + 1 : ℕ) : ℚ) * M) * (2 * ((d + 1 : ℕ) : ℚ) * M) := by
  set g : Fin (d + 1) → ℚ := fun i => max 0 (z p i)
  set Gsum : ℚ := ∑ i : Fin (d + 1), g i
  have hgnn : ∀ i, 0 ≤ g i := fun _ => le_max_left 0 _
  have hgle : ∀ i, g i ≤ M := fun i => max_le hM (abs_le.mp (hbound i)).2
  have hGsum_nn : 0 ≤ Gsum := Finset.sum_nonneg fun i _ => hgnn i
  have hGsum_le : Gsum ≤ ((d + 1 : ℕ) : ℚ) * M := by
    calc Gsum ≤ ∑ _i : Fin (d + 1), M := Finset.sum_le_sum fun i _ => hgle i
      _ = ((d + 1 : ℕ) : ℚ) * M := by simp
  have hden_pos : 0 < 1 + Gsum := by linarith
  have hstep : ∀ i, |g i - p i * Gsum| ≤ γ * (1 + Gsum) := by
    intro i
    have h1 := hfix i
    have hid : gndMap z p i - p i = (g i - p i * Gsum) / (1 + Gsum) := by
      change (p i + g i) / (1 + Gsum) - p i = (g i - p i * Gsum) / (1 + Gsum)
      field_simp [ne_of_gt hden_pos]; ring
    rw [hid, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos] at h1
    exact h1
  let Ineg := Finset.univ.filter fun i : Fin (d + 1) => z p i ≤ 0
  let Ipos := Finset.univ.filter fun i : Fin (d + 1) => ¬ z p i ≤ 0
  have hg_neg : ∀ i ∈ Ineg, g i = 0 := fun i hi =>
    max_eq_left (Finset.mem_filter.mp hi).2
  have hg_pos : ∀ i ∈ Ipos, g i = z p i := fun i hi =>
    max_eq_right (le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2))
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (d + 1) => z p i ≤ 0) (fun i => p i * z p i)
  have hpos_eq : ∑ i : Fin (d + 1), p i * g i = ∑ i ∈ Ipos, p i * z p i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (d + 1) => z p i ≤ 0) (fun i => p i * g i)]
    have h1 : ∑ i ∈ Ineg, p i * g i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hg_neg i hi, mul_zero]
    have h2 : ∑ i ∈ Ipos, p i * g i = ∑ i ∈ Ipos, p i * z p i :=
      Finset.sum_congr rfl fun i hi => by rw [hg_pos i hi]
    change (∑ i ∈ Ineg, p i * g i) + (∑ i ∈ Ipos, p i * g i) = _
    rw [h1, zero_add, h2]
  have hsum_le_neg : ∑ i : Fin (d + 1), p i * g i ≤ M * ∑ i ∈ Ineg, p i := by
    have hle1 : ∑ i : Fin (d + 1), p i * g i ≤ ∑ i ∈ Ineg, p i * (-z p i) := by
      have hneg : ∑ i ∈ Ineg, p i * (-z p i) = -(∑ i ∈ Ineg, p i * z p i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpos_eq, hneg]
      change (∑ i ∈ Ipos, p i * z p i) ≤ -(∑ i ∈ Ineg, p i * z p i)
      linarith [hsplit, hwalras]
    refine le_trans hle1 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := (abs_le.mp (hbound i)).1
    have hpnn := hp.1 i
    nlinarith
  have hupper : Gsum * ∑ i : Fin (d + 1), p i * g i ≤
      M * ((d + 1 : ℕ) : ℚ) * (γ * (1 + Gsum)) := by
    have hwG : Gsum * ∑ i ∈ Ineg, p i ≤ ((d + 1 : ℕ) : ℚ) * (γ * (1 + Gsum)) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ Ineg, Gsum * p i
          ≤ ∑ _i ∈ Ineg, (γ * (1 + Gsum)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := (abs_le.mp (hstep i)).1
            rw [hg_neg i hi] at h1
            linarith
        _ = (Ineg.card : ℚ) * (γ * (1 + Gsum)) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((d + 1 : ℕ) : ℚ) * (γ * (1 + Gsum)) := by
            have hcard : (Ineg.card : ℚ) ≤ ((d + 1 : ℕ) : ℚ) := by
              have hle : Ineg.card ≤ Fintype.card (Fin (d + 1)) := Finset.card_le_univ Ineg
              rw [Fintype.card_fin] at hle
              exact_mod_cast hle
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    calc Gsum * ∑ i : Fin (d + 1), p i * g i
        ≤ Gsum * (M * ∑ i ∈ Ineg, p i) := mul_le_mul_of_nonneg_left hsum_le_neg hGsum_nn
      _ = M * (Gsum * ∑ i ∈ Ineg, p i) := by ring
      _ ≤ M * (((d + 1 : ℕ) : ℚ) * (γ * (1 + Gsum))) := mul_le_mul_of_nonneg_left hwG hM
      _ = M * ((d + 1 : ℕ) : ℚ) * (γ * (1 + Gsum)) := by ring
  have hlower : (∑ i : Fin (d + 1), (g i) ^ 2) - γ * (1 + Gsum) * Gsum ≤
      Gsum * ∑ i : Fin (d + 1), p i * g i := by
    have hrew : Gsum * ∑ i : Fin (d + 1), p i * g i = ∑ i : Fin (d + 1), g i * (p i * Gsum) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    have hterm : ∑ i : Fin (d + 1), ((g i) ^ 2 - γ * (1 + Gsum) * g i) ≤
        ∑ i : Fin (d + 1), g i * (p i * Gsum) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := (abs_le.mp (hstep i)).2
      have hnn := hgnn i
      nlinarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hterm
    exact hterm
  have hsq_sum : ∑ i : Fin (d + 1), (g i) ^ 2 ≤
      γ * (1 + Gsum) * (Gsum + ((d + 1 : ℕ) : ℚ) * M) := by linarith
  have hsq_i0 : (g i₀) ^ 2 ≤ ∑ i : Fin (d + 1), (g i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (g i)) (Finset.mem_univ i₀)
  have hmon : γ * (1 + Gsum) * (Gsum + ((d + 1 : ℕ) : ℚ) * M) ≤
      γ * (1 + ((d + 1 : ℕ) : ℚ) * M) * (2 * ((d + 1 : ℕ) : ℚ) * M) := by
    have h1 : 1 + Gsum ≤ 1 + ((d + 1 : ℕ) : ℚ) * M := by linarith
    have h2 : Gsum + ((d + 1 : ℕ) : ℚ) * M ≤ 2 * ((d + 1 : ℕ) : ℚ) * M := by linarith
    have h3 : (1 + Gsum) * (Gsum + ((d + 1 : ℕ) : ℚ) * M) ≤
        (1 + ((d + 1 : ℕ) : ℚ) * M) * (2 * ((d + 1 : ℕ) : ℚ) * M) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc γ * (1 + Gsum) * (Gsum + ((d + 1 : ℕ) : ℚ) * M)
        = γ * ((1 + Gsum) * (Gsum + ((d + 1 : ℕ) : ℚ) * M)) := by ring
      _ ≤ γ * ((1 + ((d + 1 : ℕ) : ℚ) * M) * (2 * ((d + 1 : ℕ) : ℚ) * M)) :=
          mul_le_mul_of_nonneg_left h3 hγ
      _ = γ * (1 + ((d + 1 : ℕ) : ℚ) * M) * (2 * ((d + 1 : ℕ) : ℚ) * M) := by ring
  exact le_trans hsq_i0 (le_trans hsq_sum hmon)

/-- **FLAGSHIP CONSTRUCTIVE `ℝ`-FREE GALE–NIKAIDO–DEBREU (WALRASIAN MARKET CLEARING) THEOREM
OVER `ℚ`**:
For ANY `L`-Lipschitz (`0 ≤ L`), `M`-bounded (`0 ≤ M`) excess-demand map `z : Δ^d → ℚ^{d+1}`
satisfying **Walras's Law** (`∀ p ∈ Δ^d, ∑ i, p i * z p i ≤ 0`) and ANY rational tolerance
`ε > 0`, there exists a rational market-clearing price vector `p* ∈ Δ^d` with
`∀ i, z p* i ≤ ε`! -/
theorem gale_nikaido_debreu_rat (d : ℕ)
    (z : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ))
    (hwalras : ∀ p, InSimplex p → ∑ i : Fin (d + 1), p i * z p i ≤ 0)
    (M : ℚ) (hbound : ∀ p, InSimplex p → ∀ i, |z p i| ≤ M)
    (L : ℚ) (hL : 0 ≤ L)
    (hz_lip : ∀ p₁ p₂, InSimplex p₁ → InSimplex p₂ → ∀ δ : ℚ,
      (∀ i, |p₁ i - p₂ i| ≤ δ) → ∀ i, |z p₁ i - z p₂ i| ≤ L * δ)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ pStar : Fin (d + 1) → ℚ, InSimplex pStar ∧ ∀ i : Fin (d + 1), z pStar i ≤ ε := by
  set M' : ℚ := max 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hbound' : ∀ p, InSimplex p → ∀ i, |z p i| ≤ M' := fun p hp i =>
    le_trans (hbound p hp i) (le_max_right 1 M)
  set C : ℚ := (1 + ((d + 1 : ℕ) : ℚ) * M') * (2 * ((d + 1 : ℕ) : ℚ) * M')
  have hd_pos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := by positivity
  have hC_pos : 0 < C := by positivity
  set γ : ℚ := ε ^ 2 / C
  have hγ_pos : 0 < γ := div_pos (sq_pos_of_pos hε) hC_pos
  have hLg_nn : 0 ≤ 1 + (1 + ((d + 1 : ℕ) : ℚ)) * L := by positivity
  obtain ⟨pStar, hpStar, hfix⟩ :=
    approx_brouwer_simplex_rat d (gndMap z) (fun p hp => gndMap_inSimplex z hp)
      (1 + (1 + ((d + 1 : ℕ) : ℚ)) * L) hLg_nn
      (fun p₁ p₂ hp₁ hp₂ δ hδ i => gndMap_lip z hz_lip hp₁ hp₂ hδ i) γ hγ_pos
  refine ⟨pStar, hpStar, fun i => ?_⟩
  have hsq := gnd_gain_sq_le_of_approx_fix z hpStar (hwalras pStar hpStar)
    hM'_pos.le (hbound' pStar hpStar) hγ_pos.le hfix i
  have hsq' : (max 0 (z pStar i)) ^ 2 ≤ ε ^ 2 := by
    have heq : γ * (1 + ((d + 1 : ℕ) : ℚ) * M') * (2 * ((d + 1 : ℕ) : ℚ) * M') = ε ^ 2 := by
      dsimp [γ, C]; field_simp [ne_of_gt hC_pos]
    linarith
  have hgle : max 0 (z pStar i) ≤ ε := by
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ max 0 (z pStar i) := le_max_left 0 _
    nlinarith
  exact le_trans (le_max_right 0 (z pStar i)) hgle

end GaleNikaidoDebreu

/-! ## §2 Constructive `ℝ`-Free Approximate Ville, Farkas, & Polytope Separation over `ℚ` -/

section FarkasAndSeparation

/-- **Constructive `ℝ`-Free Approximate Ville's Theorem of the Alternative over `ℚ`**:
For ANY finite rational matrix `A : I → J → ℚ` and ANY `ε > 0`, EITHER:
1. There exists `x ∈ Δ_I` such that `∀ j, -ε ≤ ∑ i, x i * A i j`, OR
2. There exists `y ∈ Δ_J` such that `∀ i, ∑ j, y j * A i j < 0`! -/
theorem approx_ville_alternative_rat {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : I → J → ℚ) {ε : ℚ} (hε : 0 < ε) :
    (∃ x : I → ℚ, IsMixed x ∧ ∀ j : J, -ε ≤ ∑ i : I, x i * A i j) ∨
    (∃ y : J → ℚ, IsMixed y ∧ ∀ i : I, ∑ j : J, y j * A i j < 0) := by
  classical
  obtain ⟨xStar, yStar, hx, hy, h1, h2, _⟩ := minimax_von_neumann_rat A hε
  by_cases hv : -(ε / 2) ≤ eu₁ (zeroSumGame A) xStar yStar
  · left
    refine ⟨xStar, hx, fun j => ?_⟩
    have hj := h2 (pureMixed j) (pureMixed_isMixed j)
    have hrew : eu₁ (zeroSumGame A) xStar (pureMixed j) = ∑ i : I, xStar i * A i j := by
      unfold eu₁ eu₁Pure zeroSumGame pureMixed
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hrew] at hj
    linarith
  · right
    push Not at hv
    refine ⟨yStar, hy, fun i => ?_⟩
    have hi := h1 (pureMixed i) (pureMixed_isMixed i)
    have hrew : eu₁ (zeroSumGame A) (pureMixed i) yStar = ∑ j : J, yStar j * A i j := by
      unfold eu₁ eu₁Pure zeroSumGame pureMixed
      simp
    rw [hrew] at hi
    linarith

/-- **Constructive `ℝ`-Free Approximate Affine Farkas' Lemma over `ℚ`**:
For ANY finite rational matrix `A : I → J → ℚ`, target vector `b : J → ℚ`, and `ε > 0`, EITHER:
1. `∃ x ∈ Δ_I, ∀ j, b j - ε ≤ ∑ i, x i * A i j`, OR
2. `∃ y ∈ Δ_J, ∀ i, ∑ j, y j * A i j < ∑ j, y j * b j`! -/
theorem approx_farkas_rat {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : I → J → ℚ) (b : J → ℚ) {ε : ℚ} (hε : 0 < ε) :
    (∃ x : I → ℚ, IsMixed x ∧ ∀ j : J, b j - ε ≤ ∑ i : I, x i * A i j) ∨
    (∃ y : J → ℚ, IsMixed y ∧ ∀ i : I, ∑ j : J, y j * A i j < ∑ j : J, y j * b j) := by
  rcases approx_ville_alternative_rat (fun i j => A i j - b j) hε with
    ⟨x, hx, hfe⟩ | ⟨y, hy, hsep⟩
  · left
    refine ⟨x, hx, fun j => ?_⟩
    have hj := hfe j
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul] at hj
    linarith
  · right
    refine ⟨y, hy, fun i => ?_⟩
    have hi := hsep i
    simp only [mul_sub, Finset.sum_sub_distrib] at hi
    linarith

/-- **Constructive `ℝ`-Free Separating Hyperplane Theorem for Finite Rational Polytopes over `ℚ`**:
Given a finite family of rational points `P : I → (J → ℚ)`, a target point `q : J → ℚ`, and ANY
`ε > 0`, EITHER:
1. `q` lies within `ℓ_∞`-distance `ε` of `conv(P)` (`∃ x ∈ Δ_I, ∀ j, |∑ i, x i * P i j - q j| ≤ ε`),
   OR
2. There exists an `ℓ_1`-normalized rational linear functional `w : J → ℚ` (`∑ j, |w j| ≤ 1`)
   strictly separating `q` from every vertex `P i` (`∀ i, ∑ j, w j * P i j < ∑ j, w j * q j`)! -/
theorem approx_polytope_separation_rat {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (P : I → J → ℚ) (q : J → ℚ) {ε : ℚ} (hε : 0 < ε) :
    (∃ x : I → ℚ, IsMixed x ∧ ∀ j : J, |∑ i : I, x i * P i j - q j| ≤ ε) ∨
    (∃ w : J → ℚ, (∑ j : J, |w j| ≤ 1) ∧
      ∀ i : I, ∑ j : J, w j * P i j < ∑ j : J, w j * q j) := by
  let M : I → (J ⊕ J) → ℚ := fun i k => match k with
    | Sum.inl j => P i j - q j
    | Sum.inr j => q j - P i j
  rcases approx_ville_alternative_rat M hε with ⟨x, hx, hfe⟩ | ⟨y, hy, hsep⟩
  · left
    refine ⟨x, hx, fun j => ?_⟩
    have hL := hfe (Sum.inl j)
    have hR := hfe (Sum.inr j)
    simp only [M, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul] at hL hR
    rw [abs_le]; constructor <;> linarith
  · right
    let w : J → ℚ := fun j => y (Sum.inl j) - y (Sum.inr j)
    have hnorm : ∑ j : J, |w j| ≤ 1 := by
      have htri : ∀ j : J, |w j| ≤ y (Sum.inl j) + y (Sum.inr j) := fun j => by
        dsimp [w]
        have h1 := hy.1 (Sum.inl j)
        have h2 := hy.1 (Sum.inr j)
        rw [abs_le]; constructor <;> linarith
      calc ∑ j : J, |w j| ≤ ∑ j : J, (y (Sum.inl j) + y (Sum.inr j)) :=
            Finset.sum_le_sum fun j _ => htri j
        _ = ∑ k : J ⊕ J, y k := by rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        _ = 1 := hy.2
    refine ⟨w, hnorm, fun i => ?_⟩
    have hi := hsep i
    rw [Fintype.sum_sum_type] at hi
    have hrew : (∑ j : J, y (Sum.inl j) * M i (Sum.inl j)) +
        (∑ j : J, y (Sum.inr j) * M i (Sum.inr j)) =
        (∑ j : J, w j * P i j) - ∑ j : J, w j * q j := by
      simp only [M, w, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith

end FarkasAndSeparation

/-! ## §3 Fallenstein–Taylor–Christiano Reduction (`OracleProg` → Nash) & Reflective Payor -/

section FTCReductionAndReflectivePayor

/-- **Continuum Non-Uniqueness of Plain Reflective `FairBot`**:
EVERY constant oracle `O ≡ c` for ANY `c ∈ [0, 1]` (in particular both `(0, 0)` and `(1, 1)`) is
an exact `0`-reflective oracle for `reflFairBotArena`! -/
theorem reflFairBotArena_continuum_fixed {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsEpsReflectiveOracle (fun O b => (reflFairBotArena b).eval O) 0 (fun _ => c) := by
  refine ⟨fun _ => ⟨hc0, hc1⟩, fun b => ?_⟩
  cases b <;> simp [reflFairBotArena, OracleProg.eval]

/-- **Reflective `PayorBot` Arena (`reflPayorArena`)**:
Adds an arbitrarily small `p`-cooperation bias (`0 < p ≤ 1`): with probability `p`, unconditionally
cooperate; with probability `1 - p`, query the reflective oracle on whether the opponent
cooperates and mirror that answer! -/
def reflPayorArena (p : ℚ) (hp : 0 ≤ p ∧ p ≤ 1) : Bool → OracleProg Bool
  | true => .flip p hp (.ret true) (.query false (.ret true) (.ret false))
  | false => .flip p hp (.ret true) (.query true (.ret true) (.ret false))

/-- **Quantitative Reflective Payor Collapse (`reflPayorArena_approx_near_one`)**:
Unlike `reflFairBotArena` (which admits the entire `[0, 1]` continuum of fixed points), for ANY
`0 < p ≤ 1`, EVERY `ε`-reflective oracle `O` for `reflPayorArena p` satisfies
`1 - ε / p ≤ O true ∧ 1 - ε / p ≤ O false`! -/
theorem reflPayorArena_approx_near_one {p : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {O : Bool → ℚ} {ε : ℚ}
    (hO : IsEpsReflectiveOracle (fun O b => (reflPayorArena p ⟨hp0.le, hp1⟩ b).eval O) ε O) :
    1 - ε / p ≤ O true ∧ 1 - ε / p ≤ O false := by
  have hT := abs_le.mp (hO.2 true)
  have hF := abs_le.mp (hO.2 false)
  simp only [reflPayorArena, OracleProg.eval, mul_one, mul_zero, add_zero] at hT hF
  -- From `hT.1` and `hF.1`: `1 - O true ≤ (1 - p) * (1 - O false) + ε` and symmetrically!
  have h1 : 1 - O true ≤ (1 - p) * (1 - O false) + ε := by nlinarith [hT.1]
  have h2 : 1 - O false ≤ (1 - p) * (1 - O true) + ε := by nlinarith [hF.1]
  set m := max (1 - O true) (1 - O false)
  have hm1 : 1 - O true ≤ m := le_max_left _ _
  have hm2 : 1 - O false ≤ m := le_max_right _ _
  have hm_le : m ≤ (1 - p) * m + ε := by
    have h1' : 1 - O true ≤ (1 - p) * m + ε := by
      have : (1 - p) * (1 - O false) ≤ (1 - p) * m :=
        mul_le_mul_of_nonneg_left hm2 (by linarith)
      linarith
    have h2' : 1 - O false ≤ (1 - p) * m + ε := by
      have : (1 - p) * (1 - O true) ≤ (1 - p) * m :=
        mul_le_mul_of_nonneg_left hm1 (by linarith)
      linarith
    exact max_le h1' h2'
  have hpm : m ≤ ε / p := (le_div_iff₀ hp0).mpr (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- **Unique Cooperation Fixed Point of Reflective `PayorBot` (`reflPayorArena_unique_one`)**:
At `ε = 0`, mutual cooperation `O ≡ 1` is the **UNIQUE** `0`-reflective oracle for
`reflPayorArena p` (for every `0 < p ≤ 1`)! -/
theorem reflPayorArena_unique_one {p : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (O : Bool → ℚ) :
    IsEpsReflectiveOracle (fun O b => (reflPayorArena p ⟨hp0.le, hp1⟩ b).eval O) 0 O ↔
      (O true = 1 ∧ O false = 1) := by
  constructor
  · intro hO
    have hnear := reflPayorArena_approx_near_one hp0 hp1 hO
    simp only [zero_div, sub_zero] at hnear
    exact ⟨le_antisymm (hO.1 true).2 hnear.1, le_antisymm (hO.1 false).2 hnear.2⟩
  · rintro ⟨hT, hF⟩
    refine ⟨fun b => by cases b <;> simp [hT, hF], fun b => ?_⟩
    cases b <;> simp [reflPayorArena, OracleProg.eval, hT, hF]

/-! ### Fallenstein–Taylor–Christiano Threshold-Oracle Probability Estimator & `OracleProg` -/

/-- Threshold grid `gridThresh K k = (k : ℚ) / (K : ℚ)` on `[0, 1)`. -/
def gridThresh (K : ℕ) (k : Fin K) : ℚ := (k.val : ℚ) / (K : ℚ)

/-- **Riemann-Sum Threshold-Oracle Probability Estimator (`oracleEst`)**:
Estimates `prob O q ∈ [0, 1]` solely from `K` threshold queries `O (q, k)` (`k : Fin K`) via
`(∑ k : Fin K, O (q, k)) / K`! -/
def oracleEst {Q : Type*} (K : ℕ) (O : Q × Fin K → ℚ) (q : Q) : ℚ :=
  (∑ k : Fin K, O (q, k)) / (K : ℚ)

/-- Helper realizing a uniform average over `k = 0, …, m - 1` as a concrete `OracleProg`! -/
private def estProgAux {Q : Type*} (K : ℕ) (q : Q) : (m : ℕ) → (hm : m ≤ K) → OracleProg (Q × Fin K)
  | 0, _ => .ret false
  | 1, hm => .query (q, ⟨0, by omega⟩) (.ret true) (.ret false)
  | m + 2, hm =>
      .flip (1 / ((m + 2 : ℕ) : ℚ))
        ⟨by positivity, by
          have hge : (1 : ℚ) ≤ ((m + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
          exact div_le_one_of_le₀ hge (by positivity)⟩
        (.query (q, ⟨m + 1, by omega⟩) (.ret true) (.ret false))
        (estProgAux K q (m + 1) (by omega))

private theorem estProgAux_eval {Q : Type*} (K : ℕ) (q : Q) (O : Q × Fin K → ℚ) :
    ∀ (m : ℕ) (hm : m ≤ K), 0 < m →
      (estProgAux K q m hm).eval O =
        (∑ i : Fin m, O (q, ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) / (m : ℚ) := by
  intro m hm hpos
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [estProgAux, OracleProg.eval]
    | succ m =>
      have hih := ih (by omega) (Nat.succ_pos m)
      have hm2_pos : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := by positivity
      have hm1_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
      have h1sub : (1 : ℚ) - 1 / ((m + 2 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) := by
        push_cast; field_simp [ne_of_gt hm2_pos]; ring
      change (1 / ((m + 2 : ℕ) : ℚ)) *
          (O (q, ⟨m + 1, by omega⟩) * 1 + (1 - O (q, ⟨m + 1, by omega⟩)) * 0) +
        (1 - 1 / ((m + 2 : ℕ) : ℚ)) * (estProgAux K q (m + 1) (by omega)).eval O = _
      rw [hih, h1sub, mul_one, mul_zero, add_zero]
      have hcancel :
          (((m + 1 : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ)) *
            ((∑ i : Fin (m + 1), O (q, ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)) /
              ((m + 1 : ℕ) : ℚ)) =
          (∑ i : Fin (m + 1), O (q, ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)) /
            ((m + 2 : ℕ) : ℚ) := by
        field_simp [ne_of_gt hm1_pos, ne_of_gt hm2_pos]
      have hsum_rhs : (∑ i : Fin (m + 2), O (q, ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) =
          (∑ i : Fin (m + 1), O (q, ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩)) +
            O (q, ⟨m + 1, by omega⟩) :=
        Fin.sum_univ_castSucc (fun i : Fin (m + 2) => O (q, ⟨i.val, lt_of_lt_of_le i.isLt hm⟩))
      rw [hcancel, hsum_rhs]
      ring

/-- **Concrete `OracleProg` Probability Estimator (`estProg`)**:
Realizes `oracleEst K O q` **IDENTICALLY** as an executable probabilistic oracle program of query
depth `1`! -/
def estProg {Q : Type*} (K : ℕ) (q : Q) : OracleProg (Q × Fin K) :=
  estProgAux K q K le_rfl

theorem estProg_eval {Q : Type*} {K : ℕ} (hK : 0 < K) (q : Q) (O : Q × Fin K → ℚ) :
    (estProg K q).eval O = oracleEst K O q := by
  unfold estProg oracleEst
  exact estProgAux_eval K q O K le_rfl hK

/-- **Riemann-Sum Threshold-Oracle Accuracy Bound (`abs_oracleEst_sub_le`)**:
If `O : Q × Fin K → ℚ` is a `[0, 1]`-valued `(δ, γ)`-threshold oracle for `p ∈ [0, 1]` on
`gridThresh K` (`k / K + δ ≤ p → 1 - γ ≤ O (q, k)` and `p ≤ k / K → O (q, k) ≤ γ`), then:
`|oracleEst K O q - p| ≤ δ + 1 / K + γ`! -/
theorem abs_oracleEst_sub_le {Q : Type*} {K : ℕ} (hK : 0 < K)
    {O : Q × Fin K → ℚ} (hO : IsOracle O) (q : Q)
    {p δ γ : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hhi : ∀ k : Fin K, gridThresh K k + δ ≤ p → 1 - γ ≤ O (q, k))
    (hlo : ∀ k : Fin K, p ≤ gridThresh K k → O (q, k) ≤ γ) :
    |oracleEst K O q - p| ≤ δ + 1 / (K : ℚ) + γ := by
  have hKQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK
  unfold oracleEst
  rw [abs_le]
  constructor
  · -- Lower bound: `p - δ - 1 / K - γ ≤ (∑ k, O (q, k)) / K`.
    have hsum_ge : (K : ℚ) * (p - δ - γ) - 1 ≤ ∑ k : Fin K, O (q, k) := by
      by_cases hpd : p - δ ≤ 0
      · have hsum_nn : 0 ≤ ∑ k : Fin K, O (q, k) := Finset.sum_nonneg fun k _ => (hO (q, k)).1
        have h1 : (K : ℚ) * (p - δ - γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hKQ.le (by linarith)
        linarith
      · push Not at hpd
        -- Every `k` with `(k : ℚ) ≤ K * (p - δ)` satisfies `gridThresh K k + δ ≤ p`!
        let S := Finset.univ.filter fun k : Fin K => (k.val : ℚ) ≤ (K : ℚ) * (p - δ)
        have hS_ge : ((S.card : ℕ) : ℚ) * (1 - γ) ≤ ∑ k : Fin K, O (q, k) := by
          have h1 : ∑ k ∈ S, (1 - γ) ≤ ∑ k ∈ S, O (q, k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkle : (k.val : ℚ) ≤ (K : ℚ) * (p - δ) := (Finset.mem_filter.mp hk).2
            have hth : gridThresh K k + δ ≤ p := by
              unfold gridThresh
              have hdiv : (k.val : ℚ) / (K : ℚ) ≤ p - δ := (div_le_iff₀ hKQ).mpr (by linarith)
              linarith
            exact hhi k hth
          have h2 : ∑ k ∈ S, O (q, k) ≤ ∑ k : Fin K, O (q, k) :=
            Finset.sum_le_univ_sum_of_nonneg fun k => (hO (q, k)).1
          simp only [Finset.sum_const, nsmul_eq_mul] at h1
          exact le_trans h1 h2
        -- Lower-bound `S.card`: `⌊K * (p - δ)⌋₊ ≤ K`, so `K * (p - δ) - 1 ≤ S.card`.
        have hScard : (K : ℚ) * (p - δ) - 1 ≤ (S.card : ℚ) := by
          let m := Nat.floor ((K : ℚ) * (p - δ))
          have hm_le : (m : ℚ) ≤ (K : ℚ) * (p - δ) := Nat.floor_le (by positivity)
          have hm_lt : (K : ℚ) * (p - δ) < (m : ℚ) + 1 := Nat.lt_floor_add_one _
          have hm_leK : m ≤ K := by
            have : (m : ℚ) ≤ (K : ℚ) := by nlinarith
            exact_mod_cast this
          have hsub : (Finset.univ.filter fun k : Fin K => k.val < m) ⊆ S := by
            intro k hk
            have hklt : k.val < m := (Finset.mem_filter.mp hk).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
            have : (k.val : ℚ) ≤ (m : ℚ) := by exact_mod_cast hklt.le
            linarith
          have hcard_lt : (Finset.univ.filter fun k : Fin K => k.val < m).card = m := by
            have heq : (Finset.univ.filter fun k : Fin K => k.val < m) =
                (Finset.range m).attach.map
                  ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm_leK⟩,
                   fun x y h => by
                     ext; exact congrArg Fin.val h⟩ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Subtype.exists]
              constructor
              · intro hkm; exact ⟨k.val, Finset.mem_range.mpr hkm, Fin.ext rfl⟩
              · rintro ⟨x, hx, rfl⟩; exact Finset.mem_range.mp hx
            rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
          have hcm : m ≤ S.card := by
            rw [← hcard_lt]; exact Finset.card_le_card hsub
          have hcmQ : (m : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcm
          linarith
        have hScard_le : (S.card : ℚ) ≤ (K : ℚ) := by
          have : S.card ≤ Fintype.card (Fin K) := Finset.card_le_univ S
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        by_cases hγ1 : γ ≤ 1
        · have h1 : ((K : ℚ) * (p - δ) - 1) * (1 - γ) ≤ (S.card : ℚ) * (1 - γ) :=
            mul_le_mul_of_nonneg_right hScard (by linarith)
          have h2 : (K : ℚ) * (p - δ - γ) - 1 ≤ ((K : ℚ) * (p - δ) - 1) * (1 - γ) := by
            nlinarith
          linarith
        · push Not at hγ1
          have hsum_nn : 0 ≤ ∑ k : Fin K, O (q, k) := Finset.sum_nonneg fun k _ => (hO (q, k)).1
          have hneg : (K : ℚ) * (p - δ - γ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hKQ.le (by linarith)
          linarith
    have hdiv := div_le_div_of_nonneg_right hsum_ge hKQ.le
    have hrew : ((K : ℚ) * (p - δ - γ) - 1) / (K : ℚ) = p - δ - γ - 1 / (K : ℚ) := by
      field_simp [ne_of_gt hKQ]
    linarith
  · -- Upper bound: `(∑ k, O (q, k)) / K ≤ p + δ + 1 / K + γ`.
    have hsum_le : ∑ k : Fin K, O (q, k) ≤ (K : ℚ) * (p + γ) + 1 := by
      let S := Finset.univ.filter fun k : Fin K => (k.val : ℚ) < (K : ℚ) * p
      let T := Finset.univ.filter fun k : Fin K => ¬ (k.val : ℚ) < (K : ℚ) * p
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin K => (k.val : ℚ) < (K : ℚ) * p) (fun k => O (q, k))]
      have hS_le : ∑ k ∈ S, O (q, k) ≤ (S.card : ℚ) := by
        calc ∑ k ∈ S, O (q, k) ≤ ∑ _k ∈ S, (1 : ℚ) := Finset.sum_le_sum fun k _ => (hO (q, k)).2
          _ = (S.card : ℚ) := by simp
      have hT_le : ∑ k ∈ T, O (q, k) ≤ (K : ℚ) * γ := by
        calc ∑ k ∈ T, O (q, k) ≤ ∑ _k ∈ T, γ := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hge : (K : ℚ) * p ≤ (k.val : ℚ) := not_lt.mp (Finset.mem_filter.mp hk).2
              have hth : p ≤ gridThresh K k := by
                unfold gridThresh; exact (le_div_iff₀ hKQ).mpr (by linarith)
              exact hlo k hth
          _ = (T.card : ℚ) * γ := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K : ℚ) * γ := by
              have hcard : (T.card : ℚ) ≤ (K : ℚ) := by
                have : T.card ≤ Fintype.card (Fin K) := Finset.card_le_univ T
                rw [Fintype.card_fin] at this
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hcard hγ
      have hScard_le : (S.card : ℚ) ≤ (K : ℚ) * p + 1 := by
        let m := Nat.floor ((K : ℚ) * p) + 1
        have hsub : S.image (fun k : Fin K => k.val) ⊆ Finset.range m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          have hklt : (k.val : ℚ) < (K : ℚ) * p := (Finset.mem_filter.mp hk).2
          refine Finset.mem_range.mpr ?_
          have hle : k.val ≤ Nat.floor ((K : ℚ) * p) :=
            (Nat.le_floor_iff (by positivity)).mpr hklt.le
          omega
        have hinj : (S.image fun k : Fin K => k.val).card = S.card :=
          Finset.card_image_of_injective S Fin.val_injective
        have hcm : S.card ≤ m := by
          rw [← hinj]
          exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
        have hcmQ : (S.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast hcm
        have hfl : (Nat.floor ((K : ℚ) * p) : ℚ) ≤ (K : ℚ) * p := Nat.floor_le (by positivity)
        have hm_eq : (m : ℚ) = (Nat.floor ((K : ℚ) * p) : ℚ) + 1 := by
          dsimp [m]; push_cast; rfl
        linarith
      change (∑ k ∈ S, O (q, k)) + (∑ k ∈ T, O (q, k)) ≤ (K : ℚ) * (p + γ) + 1
      linarith
    have hdiv := div_le_div_of_nonneg_right hsum_le hKQ.le
    have hrew : ((K : ℚ) * (p + γ) + 1) / (K : ℚ) = p + γ + 1 / (K : ℚ) := by
      field_simp [ne_of_gt hKQ]
    linarith

/-- **Fallenstein–Taylor–Christiano Theorem (`ftc_threshold_oracle_br_is_nash`)**:
If `O : (A ⊕ B) × Fin K → ℚ` is a `(δ, γ)`-threshold reflective oracle for mixed profile
`(σ₁, σ₂)` on `gridThresh K`, and each player plays an `ε_br`-best response to the threshold
oracle's Riemann-sum probability estimates `oracleEst K O`, then `(σ₁, σ₂)` is AUTOMATICALLY an
`(ε_br + 2 * payoffBound G * max |A| |B| * (δ + 1 / K + γ))`-Nash Equilibrium of `G`! -/
theorem ftc_threshold_oracle_br_is_nash {A B : Type*} [Fintype A] [Fintype B]
    (G : BimatrixGame A B) {K : ℕ} (hK : 0 < K)
    {O : (A ⊕ B) × Fin K → ℚ} (hO : IsOracle O)
    {σ₁ : A → ℚ} {σ₂ : B → ℚ} {δ γ ε_br : ℚ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hO_hi₁ : ∀ a (k : Fin K), gridThresh K k + δ ≤ σ₁ a → 1 - γ ≤ O (Sum.inl a, k))
    (hO_lo₁ : ∀ a (k : Fin K), σ₁ a ≤ gridThresh K k → O (Sum.inl a, k) ≤ γ)
    (hO_hi₂ : ∀ b (k : Fin K), gridThresh K k + δ ≤ σ₂ b → 1 - γ ≤ O (Sum.inr b, k))
    (hO_lo₂ : ∀ b (k : Fin K), σ₂ b ≤ gridThresh K k → O (Sum.inr b, k) ≤ γ)
    (hbr₁ : IsEpsBestResponse₁ G (fun b => oracleEst K O (Sum.inr b)) ε_br σ₁)
    (hbr₂ : IsEpsBestResponse₂ G (fun a => oracleEst K O (Sum.inl a)) ε_br σ₂) :
    IsEpsNash G
      (ε_br + 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ) *
        (δ + 1 / (K : ℚ) + γ))
      σ₁ σ₂ := by
  have hacc₁ : ∀ a, |oracleEst K O (Sum.inl a) - σ₁ a| ≤ δ + 1 / (K : ℚ) + γ := fun a =>
    abs_oracleEst_sub_le hK hO (Sum.inl a) (hbr₁.1.1 a) (hbr₁.1.le_one a) hδ hγ
      (hO_hi₁ a) (hO_lo₁ a)
  have hacc₂ : ∀ b, |oracleEst K O (Sum.inr b) - σ₂ b| ≤ δ + 1 / (K : ℚ) + γ := fun b =>
    abs_oracleEst_sub_le hK hO (Sum.inr b) (hbr₂.1.1 b) (hbr₂.1.le_one b) hδ hγ
      (hO_hi₂ b) (hO_lo₂ b)
  exact epsNash_of_accurate_beliefs G hbr₁ hbr₂ hacc₁ hacc₂

/-- **FTC Existence Corollary (`ftc_oracle_nash_exists_rat`)**:
For ANY finite 2-player rational game `G` and ANY `ε > 0`, there exist a grid resolution `K > 0`,
a rational threshold reflective oracle `O : (A ⊕ B) × Fin K → ℚ`, and rational mixed strategies
`(σ₁, σ₂)` that are `(ε / 2)`-best responses to `oracleEst K O` AND form an `ε`-Nash equilibrium
of `G`! -/
theorem ftc_oracle_nash_exists_rat {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : BimatrixGame A B) {ε : ℚ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : 0 < K) (O : (A ⊕ B) × Fin K → ℚ) (σ₁ : A → ℚ) (σ₂ : B → ℚ),
      IsOracle O ∧
      IsEpsBestResponse₁ G (fun b => oracleEst K O (Sum.inr b)) (ε / 2) σ₁ ∧
      IsEpsBestResponse₂ G (fun a => oracleEst K O (Sum.inl a)) (ε / 2) σ₂ ∧
      IsEpsNash G ε σ₁ σ₂ := by
  set C : ℚ := 2 * payoffBound G * max (Fintype.card A : ℚ) (Fintype.card B : ℚ)
  have hM : 1 ≤ payoffBound G := one_le_payoffBound G
  have hC_pos : 0 < C := by
    have hA : (0 : ℚ) < (Fintype.card A : ℚ) := by exact_mod_cast Fintype.card_pos (α := A)
    have hmax : (0 : ℚ) < max (Fintype.card A : ℚ) (Fintype.card B : ℚ) :=
      lt_of_lt_of_le hA (le_max_left _ _)
    positivity
  set η : ℚ := ε / (9 * C)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / η)
  have hK_pos : 0 < K := by
    have : (0 : ℚ) < (K : ℚ) := lt_trans (div_pos zero_lt_one hη_pos) hK_gt
    exact_mod_cast this
  have hKQ_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK_pos
  have hinvK : 1 / (K : ℚ) ≤ η := by
    have h1 : 1 < (K : ℚ) * η := (div_lt_iff₀ hη_pos).mp hK_gt
    exact (div_le_iff₀ hKQ_pos).mpr (by linarith)
  obtain ⟨σ₁, σ₂, hbr₁_exact, hbr₂_exact⟩ := approx_nash_exists_rat G (by linarith : 0 < ε / 6)
  let prob : ((A ⊕ B) × Fin K → ℚ) → (A ⊕ B) → ℚ := fun _ q => match q with
    | Sum.inl a => σ₁ a
    | Sum.inr b => σ₂ b
  obtain ⟨O, hO_in, _, hO_hi, hO_lo⟩ :=
    threshold_reflective_oracle_rat (gridThresh K) prob
      (fun _ _ q => by
        cases q with
        | inl a => exact ⟨hbr₁_exact.1.1 a, hbr₁_exact.1.le_one a⟩
        | inr b => exact ⟨hbr₂_exact.1.1 b, hbr₂_exact.1.le_one b⟩)
      0 le_rfl (fun _ _ _ _ _ _ _ => by simp [prob]) η hη_pos η hη_pos
  have hacc₁ : ∀ a, |oracleEst K O (Sum.inl a) - σ₁ a| ≤ 3 * η := fun a => by
    have h1 := abs_oracleEst_sub_le hK_pos hO_in (Sum.inl a)
      (hbr₁_exact.1.1 a) (hbr₁_exact.1.le_one a) hη_pos.le hη_pos.le
      (fun k hk => hO_hi (Sum.inl a) k hk) (fun k hk => hO_lo (Sum.inl a) k hk)
    linarith
  have hacc₂ : ∀ b, |oracleEst K O (Sum.inr b) - σ₂ b| ≤ 3 * η := fun b => by
    have h1 := abs_oracleEst_sub_le hK_pos hO_in (Sum.inr b)
      (hbr₂_exact.1.1 b) (hbr₂_exact.1.le_one b) hη_pos.le hη_pos.le
      (fun k hk => hO_hi (Sum.inr b) k hk) (fun k hk => hO_lo (Sum.inr b) k hk)
    linarith
  have hC3η : C * (3 * η) = ε / 3 := by
    dsimp [η]; field_simp [ne_of_gt hC_pos]; ring
  have hbr₁_O : IsEpsBestResponse₁ G (fun b => oracleEst K O (Sum.inr b)) (ε / 2) σ₁ := by
    refine ⟨hbr₁_exact.1, fun σ₁' hσ₁' => ?_⟩
    have h1 := hbr₁_exact.2 σ₁' hσ₁'
    have h2 := (abs_le.mp (abs_eu₁_sub_right_le G hσ₁' (fun b => oracleEst K O (Sum.inr b)) σ₂
      hacc₂)).2
    have h3 := (abs_le.mp (abs_eu₁_sub_right_le G hbr₁_exact.1
      (fun b => oracleEst K O (Sum.inr b)) σ₂ hacc₂)).1
    have hmax : (Fintype.card B : ℚ) * payoffBound G * (3 * η) ≤ (C / 2) * (3 * η) := by
      have hle : (Fintype.card B : ℚ) ≤ max (Fintype.card A : ℚ) (Fintype.card B : ℚ) :=
        le_max_right _ _
      have hnn : 0 ≤ payoffBound G * (3 * η) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle hnn
      dsimp [C]; linarith
    linarith
  have hbr₂_O : IsEpsBestResponse₂ G (fun a => oracleEst K O (Sum.inl a)) (ε / 2) σ₂ := by
    refine ⟨hbr₂_exact.1, fun σ₂' hσ₂' => ?_⟩
    have h1 := hbr₂_exact.2 σ₂' hσ₂'
    have h2 := (abs_le.mp (abs_eu₂_sub_left_le G (fun a => oracleEst K O (Sum.inl a)) σ₁ hσ₂'
      hacc₁)).2
    have h3 := (abs_le.mp (abs_eu₂_sub_left_le G (fun a => oracleEst K O (Sum.inl a)) σ₁
      hbr₂_exact.1 hacc₁)).1
    have hmax : (Fintype.card A : ℚ) * payoffBound G * (3 * η) ≤ (C / 2) * (3 * η) := by
      have hle : (Fintype.card A : ℚ) ≤ max (Fintype.card A : ℚ) (Fintype.card B : ℚ) :=
        le_max_left _ _
      have hnn : 0 ≤ payoffBound G * (3 * η) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle hnn
      dsimp [C]; linarith
    linarith
  have hnash_raw := ftc_threshold_oracle_br_is_nash G hK_pos hO_in hη_pos.le hη_pos.le
    (fun a k hk => hO_hi (Sum.inl a) k hk) (fun a k hk => hO_lo (Sum.inl a) k hk)
    (fun b k hk => hO_hi (Sum.inr b) k hk) (fun b k hk => hO_lo (Sum.inr b) k hk)
    hbr₁_O hbr₂_O
  have hbound : ε / 2 + C * (η + 1 / (K : ℚ) + η) ≤ ε := by
    have hle : η + 1 / (K : ℚ) + η ≤ 3 * η := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hC_pos.le
    linarith
  exact ⟨K, hK_pos, O, σ₁, σ₂, hO_in, hbr₁_O, hbr₂_O,
    ⟨⟨hnash_raw.1.1, fun σ₁' hσ₁' => le_trans (hnash_raw.1.2 σ₁' hσ₁') (by linarith)⟩,
     ⟨hnash_raw.2.1, fun σ₂' hσ₂' => le_trans (hnash_raw.2.2 σ₂' hσ₂') (by linarith)⟩⟩⟩

end FTCReductionAndReflectivePayor

end Rati.LogicalInduction.Foundations
