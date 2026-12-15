/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Rati.LogicalInduction.Online

/-!
# Computable `ℚ`-Exact Foster–Vohra Online Calibration & Anytime Doubling-Trick MWU

This module extends `Rati/LogicalInduction/Online.lean` with two flagship computable, `ℝ`-free
online-learning constructions over `ℚ`:

## Architecture & Main Results

1. **§1 Computable `ℚ`-Exact Foster–Vohra Online Calibration via Blackwell Approachability**:
   * Uniform `(m + 2)`-point probability grid `fvGrid m j = j / (m + 1) ∈ [0, 1]` with half-grid
     slack `fvSlack m = 1 / (2 * (m + 1))`.
   * Explicit 2-point computable forecaster `fosterVohraDist m S : Fin (m + 2) → ℚ` built directly
     from the signed Blackwell excess vector `c j = max 0 (S (j, true)) - max 0 (S (j, false))`:
     plays `e_0` if `c 0 ≤ 0`, plays `e_{m+1}` if `0 ≤ c_{m+1}`, and otherwise finds an adjacent
     sign change `c j > 0 ≥ c (j+1)` and mixes `(j, j+1)` in proportion `(-c(j+1), c j)`.
   * **`fosterVohra_steering_le_zero`**: Proves the **exact zero-slack Blackwell steering
     inequality** `∑_{j, b} max 0 (S (j, b)) * g(j, b) ≤ 0` simultaneously for EVERY adversarial
     outcome `y ∈ [0, 1]` (no LP or minimax solver needed!).
   * **`fosterVohra_step_norm_le`**: Dimension-free per-round squared-norm bound `∑ g^2 ≤ 5 / 2`.
   * **`fosterVohra_l1_calibration_bound_rat`** & **`fosterVohra_eps_calibrated_rat`**:
     Explicit finite-horizon `L1` expected calibration error bound against arbitrary **adaptive**
     adversaries `adv : ℕ → (Fin (m + 2) → ℚ) → ℚ` over `ℚ`:
     `((1 / T) * ∑_j |∑_{t < T} μ_t(j) * (y_t - p_j)| - 1 / (2 * (m + 1)))^2 ≤`
     `(5 / 2) * (m + 2) / T`, plus explicit `ε`-calibration for every `ε > 0` (achieving the
     `O(T^{-1/3})` rate with zero `ℝ`!).

2. **§2 Anytime Doubling-Trick `mwuMarket` (`doublingMwuMarket`)**:
   * Eliminates the fixed-horizon `T` hyperparameter of `Online.mwuMarket` using doubling epochs
     `e = Nat.log 2 (t + 1)` of length `2 ^ e` (`t ∈ [2^e - 1, 2^(e+1) - 1)`) with computable
     `Nat.sqrt`-scheduled step size `epochEta K e = min (1 / 4) ((√(K+1) + 1) / (√(2^e) + 1))`.
   * **`doublingMwu_anytime_regret_bound`**: Anytime `O(√((K + 1) * T))` regret bound over `ℚ`
     valid simultaneously for **EVERY** horizon `T : ℕ` without knowing `T` in advance.
   * **`doublingMwuMarket_anytime_worldProfit_bound`** &
     **`doublingMwuMarket_anytime_worldProfit_sq_bound`**: For EVERY horizon `T : ℕ` and EVERY
     world `w : World` simultaneously,
     `worldProfit ≤ 168 * M * (Nat.sqrt (K + 1) + 1) * Nat.sqrt T` and
     `max 0 worldProfit ^ 2 ≤ 112896 * M ^ 2 * (K + 1) * T`.

3. **§3 Kernel-Verified Executable `ℚ` Benchmarks**:
   * Concrete adaptive-adversary Foster–Vohra trajectory and multi-epoch `doublingMwuMarket`
     prices verified directly by Lean's kernel (`rfl` / `decide`).
-/

namespace Rati.LogicalInduction.OnlineCalibration

open scoped BigOperators
open Rati.LogicalInduction Rati.LogicalInduction.Online

/-! ## §1 Computable `ℚ`-Exact Foster–Vohra Online Calibration -/

section FosterVohra

/-- Grid point `p_j = j / (m + 1) ∈ [0, 1]` for `j : Fin (m + 2)`. -/
def fvGrid (m : ℕ) (j : Fin (m + 2)) : ℚ :=
  (j.val : ℚ) / (m + 1 : ℚ)

/-- Half-grid calibration slack `δ = 1 / (2 * (m + 1))`. -/
def fvSlack (m : ℕ) : ℚ :=
  1 / (2 * (m + 1 : ℚ))

theorem fvGrid_bounds (m : ℕ) (j : Fin (m + 2)) : 0 ≤ fvGrid m j ∧ fvGrid m j ≤ 1 := by
  unfold fvGrid
  have hden : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  have hle : j.val ≤ m + 1 := Nat.le_of_lt_succ j.isLt
  exact_mod_cast hle

theorem fvGrid_zero (m : ℕ) : fvGrid m ⟨0, by omega⟩ = 0 := by
  simp [fvGrid]

theorem fvGrid_last (m : ℕ) : fvGrid m ⟨m + 1, by omega⟩ = 1 := by
  unfold fvGrid
  have hne : (m + 1 : ℚ) ≠ 0 := by positivity
  push_cast
  exact div_self hne

theorem fvGrid_step (m : ℕ) (j : Fin (m + 1)) :
    fvGrid m ⟨j.val + 1, by omega⟩ - fvGrid m ⟨j.val, by omega⟩ = 1 / (m + 1 : ℚ) := by
  unfold fvGrid
  have hne : (m + 1 : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

theorem fvSlack_pos (m : ℕ) : 0 < fvSlack m := by
  unfold fvSlack; positivity

theorem fvSlack_le_half (m : ℕ) : fvSlack m ≤ 1 / 2 := by
  unfold fvSlack
  have h1 : (1 : ℚ) ≤ (m + 1 : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) m]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Signed excess vector `c j = max 0 (S (j, true)) - max 0 (S (j, false))`. -/
def fvSigned (m : ℕ) (S : Fin (m + 2) × Bool → ℚ) (j : Fin (m + 2)) : ℚ :=
  max 0 (S (j, true)) - max 0 (S (j, false))

/-- Computable search for an adjacent sign-crossing index `k` with `c k > 0` and `c (k + 1) ≤ 0`
starting from `k` upward up to `m`. -/
def findCrossing (m : ℕ) (c : Fin (m + 2) → ℚ) : ℕ → Fin (m + 1)
  | 0 => ⟨0, by omega⟩
  | k + 1 =>
    if h : k + 1 ≤ m then
      if 0 < c ⟨k + 1, by omega⟩ then ⟨k + 1, by omega⟩
      else findCrossing m c k
    else findCrossing m c k

theorem findCrossing_spec (m : ℕ) (c : Fin (m + 2) → ℚ)
    (h0 : 0 < c ⟨0, by omega⟩) (hlast : c ⟨m + 1, by omega⟩ ≤ 0) :
    let j := findCrossing m c m
    0 < c ⟨j.val, by omega⟩ ∧ c ⟨j.val + 1, by omega⟩ ≤ 0 := by
  -- Prove by induction on `k ≤ m` that if `c (k + 1) ≤ 0` then `findCrossing m c k` works!
  suffices h : ∀ k (hk : k ≤ m), c ⟨k + 1, by omega⟩ ≤ 0 →
      let j := findCrossing m c k
      0 < c ⟨j.val, by omega⟩ ∧ c ⟨j.val + 1, by omega⟩ ≤ 0 from
    h m le_rfl hlast
  intro k
  induction k with
  | zero =>
    intro _ h1
    exact ⟨h0, h1⟩
  | succ k ih =>
    intro hk hnext
    dsimp only [findCrossing]
    simp only [hk, ↓reduceDIte]
    split_ifs with hpos
    · exact ⟨hpos, hnext⟩
    · exact ih (by omega) (not_lt.mp hpos)

/-- **Computable 2-Point Foster–Vohra Forecaster (`fosterVohraDist`)**:
Given current Blackwell cumulative excess state `S : Fin (m + 2) × Bool → ℚ`, returns a rational
probability distribution over the `(m + 2)`-point grid `0, 1/(m+1), ..., 1` supported on at most
2 adjacent grid points! -/
def fosterVohraDist (m : ℕ) (S : Fin (m + 2) × Bool → ℚ) : Fin (m + 2) → ℚ :=
  let c := fvSigned m S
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

theorem fosterVohraDist_nonneg (m : ℕ) (S : Fin (m + 2) × Bool → ℚ) (j : Fin (m + 2)) :
    0 ≤ fosterVohraDist m S j := by
  unfold fosterVohraDist
  dsimp only
  split_ifs with h0 hlast
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    have hspec := findCrossing_spec m (fvSigned m S) (not_le.mp h0) (not_le.mp hlast).le
    have ha : 0 < fvSigned m S ⟨(findCrossing m (fvSigned m S) m).val, by omega⟩ := hspec.1
    have hb : 0 ≤ -fvSigned m S ⟨(findCrossing m (fvSigned m S) m).val + 1, by omega⟩ :=
      neg_nonneg.mpr hspec.2
    split_ifs
    · exact div_nonneg hb (by linarith)
    · exact div_nonneg ha.le (by linarith)
    · norm_num

theorem fosterVohraDist_sum_one (m : ℕ) (S : Fin (m + 2) × Bool → ℚ) :
    ∑ j : Fin (m + 2), fosterVohraDist m S j = 1 := by
  unfold fosterVohraDist
  dsimp only
  split_ifs with h0 hlast
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · set c := fvSigned m S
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

theorem fosterVohraDist_le_one (m : ℕ) (S : Fin (m + 2) × Bool → ℚ) (j : Fin (m + 2)) :
    fosterVohraDist m S j ≤ 1 := by
  calc fosterVohraDist m S j
      ≤ ∑ i : Fin (m + 2), fosterVohraDist m S i :=
        Finset.single_le_sum (fun i _ => fosterVohraDist_nonneg m S i) (Finset.mem_univ j)
    _ = 1 := fosterVohraDist_sum_one m S

/-- Signed per-round Blackwell calibration-error update vector on `Fin (m + 2) × Bool`:
- `(j, true)` tracks excess `μ j * (y - p_j - δ)` (under-forecasting error),
- `(j, false)` tracks excess `μ j * (p_j - y - δ)` (over-forecasting error). -/
def fvStepVec (m : ℕ) (μ : Fin (m + 2) → ℚ) (y : ℚ) (jb : Fin (m + 2) × Bool) : ℚ :=
  if jb.2 then μ jb.1 * (y - fvGrid m jb.1 - fvSlack m)
  else μ jb.1 * (fvGrid m jb.1 - y - fvSlack m)

/-- **Exact Zero-Slack Foster–Vohra Blackwell Steering Theorem (`fosterVohra_steering_le_zero`)**:
For **EVERY** state `S : Fin (m + 2) × Bool → ℚ` and **EVERY** outcome `y ∈ [0, 1]`,
`∑_{jb} max 0 (S jb) * fvStepVec m (fosterVohraDist m S) y jb ≤ 0`! -/
theorem fosterVohra_steering_le_zero (m : ℕ) (S : Fin (m + 2) × Bool → ℚ)
    {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ jb : Fin (m + 2) × Bool,
      max 0 (S jb) * fvStepVec m (fosterVohraDist m S) y jb ≤ 0 := by
  let μ := fosterVohraDist m S
  let A : Fin (m + 2) → ℚ := fun j => max 0 (S (j, true))
  let B : Fin (m + 2) → ℚ := fun j => max 0 (S (j, false))
  let c : Fin (m + 2) → ℚ := fvSigned m S
  have hA_nn : ∀ j, 0 ≤ A j := fun j => le_max_left 0 _
  have hB_nn : ∀ j, 0 ≤ B j := fun j => le_max_left 0 _
  have hc_eq : ∀ j, c j = A j - B j := fun _ => rfl
  -- Collapse the `Bool` factor into `∑_j μ j * (c j * (y - p_j) - (A j + B j) * δ)`
  have hsum_eq :
      ∑ jb : Fin (m + 2) × Bool, max 0 (S jb) * fvStepVec m μ y jb =
      ∑ j : Fin (m + 2), μ j * (c j * (y - fvGrid m j) - (A j + B j) * fvSlack m) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    dsimp only [fvStepVec, A, B, c, fvSigned]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [hsum_eq]
  -- Case split matching `fosterVohraDist`
  dsimp only [μ]
  unfold fosterVohraDist
  dsimp only
  by_cases h0 : fvSigned m S ⟨0, by omega⟩ ≤ 0
  · simp only [h0, ↓reduceIte]
    have hsingle :
        ∑ j : Fin (m + 2),
          (if j = ⟨0, by omega⟩ then (1 : ℚ) else 0) *
            (c j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
        c ⟨0, by omega⟩ * (y - fvGrid m ⟨0, by omega⟩) -
          (A ⟨0, by omega⟩ + B ⟨0, by omega⟩) * fvSlack m := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsingle, fvGrid_zero, sub_zero]
    have h1 : c ⟨0, by omega⟩ * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hy0
    have h2 : 0 ≤ (A ⟨0, by omega⟩ + B ⟨0, by omega⟩) * fvSlack m :=
      mul_nonneg (add_nonneg (hA_nn _) (hB_nn _)) (fvSlack_pos m).le
    linarith
  · simp only [h0, ↓reduceIte]
    by_cases hlast : 0 ≤ fvSigned m S ⟨m + 1, by omega⟩
    · simp only [hlast, ↓reduceIte]
      have hsingle :
          ∑ j : Fin (m + 2),
            (if j = ⟨m + 1, by omega⟩ then (1 : ℚ) else 0) *
              (c j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
          c ⟨m + 1, by omega⟩ * (y - fvGrid m ⟨m + 1, by omega⟩) -
            (A ⟨m + 1, by omega⟩ + B ⟨m + 1, by omega⟩) * fvSlack m := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsingle, fvGrid_last]
      have h1 : c ⟨m + 1, by omega⟩ * (y - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlast (by linarith)
      have h2 : 0 ≤ (A ⟨m + 1, by omega⟩ + B ⟨m + 1, by omega⟩) * fvSlack m :=
        mul_nonneg (add_nonneg (hA_nn _) (hB_nn _)) (fvSlack_pos m).le
      linarith
    · simp only [hlast, ↓reduceIte]
      set jStar := findCrossing m (fvSigned m S) m
      set j₁ : Fin (m + 2) := ⟨jStar.val, by omega⟩
      set j₂ : Fin (m + 2) := ⟨jStar.val + 1, by omega⟩
      have hne12 : j₁ ≠ j₂ := by
        intro h
        have hv : j₁.val = j₂.val := congrArg Fin.val h
        dsimp [j₁, j₂] at hv; omega
      have hspec := findCrossing_spec m (fvSigned m S) (not_le.mp h0) (not_le.mp hlast).le
      set a := c j₁
      set b := -c j₂
      have ha : 0 < a := hspec.1
      have hb : 0 ≤ b := neg_nonneg.mpr hspec.2
      have hab_pos : 0 < a + b := by linarith
      have htwo :
          ∑ j : Fin (m + 2),
            (if j = j₁ then b / (a + b)
             else if j = j₂ then a / (a + b)
             else 0) * (c j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
          (b / (a + b)) * (c j₁ * (y - fvGrid m j₁) - (A j₁ + B j₁) * fvSlack m) +
          (a / (a + b)) * (c j₂ * (y - fvGrid m j₂) - (A j₂ + B j₂) * fvSlack m) := by
        have hsplit :
            ∑ j : Fin (m + 2),
              (if j = j₁ then b / (a + b)
               else if j = j₂ then a / (a + b)
               else 0) * (c j * (y - fvGrid m j) - (A j + B j) * fvSlack m) =
            ∑ j : Fin (m + 2),
              ((if j = j₁ then (b / (a + b)) *
                  (c j * (y - fvGrid m j) - (A j + B j) * fvSlack m) else 0) +
               (if j = j₂ then (a / (a + b)) *
                  (c j * (y - fvGrid m j) - (A j + B j) * fvSlack m) else 0)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj1 : j = j₁
          · subst hj1; simp only [↓reduceIte, hne12, add_zero]
          · by_cases hj2 : j = j₂
            · subst hj2; simp only [hj1, ↓reduceIte, zero_add]
            · simp only [hj1, hj2, ↓reduceIte, zero_mul, add_zero]
        rw [hsplit, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [htwo]
      -- Use `a = A j₁ - B j₁ ≤ A j₁ + B j₁` and `b = B j₂ - A j₂ ≤ A j₂ + B j₂`!
      have ha_le : a ≤ A j₁ + B j₁ := by
        have := hc_eq j₁; linarith [hB_nn j₁]
      have hb_le : b ≤ A j₂ + B j₂ := by
        have := hc_eq j₂; linarith [hA_nn j₂]
      have hterm1 : (b / (a + b)) * (c j₁ * (y - fvGrid m j₁) - (A j₁ + B j₁) * fvSlack m) ≤
          (b / (a + b)) * (a * (y - fvGrid m j₁) - a * fvSlack m) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hb hab_pos.le)
        nlinarith [fvSlack_pos m]
      have hterm2 : (a / (a + b)) * (c j₂ * (y - fvGrid m j₂) - (A j₂ + B j₂) * fvSlack m) ≤
          (a / (a + b)) * ((-b) * (y - fvGrid m j₂) - b * fvSlack m) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ha.le hab_pos.le)
        have hcj2 : c j₂ = -b := by dsimp [b]; ring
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

/-- Dimension-free per-round squared-norm bound `∑_{jb} (fvStepVec m μ y jb)^2 ≤ 5 / 2`. -/
theorem fosterVohra_step_norm_le (m : ℕ) {μ : Fin (m + 2) → ℚ}
    (hμ0 : ∀ j, 0 ≤ μ j) (hμ1 : ∑ j, μ j = 1) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ jb : Fin (m + 2) × Bool, fvStepVec m μ y jb ^ 2 ≤ 5 / 2 := by
  rw [Fintype.sum_prod_type]
  calc ∑ j : Fin (m + 2), ∑ b : Bool, fvStepVec m μ y (j, b) ^ 2
      ≤ ∑ j : Fin (m + 2), μ j * (5 / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Fintype.sum_bool]
        dsimp only [fvStepVec]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hμle1 : μ j ≤ 1 := by
          calc μ j ≤ ∑ i, μ i := Finset.single_le_sum (fun i _ => hμ0 i) (Finset.mem_univ j)
            _ = 1 := hμ1
        have hμsq : μ j ^ 2 ≤ μ j := by nlinarith [hμ0 j]
        have hp := fvGrid_bounds m j
        have hdiff_sq : (y - fvGrid m j) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
        have hδ_sq : fvSlack m ^ 2 ≤ 1 / 4 := by
          have h1 := fvSlack_pos m
          have h2 := fvSlack_le_half m
          nlinarith
        have hpair :
            (μ j * (y - fvGrid m j - fvSlack m)) ^ 2 +
              (μ j * (fvGrid m j - y - fvSlack m)) ^ 2 =
            μ j ^ 2 * (2 * (y - fvGrid m j) ^ 2 + 2 * fvSlack m ^ 2) := by ring
        rw [hpair]
        have hinner : 2 * (y - fvGrid m j) ^ 2 + 2 * fvSlack m ^ 2 ≤ 5 / 2 := by linarith
        have hinner_nn : 0 ≤ 2 * (y - fvGrid m j) ^ 2 + 2 * fvSlack m ^ 2 := by positivity
        nlinarith [sq_nonneg (μ j)]
    _ = (∑ j : Fin (m + 2), μ j) * (5 / 2) := by rw [← Finset.sum_mul]
    _ = 5 / 2 := by rw [hμ1, one_mul]

/-- Computable Foster–Vohra cumulative Blackwell state against an **adaptive** adversary
`adv : ℕ → (Fin (m + 2) → ℚ) → ℚ` (which observes day-`t`'s forecast distribution `μ_t` before
choosing `y_t ∈ [0, 1]`). -/
def fosterVohraState (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ) :
    ℕ → Fin (m + 2) × Bool → ℚ
  | 0 => fun _ => 0
  | t + 1 =>
    let S := fosterVohraState m adv t
    let μ := fosterVohraDist m S
    let y := adv t μ
    fun jb => S jb + fvStepVec m μ y jb

/-- Day-`t` forecast distribution produced by the computable Foster–Vohra algorithm. -/
def fosterVohraForecast (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ) (t : ℕ) :
    Fin (m + 2) → ℚ :=
  fosterVohraDist m (fosterVohraState m adv t)

/-- Day-`t` realized outcome against the adaptive adversary `adv`. -/
def fosterVohraOutcome (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ) (t : ℕ) : ℚ :=
  adv t (fosterVohraForecast m adv t)

/-- Expected cumulative signed calibration error in bucket `j` over rounds `0, …, T - 1`. -/
def fvBucketError (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) (j : Fin (m + 2)) : ℚ :=
  ∑ t ∈ Finset.range T,
    fosterVohraForecast m adv t j * (fosterVohraOutcome m adv t - fvGrid m j)

/-- Expected frequency (count) with which bucket `j` was forecast over rounds `0, …, T - 1`. -/
def fvBucketCount (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) (j : Fin (m + 2)) : ℚ :=
  ∑ t ∈ Finset.range T, fosterVohraForecast m adv t j

theorem fvBucketCount_sum (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ) (T : ℕ) :
    ∑ j : Fin (m + 2), fvBucketCount m adv T j = (T : ℚ) := by
  unfold fvBucketCount
  rw [Finset.sum_comm]
  calc ∑ t ∈ Finset.range T, ∑ j : Fin (m + 2), fosterVohraForecast m adv t j
      = ∑ _t ∈ Finset.range T, (1 : ℚ) :=
        Finset.sum_congr rfl fun t _ => fosterVohraDist_sum_one m _
    _ = (T : ℚ) := by simp

theorem fosterVohraState_true_eq (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ)
    (T : ℕ) (j : Fin (m + 2)) :
    fosterVohraState m adv T (j, true) =
      fvBucketError m adv T j - fvSlack m * fvBucketCount m adv T j := by
  induction T with
  | zero => simp [fosterVohraState, fvBucketError, fvBucketCount]
  | succ T ih =>
    conv_lhs => unfold fosterVohraState
    dsimp only [fvStepVec]
    simp only [↓reduceIte]
    rw [ih]
    unfold fvBucketError fvBucketCount
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change _ + fosterVohraForecast m adv T j *
        (fosterVohraOutcome m adv T - fvGrid m j - fvSlack m) = _
    ring

theorem fosterVohraState_false_eq (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ)
    (T : ℕ) (j : Fin (m + 2)) :
    fosterVohraState m adv T (j, false) =
      -fvBucketError m adv T j - fvSlack m * fvBucketCount m adv T j := by
  induction T with
  | zero => simp [fosterVohraState, fvBucketError, fvBucketCount]
  | succ T ih =>
    conv_lhs => unfold fosterVohraState
    dsimp only [fvStepVec]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    unfold fvBucketError fvBucketCount
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    change _ + fosterVohraForecast m adv T j *
        (fvGrid m j - fosterVohraOutcome m adv T - fvSlack m) = _
    ring

/-- **Blackwell Potential Bound for Foster–Vohra**:
`blackwellPot (fosterVohraState m adv T) ≤ (5 / 2) * T` for ANY adaptive `[0, 1]` adversary! -/
theorem fosterVohra_potential_bound (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ)
    (hadv : ∀ t μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t μ ∧ adv t μ ≤ 1) (T : ℕ) :
    blackwellPot (fosterVohraState m adv T) ≤ (5 / 2 : ℚ) * (T : ℚ) := by
  have hpot := blackwell_potential_bound
    (fosterVohraState m adv)
    (fun t jb => fvStepVec m (fosterVohraForecast m adv t) (fosterVohraOutcome m adv t) jb)
    (fun _ => (5 / 2 : ℚ))
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun t => by
      have hy := hadv t (fosterVohraForecast m adv t)
        (fosterVohraDist_nonneg m _) (fosterVohraDist_sum_one m _)
      exact fosterVohra_steering_le_zero m (fosterVohraState m adv t) hy.1 hy.2)
    (fun t => by
      have hy := hadv t (fosterVohraForecast m adv t)
        (fosterVohraDist_nonneg m _) (fosterVohraDist_sum_one m _)
      exact fosterVohra_step_norm_le m
        (fosterVohraDist_nonneg m _) (fosterVohraDist_sum_one m _) hy.1 hy.2)
    T
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hpot

/-- Elementary finite Cauchy–Schwarz inequality over `ℚ`:
`(∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℚ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℚ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - 2 * (f i * f j) + f j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i ∈ s, ((s.card : ℚ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) +
            ∑ j ∈ s, f j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ = (s.card : ℚ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) * (∑ j ∈ s, f j) +
            (s.card : ℚ) * (∑ j ∈ s, f j ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = 2 * ((s.card : ℚ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by ring
  linarith

/-- **FLAGSHIP `ℚ`-EXACT FOSTER–VOHRA ONLINE CALIBRATION BOUND
(`fosterVohra_l1_calibration_bound_rat`)**:
Against **ANY** adaptive `[0, 1]` adversary `adv`, for EVERY grid parameter `m : ℕ` and EVERY
horizon `T ≥ 1`, the time-averaged `L1` expected calibration error
`calErr := (∑_j |∑_{t < T} μ_t(j) * (y_t - p_j)|) / T` satisfies:
`max 0 (calErr - 1 / (2 * (m + 1))) ^ 2 ≤ (5 / 2) * (m + 2) / T`! -/
theorem fosterVohra_l1_calibration_bound_rat (m : ℕ) (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ)
    (hadv : ∀ t μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t μ ∧ adv t μ ≤ 1)
    {T : ℕ} (hT : 0 < T) :
    let calErr := (∑ j : Fin (m + 2), |fvBucketError m adv T j|) / (T : ℚ)
    max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ^ 2 ≤
      (5 / 2 : ℚ) * ((m + 2 : ℕ) : ℚ) / (T : ℚ) := by
  intro calErr
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hT
  let ex : Fin (m + 2) → ℚ := fun j =>
    max 0 (|fvBucketError m adv T j| - fvSlack m * fvBucketCount m adv T j)
  have hex_sq : ∀ j : Fin (m + 2),
      ex j ^ 2 ≤
        max 0 (fosterVohraState m adv T (j, true)) ^ 2 +
        max 0 (fosterVohraState m adv T (j, false)) ^ 2 := by
    intro j
    have ht := fosterVohraState_true_eq m adv T j
    have hf := fosterVohraState_false_eq m adv T j
    dsimp only [ex]
    by_cases hE : 0 ≤ fvBucketError m adv T j
    · rw [abs_of_nonneg hE, ← ht]
      linarith [sq_nonneg (max 0 (fosterVohraState m adv T (j, false)))]
    · rw [abs_of_neg (not_le.mp hE), ← hf]
      linarith [sq_nonneg (max 0 (fosterVohraState m adv T (j, true)))]
  have hsum_ex_sq : ∑ j : Fin (m + 2), ex j ^ 2 ≤ (5 / 2 : ℚ) * (T : ℚ) := by
    calc ∑ j : Fin (m + 2), ex j ^ 2
        ≤ ∑ j : Fin (m + 2),
            (max 0 (fosterVohraState m adv T (j, true)) ^ 2 +
             max 0 (fosterVohraState m adv T (j, false)) ^ 2) :=
          Finset.sum_le_sum fun j _ => hex_sq j
      _ = blackwellPot (fosterVohraState m adv T) := by
          unfold blackwellPot
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_bool]
      _ ≤ (5 / 2 : ℚ) * (T : ℚ) := fosterVohra_potential_bound m adv hadv T
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2))) ex
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_ex_bound : (∑ j : Fin (m + 2), ex j) ^ 2 ≤
      ((m + 2 : ℕ) : ℚ) * ((5 / 2 : ℚ) * (T : ℚ)) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hsum_ex_sq (Nat.cast_nonneg _))
  -- Relate `calErr - fvSlack m` to `(∑ j, ex j) / T`!
  have hcal_le : calErr - 1 / (2 * (m + 1 : ℚ)) ≤ (∑ j : Fin (m + 2), ex j) / (T : ℚ) := by
    have hnum :
        (∑ j : Fin (m + 2), |fvBucketError m adv T j|) - fvSlack m * (T : ℚ) ≤
          ∑ j : Fin (m + 2), ex j := by
      rw [← fvBucketCount_sum m adv T, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => le_max_right 0 _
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
    _ ≤ (((m + 2 : ℕ) : ℚ) * ((5 / 2 : ℚ) * (T : ℚ))) / (T : ℚ) ^ 2 :=
        div_le_div_of_nonneg_right hsum_ex_bound (sq_nonneg _)
    _ = (5 / 2 : ℚ) * ((m + 2 : ℕ) : ℚ) / (T : ℚ) := by
        field_simp [ne_of_gt hTpos]

/-- **Explicit `ε`-Online Calibration Theorem over `ℚ` (`fosterVohra_eps_calibrated_rat`)**:
For EVERY `ε > 0`, there exist explicit grid size `m : ℕ` and horizon `T₀ : ℕ` such that for EVERY
adaptive `[0, 1]` adversary `adv` and EVERY `T ≥ T₀`, the computable forecaster `fosterVohraDist m`
achieves average `L1` calibration error `≤ ε`! -/
theorem fosterVohra_eps_calibrated_rat {ε : ℚ} (hε : 0 < ε) :
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (adv : ℕ → (Fin (m + 2) → ℚ) → ℚ),
        (∀ t μ, (∀ j, 0 ≤ μ j) → (∑ j, μ j = 1) → 0 ≤ adv t μ ∧ adv t μ ≤ 1) →
        ∀ T ≥ T₀,
          (∑ j : Fin (m + 2), |fvBucketError m adv T j|) / (T : ℚ) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_slack : 1 / (2 * (m + 1 : ℚ)) ≤ ε / 2 := by
    have h1 : 1 < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt ((10 * ((m + 2 : ℕ) : ℚ)) / (ε ^ 2))
  refine ⟨m, T₀ + 1, Nat.succ_pos T₀, fun adv hadv T hT => ?_⟩
  have hTpos : 0 < T := by omega
  have hcal := fosterVohra_l1_calibration_bound_rat m adv hadv hTpos
  set calErr := (∑ j : Fin (m + 2), |fvBucketError m adv T j|) / (T : ℚ)
  have hT_gt : (10 * ((m + 2 : ℕ) : ℚ)) / (ε ^ 2) < (T : ℚ) := by
    have hle : (T₀ : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : T₀ < T)
    linarith
  have hbound_le : (5 / 2 : ℚ) * ((m + 2 : ℕ) : ℚ) / (T : ℚ) ≤ (ε / 2) ^ 2 := by
    have hTcast : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hTpos
    have h1 : 10 * ((m + 2 : ℕ) : ℚ) < (T : ℚ) * ε ^ 2 := (div_lt_iff₀ (by positivity)).mp hT_gt
    rw [div_le_iff₀ hTcast]
    nlinarith
  have hsq : max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ^ 2 ≤ (ε / 2) ^ 2 :=
    le_trans hcal hbound_le
  have hlin : max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) ≤ ε / 2 := by
    have hnn : 0 ≤ max 0 (calErr - 1 / (2 * (m + 1 : ℚ))) := le_max_left 0 _
    nlinarith
  have hsub : calErr - 1 / (2 * (m + 1 : ℚ)) ≤ ε / 2 := le_trans (le_max_right 0 _) hlin
  linarith

end FosterVohra

/-! ## §2 Anytime Doubling-Trick MWU & `doublingMwuMarket` over `ℚ` -/

section DoublingTrickMWU

/-- Starting round of doubling epoch `e`: `0, 1, 3, 7, 15, ... = 2 ^ e - 1`. -/
def epochStart (e : ℕ) : ℕ := 2 ^ e - 1

/-- Length of doubling epoch `e`: `2 ^ e`. -/
def epochLen (e : ℕ) : ℕ := 2 ^ e

theorem epochStart_zero : epochStart 0 = 0 := rfl

theorem epochStart_succ (e : ℕ) : epochStart (e + 1) = epochStart e + epochLen e := by
  unfold epochStart epochLen
  have hge : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  omega

/-- Epoch index `e = Nat.log 2 (t + 1)` containing round `t : ℕ`. -/
def roundEpoch (t : ℕ) : ℕ := Nat.log 2 (t + 1)

/-- Local round offset `r = t - epochStart (roundEpoch t) < 2 ^ (roundEpoch t)`. -/
def roundOffset (t : ℕ) : ℕ := t - epochStart (roundEpoch t)

theorem roundEpoch_eq_of_mem {e r : ℕ} (hr : r < 2 ^ e) :
    roundEpoch (epochStart e + r) = e := by
  unfold roundEpoch epochStart
  have hge : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hlo : 2 ^ e ≤ (2 ^ e - 1 + r) + 1 := by omega
  have hhi : (2 ^ e - 1 + r) + 1 < 2 ^ (e + 1) := by
    rw [pow_succ]; omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hhi))
    ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hlo)

theorem roundOffset_eq_of_mem {e r : ℕ} (hr : r < 2 ^ e) :
    roundOffset (epochStart e + r) = r := by
  unfold roundOffset
  rw [roundEpoch_eq_of_mem hr]
  omega

/-- Computable `Nat.sqrt`-scheduled MWU step size for doubling epoch `e` and log-cardinality `K`:
`η_e = min (1 / 4) ((Nat.sqrt (K + 1) + 1) / (Nat.sqrt (2 ^ e) + 1))`. -/
def epochEta (K e : ℕ) : ℚ :=
  min (1 / 4) (((Nat.sqrt (K + 1) : ℚ) + 1) / ((Nat.sqrt (2 ^ e) : ℚ) + 1))

theorem epochEta_pos (K e : ℕ) : 0 < epochEta K e := by
  unfold epochEta
  exact lt_min (by norm_num) (div_pos (by positivity) (by positivity))

theorem epochEta_le_quarter (K e : ℕ) : epochEta K e ≤ 1 / 4 :=
  min_le_left _ _

/-- Key single-epoch regret bound for any `L ≤ 2 ^ e` rounds under `epochEta K e`! -/
theorem mwu_single_epoch_regret_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {loss : ℕ → ι → ℚ} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1)
    {K : ℕ} (hcard : Fintype.card ι ≤ 2 ^ K) (e L : ℕ) (hL : L ≤ 2 ^ e) (i : ι) :
    (∑ r ∈ Finset.range L, mwuExpLoss (epochEta K e) loss r) -
      (∑ r ∈ Finset.range L, loss r i) ≤
      7 * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := by
  set sK : ℚ := (Nat.sqrt (K + 1) : ℚ) + 1
  set sL : ℚ := (Nat.sqrt (2 ^ e) : ℚ) + 1
  have hsK_pos : 0 < sK := by positivity
  have hsL_pos : 0 < sL := by positivity
  have hK_lt : (K : ℚ) + 1 < sK ^ 2 := by
    have hnat : K + 1 < (Nat.sqrt (K + 1) + 1) * (Nat.sqrt (K + 1) + 1) :=
      Nat.lt_succ_sqrt (K + 1)
    have hq : ((K + 1 : ℕ) : ℚ) < ((Nat.sqrt (K + 1) + 1 : ℕ) : ℚ) ^ 2 := by
      rw [sq]; exact_mod_cast hnat
    push_cast at hq
    exact hq
  have h2e_lt : ((2 ^ e : ℕ) : ℚ) < sL ^ 2 := by
    have hnat : 2 ^ e < (Nat.sqrt (2 ^ e) + 1) * (Nat.sqrt (2 ^ e) + 1) :=
      Nat.lt_succ_sqrt (2 ^ e)
    have hq : ((2 ^ e : ℕ) : ℚ) < ((Nat.sqrt (2 ^ e) + 1 : ℕ) : ℚ) ^ 2 := by
      rw [sq]; exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_one] using hq
  have hL_le : (L : ℚ) ≤ sL ^ 2 := le_trans (by exact_mod_cast hL) h2e_lt.le
  by_cases hcase : sK / sL ≤ 1 / 4
  · -- Case A: `epochEta K e = sK / sL`, use `mwu_additive_regret_bound`!
    have heta_eq : epochEta K e = sK / sL := min_eq_right hcase
    have hreg := mwu_additive_regret_bound (epochEta_pos K e) (epochEta_le_quarter K e)
      hloss hcard L i
    rw [heta_eq] at hreg ⊢
    have hterm1 : ((K : ℚ) + 1 / 2) / (sK / sL) ≤ sK * sL := by
      rw [div_div_eq_mul_div, div_le_iff₀ hsK_pos]
      nlinarith [hsL_pos]
    have hterm2 : 6 * (sK / sL) * (L : ℚ) ≤ 6 * sK * sL := by
      have h1 : (sK / sL) * (L : ℚ) ≤ (sK / sL) * sL ^ 2 :=
        mul_le_mul_of_nonneg_left hL_le (div_nonneg hsK_pos.le hsL_pos.le)
      have h2 : (sK / sL) * sL ^ 2 = sK * sL := by field_simp [ne_of_gt hsL_pos]
      linarith
    linarith
  · -- Case B: `1 / 4 < sK / sL` ⇒ `sL < 4 * sK`; use trivial per-round bound `≤ L`!
    have hsL_lt : sL < 4 * sK := by
      have hgt : 1 / 4 < sK / sL := not_le.mp hcase
      have h1 := (lt_div_iff₀ hsL_pos).mp hgt
      linarith
    have htriv :
        (∑ r ∈ Finset.range L, mwuExpLoss (epochEta K e) loss r) -
          (∑ r ∈ Finset.range L, loss r i) ≤ (L : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ r ∈ Finset.range L, (mwuExpLoss (epochEta K e) loss r - loss r i)
          ≤ ∑ _r ∈ Finset.range L, (1 : ℚ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hE := mwuExpLoss_bounds (epochEta_pos K e)
              (le_trans (epochEta_le_quarter K e) (by norm_num)) hloss r
            linarith [hE.2, (hloss r i).1]
        _ = (L : ℚ) := by simp
    nlinarith [hsL_pos]

/-- Bound `Nat.sqrt (2 ^ e) + 1 ≤ 3 * 2 ^ (e / 2)` over `ℚ` for every `e : ℕ`. -/
theorem sqrt_two_pow_add_one_le (e : ℕ) :
    (Nat.sqrt (2 ^ e) : ℚ) + 1 ≤ 3 * ((2 ^ (e / 2) : ℕ) : ℚ) := by
  have hnat : Nat.sqrt (2 ^ e) ≤ 2 * 2 ^ (e / 2) := by
    by_contra hgt
    have h1 : 2 * 2 ^ (e / 2) + 1 ≤ Nat.sqrt (2 ^ e) := by omega
    have h2 : (2 * 2 ^ (e / 2) + 1) * (2 * 2 ^ (e / 2) + 1) ≤ 2 ^ e := Nat.le_sqrt.mp h1
    have hdiv : e ≤ 2 * (e / 2) + 1 := by omega
    have h3 : 2 ^ e ≤ 2 * (2 ^ (e / 2) * 2 ^ (e / 2)) := by
      calc 2 ^ e ≤ 2 ^ (2 * (e / 2) + 1) := Nat.pow_le_pow_right (by norm_num) hdiv
        _ = 2 * (2 ^ (e / 2) * 2 ^ (e / 2)) := by rw [pow_succ, two_mul, pow_add]; ring
    nlinarith [Nat.one_le_two_pow (n := e / 2)]
  have h1 : 1 ≤ 2 ^ (e / 2) := Nat.one_le_two_pow
  have hq1 : (Nat.sqrt (2 ^ e) : ℚ) ≤ 2 * ((2 ^ (e / 2) : ℕ) : ℚ) := by exact_mod_cast hnat
  have hq2 : (1 : ℚ) ≤ ((2 ^ (e / 2) : ℕ) : ℚ) := by exact_mod_cast h1
  linarith

/-- Exact geometric bound `∑_{e ≤ E} 2 ^ (e / 2) ≤ 4 * 2 ^ (E / 2)` over `ℚ`. -/
theorem sum_two_pow_half_le (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), ((2 ^ (e / 2) : ℕ) : ℚ) ≤ 4 * ((2 ^ (E / 2) : ℕ) : ℚ) := by
  -- Prove the sharper invariant `≤ (if E % 2 = 0 then 3 else 4) * 2 ^ (E / 2) - 2`!
  suffices h : ∑ e ∈ Finset.range (E + 1), ((2 ^ (e / 2) : ℕ) : ℚ) ≤
      (if E % 2 = 0 then 3 else 4) * ((2 ^ (E / 2) : ℕ) : ℚ) - 2 by
    have hcoeff : (if E % 2 = 0 then (3 : ℚ) else 4) ≤ 4 := by split_ifs <;> norm_num
    have hpos : (0 : ℚ) ≤ ((2 ^ (E / 2) : ℕ) : ℚ) := Nat.cast_nonneg _
    nlinarith
  induction E with
  | zero => simp; norm_num
  | succ E ih =>
    rw [Finset.sum_range_succ]
    by_cases heven : E % 2 = 0
    · have hodd : (E + 1) % 2 ≠ 0 := by omega
      have hdiv : (E + 1) / 2 = E / 2 := by omega
      simp only [heven, ↓reduceIte] at ih
      simp only [hodd, ↓reduceIte, hdiv]
      linarith
    · have heven' : (E + 1) % 2 = 0 := by omega
      have hdiv : (E + 1) / 2 = E / 2 + 1 := by omega
      simp only [heven, ↓reduceIte] at ih
      simp only [heven', ↓reduceIte, hdiv, pow_succ]
      push_cast at ih ⊢
      linarith

/-- Partitioning `∑_{t < T} f t` into complete doubling epochs `0, …, E - 1` plus the final
partial epoch `E = Nat.log 2 T` (for any `T ≥ 1`). -/
theorem sum_range_eq_epoch_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) {T : ℕ} (hT : 0 < T) :
    let E := Nat.log 2 T
    ∑ t ∈ Finset.range T, f t =
      (∑ e ∈ Finset.range E, ∑ r ∈ Finset.range (2 ^ e), f (epochStart e + r)) +
      (∑ r ∈ Finset.range (T - epochStart E), f (epochStart E + r)) := by
  intro E
  have hprefix : ∀ k : ℕ,
      ∑ t ∈ Finset.range (epochStart k), f t =
        ∑ e ∈ Finset.range k, ∑ r ∈ Finset.range (2 ^ e), f (epochStart e + r) := by
    intro k
    induction k with
    | zero => simp [epochStart]
    | succ k ih =>
      rw [epochStart_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
      rfl
  have hE_le : epochStart E ≤ T := by
    have hpow : 2 ^ E ≤ T := Nat.pow_log_le_self 2 (Nat.ne_of_gt hT)
    unfold epochStart; omega
  have hT_eq : T = epochStart E + (T - epochStart E) := by omega
  conv_lhs => rw [hT_eq, Finset.sum_range_add]
  rw [hprefix E]

/-- **Computable Anytime Doubling-Trick MWU Expected Loss** on round `t`:
runs `mwuExpLoss` on epoch `e = roundEpoch t` using the shifted epoch loss sequence and step size
`epochEta K e`. -/
def doublingMwuExpLoss {ι : Type*} [Fintype ι] (K : ℕ) (loss : ℕ → ι → ℚ) (t : ℕ) : ℚ :=
  let e := roundEpoch t
  mwuExpLoss (epochEta K e) (fun r i => loss (epochStart e + r) i) (roundOffset t)

/-- **FLAGSHIP ANYTIME DOUBLING-TRICK MWU REGRET BOUND OVER `ℚ`
(`doublingMwu_anytime_regret_bound`)**:
Without knowing the horizon `T` in advance, `doublingMwuExpLoss` guarantees for **EVERY** `T : ℕ`
and **EVERY** expert `i : ι` simultaneously:
`∑_{t < T} doublingMwuExpLoss K loss t - ∑_{t < T} loss t i ≤
  84 * (Nat.sqrt (K + 1) + 1) * Nat.sqrt T`! -/
theorem doublingMwu_anytime_regret_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {loss : ℕ → ι → ℚ} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1)
    {K : ℕ} (hcard : Fintype.card ι ≤ 2 ^ K) (T : ℕ) (i : ι) :
    (∑ t ∈ Finset.range T, doublingMwuExpLoss K loss t) -
      (∑ t ∈ Finset.range T, loss t i) ≤
      84 * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ) := by
  by_cases hT0 : T = 0
  · subst hT0; simp
  have hT : 0 < T := Nat.pos_of_ne_zero hT0
  set E := Nat.log 2 T
  have hT_lt : T < 2 ^ (E + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hrem_le : T - epochStart E ≤ 2 ^ E := by
    unfold epochStart
    have hpow : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    rw [pow_succ] at hT_lt
    omega
  -- Split `∑_{t < T} (doublingMwuExpLoss t - loss t i)` across epochs `0, …, E`!
  rw [← Finset.sum_sub_distrib, sum_range_eq_epoch_sum _ hT]
  have hfull : ∀ e ∈ Finset.range E,
      ∑ r ∈ Finset.range (2 ^ e),
        (doublingMwuExpLoss K loss (epochStart e + r) - loss (epochStart e + r) i) ≤
      7 * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := by
    intro e _
    rw [Finset.sum_sub_distrib]
    have hcongr :
        ∑ r ∈ Finset.range (2 ^ e), doublingMwuExpLoss K loss (epochStart e + r) =
        ∑ r ∈ Finset.range (2 ^ e),
          mwuExpLoss (epochEta K e) (fun s j => loss (epochStart e + s) j) r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < 2 ^ e := Finset.mem_range.mp hr
      unfold doublingMwuExpLoss
      rw [roundEpoch_eq_of_mem hr', roundOffset_eq_of_mem hr']
    rw [hcongr]
    exact mwu_single_epoch_regret_bound (fun s j => hloss (epochStart e + s) j) hcard e (2 ^ e)
      le_rfl i
  have hlast :
      ∑ r ∈ Finset.range (T - epochStart E),
        (doublingMwuExpLoss K loss (epochStart E + r) - loss (epochStart E + r) i) ≤
      7 * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ E) : ℚ) + 1) := by
    rw [Finset.sum_sub_distrib]
    have hcongr :
        ∑ r ∈ Finset.range (T - epochStart E), doublingMwuExpLoss K loss (epochStart E + r) =
        ∑ r ∈ Finset.range (T - epochStart E),
          mwuExpLoss (epochEta K E) (fun s j => loss (epochStart E + s) j) r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < 2 ^ E := lt_of_lt_of_le (Finset.mem_range.mp hr) hrem_le
      unfold doublingMwuExpLoss
      rw [roundEpoch_eq_of_mem hr', roundOffset_eq_of_mem hr']
    rw [hcongr]
    exact mwu_single_epoch_regret_bound (fun s j => hloss (epochStart E + s) j) hcard E
      (T - epochStart E) hrem_le i
  have hsum_epochs :
      (∑ e ∈ Finset.range E,
        ∑ r ∈ Finset.range (2 ^ e),
          (doublingMwuExpLoss K loss (epochStart e + r) - loss (epochStart e + r) i)) +
      (∑ r ∈ Finset.range (T - epochStart E),
        (doublingMwuExpLoss K loss (epochStart E + r) - loss (epochStart E + r) i)) ≤
      ∑ e ∈ Finset.range (E + 1),
        7 * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := by
    rw [Finset.sum_range_succ]
    exact add_le_add (Finset.sum_le_sum hfull) hlast
  have h2half_le_sqrtT : ((2 ^ (E / 2) : ℕ) : ℚ) ≤ (Nat.sqrt T : ℚ) := by
    have hnat : 2 ^ (E / 2) ≤ Nat.sqrt T := by
      rw [Nat.le_sqrt]
      calc 2 ^ (E / 2) * 2 ^ (E / 2) = 2 ^ (2 * (E / 2)) := by rw [two_mul, pow_add]
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ T := Nat.pow_log_le_self 2 (Nat.ne_of_gt hT)
    exact_mod_cast hnat
  calc _ ≤ ∑ e ∈ Finset.range (E + 1),
            7 * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := hsum_epochs
    _ ≤ ∑ e ∈ Finset.range (E + 1),
          7 * ((Nat.sqrt (K + 1) : ℚ) + 1) * (3 * ((2 ^ (e / 2) : ℕ) : ℚ)) := by
        refine Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (sqrt_two_pow_add_one_le e) (by positivity)
    _ = 21 * ((Nat.sqrt (K + 1) : ℚ) + 1) *
          ∑ e ∈ Finset.range (E + 1), ((2 ^ (e / 2) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ 21 * ((Nat.sqrt (K + 1) : ℚ) + 1) * (4 * ((2 ^ (E / 2) : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left (sum_two_pow_half_le E) (by positivity)
    _ = 84 * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((2 ^ (E / 2) : ℕ) : ℚ) := by ring
    _ ≤ 84 * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ) :=
        mul_le_mul_of_nonneg_left h2half_le_sqrtT (by positivity)

/-! ### §2.1 Computable Anytime `doublingMwuMarket` over `ℚ` -/

section DoublingMarket

variable {Φ World : Type*} [Fintype World] [Nonempty World]

/-- **Computable Anytime Doubling-Trick MWU Online Market Maker (`doublingMwuMarket`)**:
Requires NO horizon parameter `T`! On day `t`, identifies epoch `e = roundEpoch t` and local round
`r = roundOffset t`, and runs `mwuMarket` with step size `epochEta K e` on epoch `e`'s shifted
strategy. 100% executable over `ℚ`! -/
def doublingMwuMarket (eval : World → Φ → ℚ) (K : ℕ) (M : ℚ)
    (strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ) : Market Φ ℚ :=
  fun t =>
    let e := roundEpoch t
    mwuMarket eval (epochEta K e) M (fun s V => strat (epochStart e + s) V) (roundOffset t)

theorem doublingMwuMarket_01 (eval : World → Φ → ℚ) (K : ℕ) {M : ℚ} (hM : 0 < M)
    (strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ)
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) (t : ℕ) (φ : Φ) :
    0 ≤ doublingMwuMarket eval K M strat t φ ∧ doublingMwuMarket eval K M strat t φ ≤ 1 := by
  unfold doublingMwuMarket
  exact (mwuMarketLoss_bounds eval hM
    (fun s V => strat (epochStart (roundEpoch t) + s) V)
    (fun s V w hV => hbound (epochStart (roundEpoch t) + s) V w hV)
    hW01 (epochEta_pos K (roundEpoch t))
    (le_trans (epochEta_le_quarter K (roundEpoch t)) (by norm_num))).1 (roundOffset t) φ

/-- Single-epoch profit cap for `mwuMarket` with `epochEta K e` over any `L ≤ 2 ^ e` rounds. -/
theorem mwuMarket_single_epoch_profit_bound
    (eval : World → Φ → ℚ) (K : ℕ) {M : ℚ} (hM : 0 < M)
    (strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ)
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (hcard : Fintype.card World ≤ 2 ^ K) (e L : ℕ) (hL : L ≤ 2 ^ e) (w : World) :
    let P := mwuMarket eval (epochEta K e) M strat
    ∑ r ∈ Finset.range L,
      dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w r ≤
      14 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := by
  intro P
  set sK : ℚ := (Nat.sqrt (K + 1) : ℚ) + 1
  set sL : ℚ := (Nat.sqrt (2 ^ e) : ℚ) + 1
  have hsK_pos : 0 < sK := by positivity
  have hsL_pos : 0 < sL := by positivity
  have hK_lt : (K : ℚ) + 1 < sK ^ 2 := by
    have hnat : K + 1 < (Nat.sqrt (K + 1) + 1) * (Nat.sqrt (K + 1) + 1) :=
      Nat.lt_succ_sqrt (K + 1)
    have hq : ((K + 1 : ℕ) : ℚ) < ((Nat.sqrt (K + 1) + 1 : ℕ) : ℚ) ^ 2 := by
      rw [sq]; exact_mod_cast hnat
    push_cast at hq; exact hq
  have h2e_lt : ((2 ^ e : ℕ) : ℚ) < sL ^ 2 := by
    have hnat : 2 ^ e < (Nat.sqrt (2 ^ e) + 1) * (Nat.sqrt (2 ^ e) + 1) :=
      Nat.lt_succ_sqrt (2 ^ e)
    have hq : ((2 ^ e : ℕ) : ℚ) < ((Nat.sqrt (2 ^ e) + 1 : ℕ) : ℚ) ^ 2 := by
      rw [sq]; exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_one] using hq
  have hL_le : (L : ℚ) ≤ sL ^ 2 := le_trans (by exact_mod_cast hL) h2e_lt.le
  by_cases hcase : sK / sL ≤ 1 / 4
  · have heta_eq : epochEta K e = sK / sL := min_eq_right hcase
    have hcap := mwuMarket_worldProfit_bound eval (epochEta_pos K e) (epochEta_le_quarter K e)
      hM strat hbound hW01 hcard L w
    dsimp only at hcap
    rw [heta_eq] at hcap
    have hterm1 : (2 * (K : ℚ) + 1) / (sK / sL) ≤ 2 * sK * sL := by
      rw [div_div_eq_mul_div, div_le_iff₀ hsK_pos]
      nlinarith [hsL_pos]
    have hterm2 : 12 * (sK / sL) * (L : ℚ) ≤ 12 * sK * sL := by
      have h1 : (sK / sL) * (L : ℚ) ≤ (sK / sL) * sL ^ 2 :=
        mul_le_mul_of_nonneg_left hL_le (div_nonneg hsK_pos.le hsL_pos.le)
      have h2 : (sK / sL) * sL ^ 2 = sK * sL := by field_simp [ne_of_gt hsL_pos]
      linarith
    have hinner : (2 * (K : ℚ) + 1) / (sK / sL) + 12 * (sK / sL) * (L : ℚ) ≤ 14 * sK * sL := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hM.le
    dsimp only [P]
    rw [heta_eq]
    calc ∑ r ∈ Finset.range L,
            dayProfit (mwuMarket eval (sK / sL) M strat) eval
              (fun n => (strat n (mwuMarket eval (sK / sL) M strat n)).toPortfolio) w r
        ≤ M * ((2 * (K : ℚ) + 1) / (sK / sL) + 12 * (sK / sL) * (L : ℚ)) := hcap
      _ ≤ M * (14 * sK * sL) := hmul
      _ = 14 * M * sK * sL := by ring
  · have hsL_lt : sL < 4 * sK := by
      have hgt : 1 / 4 < sK / sL := not_le.mp hcase
      linarith [(lt_div_iff₀ hsL_pos).mp hgt]
    have hP01 := (mwuMarketLoss_bounds eval hM strat hbound hW01 (epochEta_pos K e)
      (le_trans (epochEta_le_quarter K e) (by norm_num))).1
    have htriv :
        ∑ r ∈ Finset.range L, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w r ≤
          M * (L : ℚ) := by
      calc ∑ r ∈ Finset.range L, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w r
          ≤ ∑ _r ∈ Finset.range L, M := by
            refine Finset.sum_le_sum fun r _ => ?_
            unfold dayProfit
            rw [← execProfit_eq_portfolioProfit]
            exact (abs_le.mp (hbound r (P r) w (hP01 r))).2
        _ = (L : ℚ) * M := by simp
        _ = M * (L : ℚ) := mul_comm _ _
    have hL_bound : (L : ℚ) ≤ 14 * sK * sL := by nlinarith [hsL_pos]
    calc ∑ r ∈ Finset.range L, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w r
        ≤ M * (L : ℚ) := htriv
      _ ≤ M * (14 * sK * sL) := mul_le_mul_of_nonneg_left hL_bound hM.le
      _ = 14 * M * sK * sL := by ring

/-- **FLAGSHIP ANYTIME DOUBLING-TRICK MARKET MAKER BOUND OVER `ℚ`
(`doublingMwuMarket_anytime_worldProfit_bound`)**:
Against ANY bounded strategy `strat` (even simultaneous, discontinuous, adversarial `strat t P_t`!)
on ANY finite `[0, 1]`-valued world set (`Fintype.card World ≤ 2 ^ K`), the computable anytime
market `P := doublingMwuMarket eval K M strat` guarantees simultaneously for **EVERY** horizon
`T : ℕ` and **EVERY** world `w : World`:
`∑_{t < T} dayProfit P eval strat w t ≤ 168 * M * (Nat.sqrt (K + 1) + 1) * Nat.sqrt T`! -/
theorem doublingMwuMarket_anytime_worldProfit_bound
    (eval : World → Φ → ℚ) (K : ℕ) {M : ℚ} (hM : 0 < M)
    (strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ)
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (hcard : Fintype.card World ≤ 2 ^ K) (T : ℕ) (w : World) :
    let P := doublingMwuMarket eval K M strat
    ∑ t ∈ Finset.range T,
      dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w t ≤
      168 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ) := by
  intro P
  by_cases hT0 : T = 0
  · subst hT0; simp
  have hT : 0 < T := Nat.pos_of_ne_zero hT0
  set E := Nat.log 2 T
  have hT_lt : T < 2 ^ (E + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hrem_le : T - epochStart E ≤ 2 ^ E := by
    unfold epochStart
    have hpow : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    rw [pow_succ] at hT_lt; omega
  rw [sum_range_eq_epoch_sum _ hT]
  -- Each epoch `e` agrees term-by-term with `mwuMarket` on the shifted strategy!
  have hepoch_eq : ∀ e L, L ≤ 2 ^ e →
      ∑ r ∈ Finset.range L,
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w (epochStart e + r) =
      ∑ r ∈ Finset.range L,
        dayProfit (mwuMarket eval (epochEta K e) M (fun s V => strat (epochStart e + s) V)) eval
          (fun n =>
            (strat (epochStart e + n)
              (mwuMarket eval (epochEta K e) M
                (fun s V => strat (epochStart e + s) V) n)).toPortfolio)
          w r := by
    intro e L hL
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < 2 ^ e := lt_of_lt_of_le (Finset.mem_range.mp hr) hL
    unfold dayProfit
    rw [← execProfit_eq_portfolioProfit, ← execProfit_eq_portfolioProfit]
    have hPeq : P (epochStart e + r) =
        mwuMarket eval (epochEta K e) M (fun s V => strat (epochStart e + s) V) r := by
      dsimp only [P, doublingMwuMarket]
      rw [roundEpoch_eq_of_mem hr', roundOffset_eq_of_mem hr']
    rw [hPeq]
  have hfull : ∀ e ∈ Finset.range E,
      ∑ r ∈ Finset.range (2 ^ e),
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w (epochStart e + r) ≤
      14 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := by
    intro e _
    rw [hepoch_eq e (2 ^ e) le_rfl]
    exact mwuMarket_single_epoch_profit_bound eval K hM
      (fun s V => strat (epochStart e + s) V)
      (fun s V u hV => hbound (epochStart e + s) V u hV)
      hW01 hcard e (2 ^ e) le_rfl w
  have hlast :
      ∑ r ∈ Finset.range (T - epochStart E),
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w (epochStart E + r) ≤
      14 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ E) : ℚ) + 1) := by
    rw [hepoch_eq E (T - epochStart E) hrem_le]
    exact mwuMarket_single_epoch_profit_bound eval K hM
      (fun s V => strat (epochStart E + s) V)
      (fun s V u hV => hbound (epochStart E + s) V u hV)
      hW01 hcard E (T - epochStart E) hrem_le w
  have hsum_epochs :
      (∑ e ∈ Finset.range E,
        ∑ r ∈ Finset.range (2 ^ e),
          dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w (epochStart e + r)) +
      (∑ r ∈ Finset.range (T - epochStart E),
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w (epochStart E + r)) ≤
      ∑ e ∈ Finset.range (E + 1),
        14 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := by
    rw [Finset.sum_range_succ]
    exact add_le_add (Finset.sum_le_sum hfull) hlast
  have h2half_le_sqrtT : ((2 ^ (E / 2) : ℕ) : ℚ) ≤ (Nat.sqrt T : ℚ) := by
    have hnat : 2 ^ (E / 2) ≤ Nat.sqrt T := by
      rw [Nat.le_sqrt]
      calc 2 ^ (E / 2) * 2 ^ (E / 2) = 2 ^ (2 * (E / 2)) := by rw [two_mul, pow_add]
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ T := Nat.pow_log_le_self 2 (Nat.ne_of_gt hT)
    exact_mod_cast hnat
  calc _ ≤ ∑ e ∈ Finset.range (E + 1),
            14 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((Nat.sqrt (2 ^ e) : ℚ) + 1) := hsum_epochs
    _ ≤ ∑ e ∈ Finset.range (E + 1),
          14 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (3 * ((2 ^ (e / 2) : ℕ) : ℚ)) := by
        refine Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (sqrt_two_pow_add_one_le e) (by positivity)
    _ = 42 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) *
          ∑ e ∈ Finset.range (E + 1), ((2 ^ (e / 2) : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ 42 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (4 * ((2 ^ (E / 2) : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left (sum_two_pow_half_le E) (by positivity)
    _ = 168 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * ((2 ^ (E / 2) : ℕ) : ℚ) := by ring
    _ ≤ 168 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ) :=
        mul_le_mul_of_nonneg_left h2half_le_sqrtT (by positivity)

/-- Squared-form anytime bound (`ℝ`-free):
`max 0 (worldProfit)^2 ≤ 112896 * M^2 * (K + 1) * T` for EVERY `T` and `w`! -/
theorem doublingMwuMarket_anytime_worldProfit_sq_bound
    (eval : World → Φ → ℚ) (K : ℕ) {M : ℚ} (hM : 0 < M)
    (strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ)
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (hcard : Fintype.card World ≤ 2 ^ K) (T : ℕ) (w : World) :
    let P := doublingMwuMarket eval K M strat
    max 0 (∑ t ∈ Finset.range T,
      dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w t) ^ 2 ≤
      112896 * M ^ 2 * ((K + 1 : ℕ) : ℚ) * (T : ℚ) := by
  intro P
  have hlin := doublingMwuMarket_anytime_worldProfit_bound eval K hM strat hbound hW01 hcard T w
  dsimp only at hlin
  set S := ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w t
  have hrhs_nn : 0 ≤ 168 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ) := by positivity
  have hmax : max 0 S ≤ 168 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ) :=
    max_le hrhs_nn hlin
  have hsK_sq : ((Nat.sqrt (K + 1) : ℚ) + 1) ^ 2 ≤ 4 * ((K + 1 : ℕ) : ℚ) := by
    have h1 : 1 ≤ Nat.sqrt (K + 1) := by
      rw [Nat.le_sqrt]; omega
    have h2 : Nat.sqrt (K + 1) * Nat.sqrt (K + 1) ≤ K + 1 := Nat.sqrt_le (K + 1)
    have hq1 : (1 : ℚ) ≤ (Nat.sqrt (K + 1) : ℚ) := by exact_mod_cast h1
    have hq2 : (Nat.sqrt (K + 1) : ℚ) ^ 2 ≤ ((K + 1 : ℕ) : ℚ) := by
      rw [sq]; exact_mod_cast h2
    nlinarith
  have hsT_sq : (Nat.sqrt T : ℚ) ^ 2 ≤ (T : ℚ) := by
    rw [sq]; exact_mod_cast Nat.sqrt_le T
  have hsq1 : max 0 S ^ 2 ≤ (168 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ)) ^ 2 := by
    have hnn : 0 ≤ max 0 S := le_max_left 0 S
    nlinarith
  calc max 0 S ^ 2
      ≤ 28224 * M ^ 2 * (((Nat.sqrt (K + 1) : ℚ) + 1) ^ 2 * (Nat.sqrt T : ℚ) ^ 2) := by
        linarith [show (168 * M * ((Nat.sqrt (K + 1) : ℚ) + 1) * (Nat.sqrt T : ℚ)) ^ 2 =
          28224 * M ^ 2 * (((Nat.sqrt (K + 1) : ℚ) + 1) ^ 2 * (Nat.sqrt T : ℚ) ^ 2) by ring]
    _ ≤ 28224 * M ^ 2 * ((4 * ((K + 1 : ℕ) : ℚ)) * (T : ℚ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsK_sq hsT_sq (sq_nonneg _) (by positivity))
          (by positivity)
    _ = 112896 * M ^ 2 * ((K + 1 : ℕ) : ℚ) * (T : ℚ) := by ring

end DoublingMarket

end DoublingTrickMWU

/-! ## §3 Kernel-Verified Executable `ℚ` Benchmarks -/

section Benchmarks

/-- Adversarial adaptive outcome oracle that always picks the opposite extreme of the forecaster's
expected forecast (`1` if `E[p] < 1/2`, `0` otherwise). -/
def contrarianAdv (m : ℕ) : ℕ → (Fin (m + 2) → ℚ) → ℚ :=
  fun _ μ => if (∑ j : Fin (m + 2), μ j * fvGrid m j) < 1 / 2 then 1 else 0

/-- Kernel-verified 3-grid-point (`{0, 1/2, 1}`, `m = 1`) Foster–Vohra trajectory against the
contrarian adaptive adversary: after 2 adversarial rounds, on round `t = 2` the forecaster
automatically concentrates on the exact minimax midpoint `p_1 = 1 / 2`! -/
theorem fosterVohra_contrarian_bench :
    fosterVohraForecast 1 (contrarianAdv 1) 2 1 = 1 := by
  simp only [fosterVohraForecast, fosterVohraState, fosterVohraDist, contrarianAdv,
    fvSigned, fvStepVec, fvGrid, fvSlack, findCrossing]
  norm_num

/-- Simple 2-world (`Bool`) evaluation & discontinuous step trader for `doublingMwuMarket`. -/
def benchEval : Bool → Unit → ℚ := fun b _ => if b then 1 else 0

def benchStepStrat : ℕ → (Unit → ℚ) → ExecPortfolio Unit ℚ :=
  fun _ V => if V () ≤ 1 / 2 then [((), 1)] else [((), -1)]

/-- Kernel-verified multi-epoch (`t = 4`, inside epoch `e = 2`, local round `r = 1`) exact
rational price `15 / 28` of the computable anytime `doublingMwuMarket`! -/
theorem doublingMwuMarket_bench_epoch2 :
    doublingMwuMarket benchEval 1 1 benchStepStrat 4 () = 15 / 28 := by
  have he : roundEpoch 4 = 2 := by decide
  have hr : roundOffset 4 = 1 := by decide
  have heta : epochEta 1 2 = 1 / 4 := by
    unfold epochEta
    have hs1 : Nat.sqrt 2 = 1 := by
      have hlo : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by omega)
      have hhi : Nat.sqrt 2 < 2 := by
        by_contra h
        have := Nat.le_sqrt.mp (by omega : 2 ≤ Nat.sqrt 2)
        omega
      omega
    have hs2 : Nat.sqrt 4 = 2 := by
      have hlo : 2 ≤ Nat.sqrt 4 := Nat.le_sqrt.mpr (by omega)
      have hhi : Nat.sqrt 4 < 3 := by
        by_contra h
        have := Nat.le_sqrt.mp (by omega : 3 ≤ Nat.sqrt 4)
        omega
      omega
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (2 ^ 2 : ℕ) = 4 from rfl, hs1, hs2]
    norm_num
  unfold doublingMwuMarket
  rw [he, hr, heta]
  simp only [mwuMarket, mwuMarketWeights, mwuMarketStep, mixturePrice, normWeights,
    benchEval, benchStepStrat, execProfit, Fintype.sum_bool]
  norm_num

end Benchmarks

end Rati.LogicalInduction.OnlineCalibration
