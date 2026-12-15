/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Rati.LogicalInduction.Market
import Rati.Math.OrderedField

/-!
# Executable `ℚ`-Native Online Market Makers: Log-Free MWU & Blackwell Approachability

Whereas `Rati/LogicalInduction/Existence.lean` constructs simultaneous day-`n` Logical Inductors
noncomputably via rational Sperner fixed points, this module develops **100% computable,
`ℝ`-free, log-free online learning & market-making algorithms over `ℚ`** (and general ordered
fields `R`) that execute directly in Lean's kernel (`rfl` / `#eval`):

## Architecture & Main Results

1. **§1 Log-Free Multiplicative Weights / Hedge (`mwuWeights`, `mwuDist`, `mwuExpLoss`)**:
   * Purely rational multiplicative update `w_{t+1}(i) = w_t(i) * (1 - η * ℓ_t(i))` with zero
     `exp` or `log`.
   * Exact product identity `mwuTotal_eq_card_mul_prod` and ratio bound `mwu_prod_bound`.
   * **`mwu_additive_regret_bound`**: Reusing `Rati.Math.one_add_zpow_le_one_add` and the
     elementary Bernoulli bound `2 ≤ (1 + 1 / n)^n`, derives the **exact `ℝ`-free additive
     regret bound** over any `FloorRing` linearly ordered field `R`:
     `∑_{t < T} ⟨p_t, ℓ_t⟩ - ∑_{t < T} ℓ_t(i*) ≤ (K + 1/2) / η + 6 * η * T`
     whenever `Fintype.card ι ≤ 2 ^ K` and `0 < η ≤ 1/4`!

2. **§2 Quadratic-Potential Blackwell Approachability (`blackwellPot`)**:
   * Completely parameter-free (`η`-free, anytime!) quadratic potential
     `Φ(S) = ∑_i max(0, S i)^2` for approaching the non-positive orthant `{S | ∀ i, S i ≤ 0}`.
   * `sq_posPart_add_le`, `blackwell_potential_step`, `blackwell_potential_bound`,
     `blackwell_coord_sq_le` (`O(B √T)` excess), `blackwell_avg_sq_le` (`O(B / √T)` average),
     and `blackwell_bounded_of_sq_summable` (`O(1)` bound when `∑ B_t^2 ≤ C`).

3. **§3 Computable Online Market Makers (`mwuMarket`, `blackwellMarket`)**:
   * `ExecPortfolio Φ R := List (Φ × R)` with `execProfit_eq_portfolioProfit` bridging directly
     to `Rati.LogicalInduction.portfolioProfit` and `worldProfit`.
   * `mixture_expected_execProfit_zero`: Any mixture price `P n φ = ∑ w, p w * eval w φ` has
     **identically zero** `p`-expected profit against **EVERY** portfolio (even simultaneous,
     discontinuous, adversarial `strat n P_n`)!
   * **`mwuMarket` & `mwuMarket_worldProfit_bound`**: Computable `[0, 1]`-valued rational market
     maker capping cumulative profit in every world `w` at `M * ((2K + 1)/η + 12 η T)`.
   * **`blackwellMarket` & `blackwellMarket_worldProfit_sq_bound`**: Computable, parameter-free
     `[0, 1]`-valued market maker satisfying the exact Blackwell steering condition
     `∑_w max(0, S_t w) * profit_t(w) = 0`, giving `max(0, worldProfit)^2 ≤ T * |W| * M^2`
     (and `¬ ExploitsStream` whenever day profits are square-summable!).

4. **§4 Computable Greedy Predictable Market Maker & 3-Way Separation**:
   * `IsStrictlyCausal` (predictable `rank < n` strategies) vs. simultaneous (`rank ≤ n`).
   * **`greedyPredictableMarket` & `greedyPredictableMarket_not_exploits`**: 100% computable
     `O(|orders|)` market maker guaranteeing `dayProfit ≤ 0` and `worldProfit ≤ 0` in EVERY
     `[0, 1]`-valued world forever against any computable predictable strategy!
   * **`simultaneous_discontinuous_no_marketMaker_cap`**: Proves that NO `[0, 1]`-valued market
     can cap day-`n` profit below `1/2` across `{false, true}` against a discontinuous
     simultaneous step trader—completing the exact 3-way separation:
     - Predictable (`rank < n`): computable `O(|orders|)` greedy market caps `dayProfit ≤ 0`.
     - Simultaneous continuous (`rank ≤ n`): Sperner (`Existence.lean`) caps `dayProfit ≤ ε`.
     - Simultaneous discontinuous (`rank ≤ n`): `dayProfit ≤ ε` is impossible (`≥ 1/2`), yet
       computable `mwuMarket` and `blackwellMarket` STILL achieve `O(√T)` cumulative profit!

5. **§5 Kernel-Verified Executable `ℚ` Benchmarks**:
   * Concrete `Bool`-world and `Fin 3`-world trajectories computed directly by Lean's kernel
     (`rfl` / `decide`) for `mwuMarket`, `blackwellMarket`, and `greedyPredictableMarket`.
-/

namespace Rati.LogicalInduction.Online

open scoped BigOperators
open Rati.LogicalInduction Rati.Math

/-! ## §1 Log-Free Multiplicative Weights / Hedge over Linearly Ordered Fields -/

section MultiplicativeWeights

variable {ι R : Type*} [Fintype ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Computable log-free Multiplicative Weights: `w_{t+1}(i) = w_t(i) * (1 - η * loss t i)`. -/
def mwuWeights (η : R) (loss : ℕ → ι → R) : ℕ → ι → R
  | 0, _ => 1
  | t + 1, i => mwuWeights η loss t i * (1 - η * loss t i)

/-- Normalization constant `Z_t = ∑_i w_t(i)`. -/
def mwuTotal (η : R) (loss : ℕ → ι → R) (t : ℕ) : R :=
  ∑ i : ι, mwuWeights η loss t i

/-- Normalized expert mixture distribution `p_t(i) = w_t(i) / Z_t`. -/
def mwuDist (η : R) (loss : ℕ → ι → R) (t : ℕ) (i : ι) : R :=
  mwuWeights η loss t i / mwuTotal η loss t

/-- Expected loss of the MWU mixture on round `t`: `⟨p_t, ℓ_t⟩ = ∑_i p_t(i) * loss t i`. -/
def mwuExpLoss (η : R) (loss : ℕ → ι → R) (t : ℕ) : R :=
  ∑ i : ι, mwuDist η loss t i * loss t i

omit [Fintype ι] in
theorem mwuWeights_pos {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (t : ℕ) (i : ι) :
    0 < mwuWeights η loss t i := by
  induction t with
  | zero => exact zero_lt_one
  | succ t ih =>
    unfold mwuWeights
    have hfac : 0 < 1 - η * loss t i := by
      have hmul : η * loss t i ≤ 1 / 2 :=
        le_trans (mul_le_mul_of_nonneg_left (hloss t i).2 hη0.le) (by linarith)
      linarith
    exact mul_pos ih hfac

theorem mwuTotal_pos [Nonempty ι] {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (t : ℕ) :
    0 < mwuTotal η loss t := by
  unfold mwuTotal
  exact Finset.sum_pos (fun i _ => mwuWeights_pos hη0 hη1 hloss t i) Finset.univ_nonempty

theorem mwuDist_nonneg [Nonempty ι] {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (t : ℕ) (i : ι) :
    0 ≤ mwuDist η loss t i :=
  div_nonneg (mwuWeights_pos hη0 hη1 hloss t i).le (mwuTotal_pos hη0 hη1 hloss t).le

theorem mwuDist_sum_one [Nonempty ι] {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (t : ℕ) :
    ∑ i : ι, mwuDist η loss t i = 1 := by
  unfold mwuDist
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (mwuTotal_pos hη0 hη1 hloss t))

theorem mwuExpLoss_bounds [Nonempty ι] {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (t : ℕ) :
    0 ≤ mwuExpLoss η loss t ∧ mwuExpLoss η loss t ≤ 1 := by
  unfold mwuExpLoss
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mwuDist_nonneg hη0 hη1 hloss t i) (hloss t i).1
  · calc ∑ i : ι, mwuDist η loss t i * loss t i
        ≤ ∑ i : ι, mwuDist η loss t i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hloss t i).2 (mwuDist_nonneg hη0 hη1 hloss t i)
      _ = ∑ i : ι, mwuDist η loss t i := by simp
      _ = 1 := mwuDist_sum_one hη0 hη1 hloss t

/-- **Exact Single-Step Potential Identity**: `Z_{t+1} = Z_t * (1 - η * ⟨p_t, ℓ_t⟩)`. -/
theorem mwuTotal_succ [Nonempty ι] {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (t : ℕ) :
    mwuTotal η loss (t + 1) = mwuTotal η loss t * (1 - η * mwuExpLoss η loss t) := by
  have hZne : mwuTotal η loss t ≠ 0 := ne_of_gt (mwuTotal_pos hη0 hη1 hloss t)
  have hterm : ∑ i : ι, mwuWeights η loss t i * loss t i =
      mwuTotal η loss t * mwuExpLoss η loss t := by
    unfold mwuExpLoss mwuDist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hZne]
  calc mwuTotal η loss (t + 1)
      = ∑ i : ι, (mwuWeights η loss t i - η * (mwuWeights η loss t i * loss t i)) := by
        unfold mwuTotal
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => unfold mwuWeights
        ring
    _ = mwuTotal η loss t - η * ∑ i : ι, mwuWeights η loss t i * loss t i := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    _ = mwuTotal η loss t - η * (mwuTotal η loss t * mwuExpLoss η loss t) := by rw [hterm]
    _ = mwuTotal η loss t * (1 - η * mwuExpLoss η loss t) := by ring

/-- **Exact Telescoping Potential Product**: `Z_T = |ι| * ∏_{t < T} (1 - η * ⟨p_t, ℓ_t⟩)`. -/
theorem mwuTotal_eq_card_mul_prod [Nonempty ι] {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (T : ℕ) :
    mwuTotal η loss T =
      (Fintype.card ι : R) * ∏ t ∈ Finset.range T, (1 - η * mwuExpLoss η loss t) := by
  induction T with
  | zero =>
    unfold mwuTotal mwuWeights
    simp
  | succ T ih =>
    rw [mwuTotal_succ hη0 hη1 hloss T, ih, Finset.prod_range_succ]
    ring

omit [Fintype ι] [LinearOrder R] [IsStrictOrderedRing R] in
theorem mwuWeights_eq_prod (η : R) (loss : ℕ → ι → R) (T : ℕ) (i : ι) :
    mwuWeights η loss T i = ∏ t ∈ Finset.range T, (1 - η * loss t i) := by
  induction T with
  | zero => simp [mwuWeights]
  | succ T ih =>
    rw [Finset.prod_range_succ, ← ih]
    rfl

/-- **Log-Free Multiplicative Regret Bound (`mwu_prod_bound`)**:
For every expert `i : ι` and horizon `T`,
`∏_{t < T} (1 - η * loss t i) ≤ |ι| * ∏_{t < T} (1 - η * ⟨p_t, ℓ_t⟩)`. -/
theorem mwu_prod_bound [Nonempty ι] {η : R} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1) (T : ℕ) (i : ι) :
    ∏ t ∈ Finset.range T, (1 - η * loss t i) ≤
      (Fintype.card ι : R) * ∏ t ∈ Finset.range T, (1 - η * mwuExpLoss η loss t) := by
  rw [← mwuWeights_eq_prod, ← mwuTotal_eq_card_mul_prod hη0 hη1 hloss T]
  unfold mwuTotal
  exact Finset.single_le_sum (fun j _ => (mwuWeights_pos hη0 hη1 hloss T j).le) (Finset.mem_univ i)

/-- Elementary Bernoulli lower bound: `(2 : R) ≤ (1 + 1 / n) ^ n` for every `n ≥ 1`. -/
theorem two_le_one_add_inv_pow {n : ℕ} (hn : 0 < n) :
    (2 : R) ≤ (1 + 1 / (n : R)) ^ n := by
  have hn_pos : (0 : R) < (n : R) := Nat.cast_pos.mpr hn
  have h1 : 1 + (n : R) * (1 / (n : R)) ≤ (1 + 1 / (n : R)) ^ n :=
    one_add_mul_le_pow (a := 1 / (n : R)) (by linarith [div_nonneg zero_le_one hn_pos.le]) n
  have hmul : (n : R) * (1 / (n : R)) = 1 := mul_one_div_cancel (ne_of_gt hn_pos)
  linarith

/-- **FLAGSHIP `ℝ`-FREE ADDITIVE MWU / HEDGE REGRET BOUND (`mwu_additive_regret_bound`)**:
Over ANY `FloorRing` linearly ordered field `R` (e.g. `ℚ`), with ZERO `log`, `exp`, or `ℝ`:
for any step size `η ∈ (0, 1/4]`, any bounded losses `loss t i ∈ [0, 1]`, any integer `K` with
`Fintype.card ι ≤ 2 ^ K`, any horizon `T : ℕ`, and any comparator expert `i : ι`:
`∑_{t < T} ⟨p_t, ℓ_t⟩ - ∑_{t < T} ℓ_t(i) ≤ ((K : R) + 1 / 2) / η + 6 * η * T`! -/
theorem mwu_additive_regret_bound [Nonempty ι] [FloorRing R]
    {η : R} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    {loss : ℕ → ι → R} (hloss : ∀ t i, 0 ≤ loss t i ∧ loss t i ≤ 1)
    {K : ℕ} (hcard : Fintype.card ι ≤ 2 ^ K) (T : ℕ) (i : ι) :
    (∑ t ∈ Finset.range T, mwuExpLoss η loss t) - (∑ t ∈ Finset.range T, loss t i) ≤
      ((K : R) + 1 / 2) / η + 6 * η * (T : R) := by
  have hη2 : η ≤ 1 / 2 := le_trans hη4 (by norm_num)
  let L : ℕ → R := fun t => mwuExpLoss η loss t
  have hL : ∀ t, 0 ≤ L t ∧ L t ≤ 1 := fun t => mwuExpLoss_bounds hη0 hη2 hloss t
  have hden_ge : ∀ t, (3 / 4 : R) ≤ 1 - η * L t := fun t => by
    have hmul : η * L t ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_left (hL t).2 hη0.le) (by linarith)
    linarith
  have hden_pos : ∀ t, 0 < 1 - η * L t := fun t => lt_of_lt_of_le (by norm_num) (hden_ge t)
  -- Per-round relative gain `r t := (1 - η * loss t i) / (1 - η * L t) - 1`
  let r : ℕ → R := fun t => (1 - η * loss t i) / (1 - η * L t) - 1
  have hr_eq : ∀ t, r t = η * (L t - loss t i) / (1 - η * L t) := fun t => by
    dsimp [r]
    have hne : 1 - η * L t ≠ 0 := ne_of_gt (hden_pos t)
    field_simp [hne]
    ring
  have hr_one_add : ∀ t, 1 + r t = (1 - η * loss t i) / (1 - η * L t) := fun t => by
    dsimp [r]; ring
  have hr_ge : ∀ t, -(1 / 2 : R) ≤ r t := fun t => by
    rw [hr_eq t, le_div_iff₀ (hden_pos t)]
    have hdiff : -(1 : R) ≤ L t - loss t i := by linarith [(hL t).1, (hloss t i).2]
    have hmul : -η ≤ η * (L t - loss t i) := by nlinarith
    have hden_le1 : 1 - η * L t ≤ 1 := by
      have : 0 ≤ η * L t := mul_nonneg hη0.le (hL t).1
      linarith
    linarith [hden_ge t]
  have hr_abs : ∀ t, |r t| ≤ (4 / 3 : R) * η := fun t => by
    rw [hr_eq t, abs_div, abs_of_pos (hden_pos t), div_le_iff₀ (hden_pos t)]
    have hdiff : |L t - loss t i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hL t).1, (hL t).2, (hloss t i).1, (hloss t i).2]
    have hnum : |η * (L t - loss t i)| ≤ η := by
      rw [abs_mul, abs_of_pos hη0]
      exact le_trans (mul_le_mul_of_nonneg_left hdiff hη0.le) (by linarith)
    have h1 : η ≤ (4 / 3 : R) * η * (1 - η * L t) := by
      have := mul_le_mul_of_nonneg_left (hden_ge t)
        (mul_nonneg (by norm_num : (0 : R) ≤ 4 / 3) hη0.le)
      linarith
    linarith
  have hr_sq : ∀ t, r t ^ 2 ≤ 2 * η ^ 2 := fun t => by
    have h1 : |r t| ^ 2 ≤ ((4 / 3 : R) * η) ^ 2 := by
      nlinarith [hr_abs t, abs_nonneg (r t)]
    rw [sq_abs] at h1
    have h2 : ((4 / 3 : R) * η) ^ 2 ≤ 2 * η ^ 2 := by nlinarith [sq_nonneg η]
    exact le_trans h1 h2
  have hr_lin : ∀ t, η * (L t - loss t i) - 2 * η ^ 2 ≤ r t := fun t => by
    have hne : 1 - η * L t ≠ 0 := ne_of_gt (hden_pos t)
    have hdiff : r t - η * (L t - loss t i) =
        η ^ 2 * L t * (L t - loss t i) / (1 - η * L t) := by
      rw [hr_eq t]
      field_simp [hne]
      ring
    have hge : -(2 : R) * η ^ 2 ≤ η ^ 2 * L t * (L t - loss t i) / (1 - η * L t) := by
      rw [le_div_iff₀ (hden_pos t)]
      have hL1 : L t * (L t - loss t i) ≥ -1 := by
        have h1 : -(1 : R) ≤ L t - loss t i := by linarith [(hL t).1, (hloss t i).2]
        nlinarith [(hL t).1, (hL t).2]
      have hnum : -(η ^ 2) ≤ η ^ 2 * L t * (L t - loss t i) := by
        nlinarith [sq_nonneg η]
      have hden_ge' := hden_ge t
      nlinarith [sq_nonneg η]
    linarith
  have hr_quad : ∀ t, η * (L t - loss t i) - 6 * η ^ 2 ≤ r t - 2 * r t ^ 2 := fun t => by
    linarith [hr_lin t, hr_sq t]
  -- Product upper bound: `∏_{t < T} (1 + r t) ≤ 2 ^ K`
  have hprod_le : ∏ t ∈ Finset.range T, (1 + r t) ≤ (2 : R) ^ K := by
    have hprod_div : ∏ t ∈ Finset.range T, (1 + r t) =
        (∏ t ∈ Finset.range T, (1 - η * loss t i)) /
          (∏ t ∈ Finset.range T, (1 - η * L t)) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun t _ => hr_one_add t
    have hden_prod_pos : 0 < ∏ t ∈ Finset.range T, (1 - η * L t) :=
      Finset.prod_pos fun t _ => hden_pos t
    rw [hprod_div, div_le_iff₀ hden_prod_pos]
    have hcardR : (Fintype.card ι : R) ≤ (2 : R) ^ K := by exact_mod_cast hcard
    exact le_trans (mwu_prod_bound hη0 hη2 hloss T i)
      (mul_le_mul_of_nonneg_right hcardR hden_prod_pos.le)
  -- Discretize with `n = 2 * (T + 1)`, `s = 1 / n` using `one_add_zpow_le_one_add`!
  let n : ℕ := 2 * (T + 1)
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hnR_pos : (0 : R) < (n : R) := Nat.cast_pos.mpr hn_pos
  let s : R := 1 / (n : R)
  have hs_pos : 0 < s := div_pos zero_lt_one hnR_pos
  have h1s_gt : (1 : R) < 1 + s := by linarith
  have h1s_pos : (0 : R) < 1 + s := by linarith
  let z : ℕ → ℤ := fun t => ⌊(r t - 2 * r t ^ 2) / s⌋
  have hz_le : ∀ t, (z t : R) * s ≤ r t - 2 * r t ^ 2 := fun t =>
    (le_div_iff₀ hs_pos).mp (Int.floor_le _)
  have hz_gt : ∀ t, r t - 2 * r t ^ 2 - s < (z t : R) * s := fun t => by
    have hlt := Int.lt_floor_add_one ((r t - 2 * r t ^ 2) / s)
    have h1 := (div_lt_iff₀ hs_pos).mp hlt
    dsimp [z]; linarith
  have hzpow_le : (1 + s) ^ (∑ t ∈ Finset.range T, z t) ≤ ∏ t ∈ Finset.range T, (1 + r t) := by
    have hpow_sum : ∀ m,
        (1 + s) ^ (∑ t ∈ Finset.range m, z t) = ∏ t ∈ Finset.range m, (1 + s) ^ (z t) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ, zpow_add₀ (ne_of_gt h1s_pos), ih]
    rw [hpow_sum T]
    have hstep : ∀ m, ∏ t ∈ Finset.range m, (1 + s) ^ (z t) ≤ ∏ t ∈ Finset.range m, (1 + r t) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (one_add_zpow_le_one_add (hr_ge m) hs_pos (hz_le m))
          (zpow_nonneg h1s_pos.le _)
          (Finset.prod_nonneg fun t _ => by linarith [hr_ge t])
    exact hstep T
  have htwo_pow : (2 : R) ^ K ≤ (1 + s) ^ ((K * n : ℕ) : ℤ) := by
    rw [zpow_natCast, mul_comm K n, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (two_le_one_add_inv_pow hn_pos) K
  have hzpow_chain : (1 + s) ^ (∑ t ∈ Finset.range T, z t) ≤ (1 + s) ^ ((K * n : ℕ) : ℤ) :=
    le_trans hzpow_le (le_trans hprod_le htwo_pow)
  have hzsum_le : ∑ t ∈ Finset.range T, z t ≤ ((K * n : ℕ) : ℤ) :=
    (zpow_le_zpow_iff_right₀ h1s_gt).mp hzpow_chain
  have hzsumR : ((∑ t ∈ Finset.range T, z t : ℤ) : R) * s ≤ (K : R) := by
    have h1 : ((∑ t ∈ Finset.range T, z t : ℤ) : R) ≤ (K : R) * (n : R) := by
      have hcast : ((∑ t ∈ Finset.range T, z t : ℤ) : R) ≤ (((K * n : ℕ) : ℤ) : R) := by
        exact_mod_cast hzsum_le
      simpa [Int.cast_natCast, Nat.cast_mul] using hcast
    have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
    have hcancel : (K : R) * (n : R) * s = (K : R) := by
      dsimp [s]
      field_simp [ne_of_gt hnR_pos]
    linarith
  have hTs : (T : R) * s ≤ 1 / 2 := by
    dsimp [s, n]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : R) < ((2 * (T + 1) : ℕ) : R))]
    push_cast; linarith
  have hquad_sum_le : ∑ t ∈ Finset.range T, (r t - 2 * r t ^ 2) ≤ (K : R) + 1 / 2 := by
    have h1 : ∑ t ∈ Finset.range T, (r t - 2 * r t ^ 2 - s) ≤
        ∑ t ∈ Finset.range T, (z t : R) * s :=
      Finset.sum_le_sum fun t _ => (hz_gt t).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, ← Int.cast_sum] at h1
    linarith
  have hlin_sum : η * ((∑ t ∈ Finset.range T, L t) - (∑ t ∈ Finset.range T, loss t i)) -
      6 * η ^ 2 * (T : R) ≤ ∑ t ∈ Finset.range T, (r t - 2 * r t ^ 2) := by
    have h1 : ∑ t ∈ Finset.range T, (η * (L t - loss t i) - 6 * η ^ 2) ≤
        ∑ t ∈ Finset.range T, (r t - 2 * r t ^ 2) :=
      Finset.sum_le_sum fun t _ => hr_quad t
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h1
    linarith
  have hfinal : η * ((∑ t ∈ Finset.range T, L t) - (∑ t ∈ Finset.range T, loss t i)) ≤
      ((K : R) + 1 / 2) + 6 * η ^ 2 * (T : R) := by linarith
  rw [← mul_le_mul_iff_right₀ hη0]
  have hrhs : η * (((K : R) + 1 / 2) / η + 6 * η * (T : R)) =
      ((K : R) + 1 / 2) + 6 * η ^ 2 * (T : R) := by
    field_simp [ne_of_gt hη0]
  linarith

end MultiplicativeWeights

/-! ## §2 Quadratic-Potential Blackwell Approachability over Ordered Fields -/

section BlackwellApproachability

variable {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Elementary orthogonal expansion for the squared positive part:
`max 0 (a + b) ^ 2 ≤ max 0 a ^ 2 + 2 * max 0 a * b + b ^ 2`. -/
theorem sq_posPart_add_le (a b : R) :
    max 0 (a + b) ^ 2 ≤ max 0 a ^ 2 + 2 * max 0 a * b + b ^ 2 := by
  have h1 : max 0 a ^ 2 + 2 * max 0 a * b + b ^ 2 = (max 0 a + b) ^ 2 := by ring
  rw [h1]
  by_cases hab : 0 ≤ a + b
  · rw [max_eq_right hab]
    have hle : a + b ≤ max 0 a + b := add_le_add (le_max_right 0 a) le_rfl
    nlinarith
  · rw [max_eq_left (not_le.mp hab).le, zero_pow (by norm_num)]
    exact sq_nonneg (max 0 a + b)

/-- Quadratic distance potential to the non-positive orthant `{v | ∀ i, v i ≤ 0}`. -/
def blackwellPot (v : ι → R) : R :=
  ∑ i : ι, max 0 (v i) ^ 2

theorem blackwellPot_nonneg (v : ι → R) : 0 ≤ blackwellPot v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [IsStrictOrderedRing R] in
theorem blackwellPot_zero : blackwellPot (fun _ : ι => (0 : R)) = 0 := by
  simp [blackwellPot]

/-- **Blackwell Potential Single-Step Inequality**:
`Φ(S + g) ≤ Φ(S) + 2 * ∑_i max(0, S i) * g i + ∑_i (g i)^2`. -/
theorem blackwell_potential_step (S g : ι → R) :
    blackwellPot (fun i => S i + g i) ≤
      blackwellPot S + 2 * (∑ i : ι, max 0 (S i) * g i) + ∑ i : ι, g i ^ 2 := by
  unfold blackwellPot
  calc ∑ i : ι, max 0 (S i + g i) ^ 2
      ≤ ∑ i : ι, (max 0 (S i) ^ 2 + 2 * max 0 (S i) * g i + g i ^ 2) :=
        Finset.sum_le_sum fun i _ => sq_posPart_add_le (S i) (g i)
    _ = (∑ i : ι, max 0 (S i) ^ 2) + 2 * (∑ i : ι, max 0 (S i) * g i) + ∑ i : ι, g i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **Anytime Blackwell Approachability Theorem (`blackwell_potential_bound`)**:
If `S 0 = 0`, `S (t + 1) = S t + g t`, the steering inequality `∑_i max(0, S t i) * g t i ≤ 0`
holds on every round `t`, and `∑_i (g t i)^2 ≤ B2 t`, then `Φ(S T) ≤ ∑_{t < T} B2 t`! -/
theorem blackwell_potential_bound (S g : ℕ → ι → R) (B2 : ℕ → R)
    (h0 : ∀ i, S 0 i = 0)
    (hstep : ∀ t i, S (t + 1) i = S t i + g t i)
    (hsteer : ∀ t, ∑ i : ι, max 0 (S t i) * g t i ≤ 0)
    (hnorm : ∀ t, ∑ i : ι, g t i ^ 2 ≤ B2 t) (T : ℕ) :
    blackwellPot (S T) ≤ ∑ t ∈ Finset.range T, B2 t := by
  induction T with
  | zero =>
    have hS0 : S 0 = fun _ => 0 := funext h0
    rw [hS0, blackwellPot_zero, Finset.range_zero, Finset.sum_empty]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hS : S (T + 1) = fun i => S T i + g T i := funext (hstep T)
    rw [hS]
    have h1 := blackwell_potential_step (S T) (g T)
    have h2 := hsteer T
    have h3 := hnorm T
    linarith

/-- Per-coordinate `O(√T)` squared-excess bound under uniform step norm `∑ (g t i)^2 ≤ C`. -/
theorem blackwell_coord_sq_le (S g : ℕ → ι → R) {C : R}
    (h0 : ∀ i, S 0 i = 0)
    (hstep : ∀ t i, S (t + 1) i = S t i + g t i)
    (hsteer : ∀ t, ∑ i : ι, max 0 (S t i) * g t i ≤ 0)
    (hnorm : ∀ t, ∑ i : ι, g t i ^ 2 ≤ C) (T : ℕ) (i : ι) :
    max 0 (S T i) ^ 2 ≤ (T : R) * C := by
  have hpot := blackwell_potential_bound S g (fun _ => C) h0 hstep hsteer hnorm T
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hpot
  have hle : max 0 (S T i) ^ 2 ≤ blackwellPot (S T) :=
    Finset.single_le_sum (f := fun j => max 0 (S T j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_trans hle hpot

/-- Time-averaged `O(1/√T)` Blackwell approachability rate over any ordered field `R`. -/
theorem blackwell_avg_sq_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (S g : ℕ → ι → F) {C : F}
    (h0 : ∀ i, S 0 i = 0)
    (hstep : ∀ t i, S (t + 1) i = S t i + g t i)
    (hsteer : ∀ t, ∑ i : ι, max 0 (S t i) * g t i ≤ 0)
    (hnorm : ∀ t, ∑ i : ι, g t i ^ 2 ≤ C) {T : ℕ} (hT : 0 < T) (i : ι) :
    max 0 (S T i / (T : F)) ^ 2 ≤ C / (T : F) := by
  have hTpos : (0 : F) < (T : F) := Nat.cast_pos.mpr hT
  have hTne : (T : F) ≠ 0 := ne_of_gt hTpos
  have hcoord := blackwell_coord_sq_le S g h0 hstep hsteer hnorm T i
  have hdiv : max 0 (S T i / (T : F)) = max 0 (S T i) / (T : F) := by
    by_cases h : 0 ≤ S T i
    · have hd : 0 ≤ S T i / (T : F) := div_nonneg h hTpos.le
      rw [max_eq_right hd, max_eq_right h]
    · have hd : S T i / (T : F) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_le.mp h).le hTpos.le
      rw [max_eq_left hd, max_eq_left (not_le.mp h).le, zero_div]
  rw [hdiv, div_pow, div_le_div_iff₀ (pow_pos hTpos 2) hTpos]
  calc max 0 (S T i) ^ 2 * (T : F)
      ≤ ((T : F) * C) * (T : F) := mul_le_mul_of_nonneg_right hcoord hTpos.le
    _ = C * (T : F) ^ 2 := by ring

/-- Square-summable `O(1)` Blackwell bound: if `∑_{t < T} B2 t ≤ C`, then `max(0, S T i)^2 ≤ C`. -/
theorem blackwell_bounded_of_sq_summable (S g : ℕ → ι → R) (B2 : ℕ → R) {C : R}
    (h0 : ∀ i, S 0 i = 0)
    (hstep : ∀ t i, S (t + 1) i = S t i + g t i)
    (hsteer : ∀ t, ∑ i : ι, max 0 (S t i) * g t i ≤ 0)
    (hnorm : ∀ t, ∑ i : ι, g t i ^ 2 ≤ B2 t)
    (hsum : ∀ T, ∑ t ∈ Finset.range T, B2 t ≤ C) (T : ℕ) (i : ι) :
    max 0 (S T i) ^ 2 ≤ C := by
  have hle : max 0 (S T i) ^ 2 ≤ blackwellPot (S T) :=
    Finset.single_le_sum (f := fun j => max 0 (S T j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_trans hle (le_trans (blackwell_potential_bound S g B2 h0 hstep hsteer hnorm T) (hsum T))

end BlackwellApproachability

/-! ## §3 Computable `ℚ`-Native Online Market Makers (`mwuMarket` & `blackwellMarket`) -/

section ExecutablePortfolios

variable {Φ World R : Type*}

/-- Executable finite portfolio represented as a list of `(claim, shares)` orders (100% computable,
usable with `#eval` and kernel `rfl`). -/
abbrev ExecPortfolio (Φ R : Type*) := List (Φ × R)

/-- Computable day-`n` profit of an executable portfolio in world `w` at price vector `V`. -/
def execProfit [CommRing R] (V : Φ → R) (eval : World → Φ → R)
    (orders : ExecPortfolio Φ R) (w : World) : R :=
  (orders.map fun p => p.2 * (eval w p.1 - V p.1)).sum

/-- Embed an executable portfolio as a `Finsupp`-based `Portfolio Φ R`. -/
noncomputable def ExecPortfolio.toPortfolio [AddCommMonoid R] (orders : ExecPortfolio Φ R) :
    Portfolio Φ R :=
  orders.foldr (fun p acc => Finsupp.single p.1 p.2 + acc) 0

@[simp]
theorem execProfit_nil [CommRing R] (V : Φ → R) (eval : World → Φ → R) (w : World) :
    execProfit V eval [] w = 0 := rfl

theorem execProfit_cons [CommRing R] (V : Φ → R) (eval : World → Φ → R)
    (p : Φ × R) (ps : ExecPortfolio Φ R) (w : World) :
    execProfit V eval (p :: ps) w = p.2 * (eval w p.1 - V p.1) + execProfit V eval ps w := rfl

theorem ExecPortfolio.toPortfolio_cons [AddCommMonoid R] (p : Φ × R) (ps : ExecPortfolio Φ R) :
    ExecPortfolio.toPortfolio (p :: ps) =
      Finsupp.single p.1 p.2 + ExecPortfolio.toPortfolio ps := rfl

/-- Exact equivalence between computable `execProfit` and `portfolioProfit`. -/
theorem execProfit_eq_portfolioProfit [CommRing R] (P : Market Φ R) (eval : World → Φ → R)
    (orders : ExecPortfolio Φ R) (w : World) (n : ℕ) :
    execProfit (P n) eval orders w = portfolioProfit P eval orders.toPortfolio w n := by
  induction orders with
  | nil => simp [ExecPortfolio.toPortfolio]
  | cons p ps ih =>
    rw [execProfit_cons, ExecPortfolio.toPortfolio_cons, portfolioProfit_add,
      portfolioProfit_single, ih]

/-- **Mixture Zero-Expected-Profit Theorem (`mixture_expected_execProfit_zero`)**:
If `P_n φ = ∑ w, p w * eval w φ` for ANY weights `p` summing to `1`, then for **EVERY**
executable portfolio `orders` (even chosen adversarially and discontinuously AFTER seeing `P_n`!),
the `p`-expected profit is **IDENTICALLY ZERO**! -/
theorem mixture_expected_execProfit_zero [Fintype World] [CommRing R]
    (eval : World → Φ → R) (p : World → R) (hp1 : ∑ w : World, p w = 1)
    (orders : ExecPortfolio Φ R) :
    ∑ w : World, p w * execProfit (fun φ => ∑ u : World, p u * eval u φ) eval orders w = 0 := by
  induction orders with
  | nil => simp
  | cons o os ih =>
    simp_rw [execProfit_cons, mul_add]
    rw [Finset.sum_add_distrib, ih, add_zero]
    have hsingle :
        ∑ w : World, p w * (o.2 * (eval w o.1 - ∑ u : World, p u * eval u o.1)) =
        o.2 * ((∑ w : World, p w * eval w o.1) -
          (∑ w : World, p w) * (∑ u : World, p u * eval u o.1)) := by
      rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hsingle, hp1, one_mul, sub_self, mul_zero]

end ExecutablePortfolios

section OnlineMarketMakers

variable {Φ World R : Type*} [Fintype World] [Nonempty World]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### §3.1 Computable Log-Free MWU World-Mixture Market Maker (`mwuMarket`) -/

/-- Day-`t` world mixture induced by a weight vector `wt : World → R`. -/
def normWeights (wt : World → R) : World → R :=
  fun w => wt w / ∑ u : World, wt u

/-- Mixture price vector induced by a world distribution `p : World → R`. -/
def mixturePrice (eval : World → Φ → R) (p : World → R) : Φ → R :=
  fun φ => ∑ w : World, p w * eval w φ

/-- Computable single-step state transition for the MWU online market maker:
given step size `η`, profit scale `M > 0`, and strategy `strat : ℕ → (Φ → R) → ExecPortfolio Φ R`
(which may even inspect today's posted price `P_t`!), computes `P_t`, evaluates world profits,
converts profit into loss `ℓ_t(w) = (1 - profit_t(w) / M) / 2`, and updates weights
`wt_{t+1}(w) = wt_t(w) * (1 - η * ℓ_t(w))`. -/
def mwuMarketStep (eval : World → Φ → R) (η M : R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (t : ℕ) (wt : World → R) : World → R :=
  let V := mixturePrice eval (normWeights wt)
  let orders := strat t V
  fun w => wt w * (1 - η * ((1 - execProfit V eval orders w / M) / 2))

/-- Computable MWU world weights on day `t`. -/
def mwuMarketWeights (eval : World → Φ → R) (η M : R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) : ℕ → World → R
  | 0 => fun _ => 1
  | t + 1 => mwuMarketStep eval η M strat t (mwuMarketWeights eval η M strat t)

/-- **Computable MWU Online Market Maker (`mwuMarket`)**: 100% executable over `ℚ`! -/
def mwuMarket (eval : World → Φ → R) (η M : R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) : Market Φ R :=
  fun t => mixturePrice eval (normWeights (mwuMarketWeights eval η M strat t))

/-- Realized normalized loss sequence of `mwuMarket`. -/
def mwuMarketLoss (eval : World → Φ → R) (η M : R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (t : ℕ) (w : World) : R :=
  (1 - execProfit (mwuMarket eval η M strat t) eval
      (strat t (mwuMarket eval η M strat t)) w / M) / 2

omit [Nonempty World] [LinearOrder R] [IsStrictOrderedRing R] in
theorem mwuMarketWeights_eq_mwuWeights (eval : World → Φ → R) (η M : R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (t : ℕ) (w : World) :
    mwuMarketWeights eval η M strat t w =
      mwuWeights η (mwuMarketLoss eval η M strat) t w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    conv_lhs => unfold mwuMarketWeights mwuMarketStep
    conv_rhs => unfold mwuWeights
    rw [ih]; rfl

theorem mwuMarketLoss_bounds (eval : World → Φ → R) {η M : R} (hM : 0 < M)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R)
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    (∀ t φ, 0 ≤ mwuMarket eval η M strat t φ ∧ mwuMarket eval η M strat t φ ≤ 1) ∧
    (∀ t w, 0 ≤ mwuMarketLoss eval η M strat t w ∧ mwuMarketLoss eval η M strat t w ≤ 1) := by
  have hwt_and_loss : ∀ t,
      (∀ w, 0 < mwuMarketWeights eval η M strat t w) ∧
      (∀ φ, 0 ≤ mwuMarket eval η M strat t φ ∧ mwuMarket eval η M strat t φ ≤ 1) ∧
      (∀ w, 0 ≤ mwuMarketLoss eval η M strat t w ∧ mwuMarketLoss eval η M strat t w ≤ 1) := by
    intro t
    induction t with
    | zero =>
      have hpos : ∀ w, 0 < mwuMarketWeights eval η M strat 0 w := fun _ => zero_lt_one
      have hZpos : 0 < ∑ u : World, mwuMarketWeights eval η M strat 0 u :=
        Finset.sum_pos (fun u _ => hpos u) Finset.univ_nonempty
      have hp_nn : ∀ w, 0 ≤ normWeights (mwuMarketWeights eval η M strat 0) w := fun w =>
        div_nonneg (hpos w).le hZpos.le
      have hp_sum : ∑ w : World, normWeights (mwuMarketWeights eval η M strat 0) w = 1 := by
        unfold normWeights; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZpos)
      have hP01 : ∀ φ, 0 ≤ mwuMarket eval η M strat 0 φ ∧ mwuMarket eval η M strat 0 φ ≤ 1 := by
        intro φ; unfold mwuMarket mixturePrice
        constructor
        · exact Finset.sum_nonneg fun w _ => mul_nonneg (hp_nn w) (hW01 w φ).1
        · calc ∑ w : World, normWeights (mwuMarketWeights eval η M strat 0) w * eval w φ
              ≤ ∑ w : World, normWeights (mwuMarketWeights eval η M strat 0) w * 1 :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hW01 w φ).2 (hp_nn w)
            _ = 1 := by simp [hp_sum]
      refine ⟨hpos, hP01, fun w => ?_⟩
      unfold mwuMarketLoss
      have hb := abs_le.mp (hbound 0 (mwuMarket eval η M strat 0) w hP01)
      have hd1 : -1 ≤ execProfit (mwuMarket eval η M strat 0) eval
          (strat 0 (mwuMarket eval η M strat 0)) w / M :=
        (le_div_iff₀ hM).mpr (by linarith [hb.1])
      have hd2 : execProfit (mwuMarket eval η M strat 0) eval
          (strat 0 (mwuMarket eval η M strat 0)) w / M ≤ 1 :=
        (div_le_iff₀ hM).mpr (by linarith [hb.2])
      constructor <;> linarith
    | succ t ih =>
      rcases ih with ⟨hpos_t, _, hloss_t⟩
      have hpos : ∀ w, 0 < mwuMarketWeights eval η M strat (t + 1) w := fun w => by
        unfold mwuMarketWeights mwuMarketStep
        have hfac : 0 < 1 - η * mwuMarketLoss eval η M strat t w := by
          have hmul : η * mwuMarketLoss eval η M strat t w ≤ 1 / 2 :=
            le_trans (mul_le_mul_of_nonneg_left (hloss_t w).2 hη0.le) (by linarith)
          linarith
        exact mul_pos (hpos_t w) hfac
      have hZpos : 0 < ∑ u : World, mwuMarketWeights eval η M strat (t + 1) u :=
        Finset.sum_pos (fun u _ => hpos u) Finset.univ_nonempty
      have hp_nn : ∀ w, 0 ≤ normWeights (mwuMarketWeights eval η M strat (t + 1)) w := fun w =>
        div_nonneg (hpos w).le hZpos.le
      have hp_sum : ∑ w : World, normWeights (mwuMarketWeights eval η M strat (t + 1)) w = 1 := by
        unfold normWeights; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZpos)
      have hP01 : ∀ φ, 0 ≤ mwuMarket eval η M strat (t + 1) φ ∧
          mwuMarket eval η M strat (t + 1) φ ≤ 1 := by
        intro φ; unfold mwuMarket mixturePrice
        constructor
        · exact Finset.sum_nonneg fun w _ => mul_nonneg (hp_nn w) (hW01 w φ).1
        · calc ∑ w : World, normWeights (mwuMarketWeights eval η M strat (t + 1)) w * eval w φ
              ≤ ∑ w : World, normWeights (mwuMarketWeights eval η M strat (t + 1)) w * 1 :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hW01 w φ).2 (hp_nn w)
            _ = 1 := by simp [hp_sum]
      refine ⟨hpos, hP01, fun w => ?_⟩
      unfold mwuMarketLoss
      have hb := abs_le.mp (hbound (t + 1) (mwuMarket eval η M strat (t + 1)) w hP01)
      have hd1 : -1 ≤ execProfit (mwuMarket eval η M strat (t + 1)) eval
          (strat (t + 1) (mwuMarket eval η M strat (t + 1))) w / M :=
        (le_div_iff₀ hM).mpr (by linarith [hb.1])
      have hd2 : execProfit (mwuMarket eval η M strat (t + 1)) eval
          (strat (t + 1) (mwuMarket eval η M strat (t + 1))) w / M ≤ 1 :=
        (div_le_iff₀ hM).mpr (by linarith [hb.2])
      constructor <;> linarith
  exact ⟨fun t => (hwt_and_loss t).2.1, fun t => (hwt_and_loss t).2.2⟩

/-- **Flagship `ℚ`-Native MWU Market Maker Cumulative Profit Cap (`mwuMarket_worldProfit_bound`)**:
Against ANY bounded strategy `strat` (even simultaneous, discontinuous, adversarial `strat t P_t`!)
on ANY finite `[0, 1]`-valued world set `World` (`Fintype.card World ≤ 2 ^ K`), the computable
market `P := mwuMarket eval η M strat` guarantees for EVERY horizon `T` and EVERY world `w`:
`∑_{t < T} dayProfit P eval (fun t => (strat t (P t)).toPortfolio) w t ≤
  M * ((2 * K + 1) / η + 12 * η * T)`! -/
theorem mwuMarket_worldProfit_bound [FloorRing R]
    (eval : World → Φ → R) {η M : R} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hM : 0 < M)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R)
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    {K : ℕ} (hcard : Fintype.card World ≤ 2 ^ K) (T : ℕ) (w : World) :
    let P := mwuMarket eval η M strat
    ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w t ≤
      M * ((2 * (K : R) + 1) / η + 12 * η * (T : R)) := by
  have hη2 : η ≤ 1 / 2 := le_trans hη4 (by norm_num)
  have hloss := (mwuMarketLoss_bounds eval hM strat hbound hW01 hη0 hη2).2
  have hreg := mwu_additive_regret_bound hη0 hη4 hloss hcard T w
  -- Prove `mwuExpLoss η (mwuMarketLoss ...) t = 1 / 2` on every round `t`!
  have hexp_half : ∀ t, mwuExpLoss η (mwuMarketLoss eval η M strat) t = 1 / 2 := by
    intro t
    have hdist_eq : mwuDist η (mwuMarketLoss eval η M strat) t =
        normWeights (mwuMarketWeights eval η M strat t) := by
      funext u
      unfold mwuDist normWeights mwuTotal
      simp_rw [mwuMarketWeights_eq_mwuWeights]
    have hsum1 : ∑ u : World, normWeights (mwuMarketWeights eval η M strat t) u = 1 := by
      rw [← hdist_eq]
      exact mwuDist_sum_one hη0 hη2 hloss t
    have hzero := mixture_expected_execProfit_zero eval
      (normWeights (mwuMarketWeights eval η M strat t)) hsum1
      (strat t (mwuMarket eval η M strat t))
    unfold mwuExpLoss
    rw [hdist_eq]
    calc ∑ u : World, normWeights (mwuMarketWeights eval η M strat t) u *
            mwuMarketLoss eval η M strat t u
        = (1 / 2 : R) * (∑ u : World, normWeights (mwuMarketWeights eval η M strat t) u) -
          (1 / (2 * M)) * (∑ u : World, normWeights (mwuMarketWeights eval η M strat t) u *
            execProfit (mwuMarket eval η M strat t) eval
              (strat t (mwuMarket eval η M strat t)) u) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold mwuMarketLoss
          have hMne : M ≠ 0 := ne_of_gt hM
          field_simp [hMne]
      _ = 1 / 2 := by
          have hzero' : ∑ u : World, normWeights (mwuMarketWeights eval η M strat t) u *
              execProfit (mwuMarket eval η M strat t) eval
                (strat t (mwuMarket eval η M strat t)) u = 0 := hzero
          rw [hsum1, hzero']; ring
  -- Relate `1/2 - mwuMarketLoss t w = dayProfit t w / (2 * M)`!
  have hsum_rel :
      (∑ t ∈ Finset.range T, mwuExpLoss η (mwuMarketLoss eval η M strat) t) -
        (∑ t ∈ Finset.range T, mwuMarketLoss eval η M strat t w) =
      (∑ t ∈ Finset.range T,
        dayProfit (mwuMarket eval η M strat) eval
          (fun n => (strat n (mwuMarket eval η M strat n)).toPortfolio) w t) / (2 * M) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hexp_half t]
    unfold mwuMarketLoss dayProfit
    rw [← execProfit_eq_portfolioProfit]
    have hMne : M ≠ 0 := ne_of_gt hM
    field_simp [hMne]
    ring
  rw [hsum_rel, div_le_iff₀ (by linarith : (0 : R) < 2 * M)] at hreg
  have hrhs : (((K : R) + 1 / 2) / η + 6 * η * (T : R)) * (2 * M) =
      M * ((2 * (K : R) + 1) / η + 12 * η * (T : R)) := by
    field_simp [ne_of_gt hη0]; ring
  linarith

/-! ### §3.2 Computable Parameter-Free Blackwell Market Maker (`blackwellMarket`) -/

/-- Parameter-free Blackwell world mixture from cumulative profit vector `S : World → R`:
weights each world `w` proportionally to `max 0 (S w)` (or uniform `1 / |W|` if all `S w ≤ 0`). -/
def blackwellDist (S : World → R) : World → R :=
  if 0 < ∑ w : World, max 0 (S w) then
    fun w => max 0 (S w) / ∑ u : World, max 0 (S u)
  else fun _ => 1 / (Fintype.card World : R)

omit [Nonempty World] in
theorem blackwellDist_nonneg (S : World → R) (w : World) : 0 ≤ blackwellDist S w := by
  unfold blackwellDist
  split_ifs with h
  · exact div_nonneg (le_max_left 0 _) h.le
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem blackwellDist_sum_one (S : World → R) : ∑ w : World, blackwellDist S w = 1 := by
  unfold blackwellDist
  split_ifs with h
  · rw [← Finset.sum_div]
    exact div_self (ne_of_gt h)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : R) < (Fintype.card World : R) := Nat.cast_pos.mpr Fintype.card_pos
    exact mul_one_div_cancel (ne_of_gt hcard_pos)

/-- Computable single-step state transition of the parameter-free Blackwell market maker. -/
def blackwellMarketStep (eval : World → Φ → R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (t : ℕ) (S : World → R) : World → R :=
  let V := mixturePrice eval (blackwellDist S)
  let orders := strat t V
  fun w => S w + execProfit V eval orders w

/-- Computable cumulative world-profit state `S_t` of `blackwellMarket`. -/
def blackwellMarketState (eval : World → Φ → R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) : ℕ → World → R
  | 0 => fun _ => 0
  | t + 1 => blackwellMarketStep eval strat t (blackwellMarketState eval strat t)

/-- **Computable Parameter-Free Blackwell Online Market Maker (`blackwellMarket`)**:
zero hyperparameters, 100% executable over `ℚ`! -/
def blackwellMarket (eval : World → Φ → R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) : Market Φ R :=
  fun t => mixturePrice eval (blackwellDist (blackwellMarketState eval strat t))

theorem blackwellMarket_01 (eval : World → Φ → R)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (t : ℕ) (φ : Φ) :
    0 ≤ blackwellMarket eval strat t φ ∧ blackwellMarket eval strat t φ ≤ 1 := by
  unfold blackwellMarket mixturePrice
  constructor
  · exact Finset.sum_nonneg fun w _ => mul_nonneg (blackwellDist_nonneg _ w) (hW01 w φ).1
  · calc ∑ w : World, blackwellDist (blackwellMarketState eval strat t) w * eval w φ
        ≤ ∑ w : World, blackwellDist (blackwellMarketState eval strat t) w * 1 :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hW01 w φ).2 (blackwellDist_nonneg _ w)
      _ = 1 := by simp [blackwellDist_sum_one]

omit [Nonempty World] [IsStrictOrderedRing R] in
/-- Exact cumulative-profit identity for `blackwellMarketState`. -/
theorem blackwellMarketState_eq_sum (eval : World → Φ → R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (T : ℕ) (w : World) :
    blackwellMarketState eval strat T w =
      ∑ t ∈ Finset.range T,
        dayProfit (blackwellMarket eval strat) eval
          (fun n => (strat n (blackwellMarket eval strat n)).toPortfolio) w t := by
  induction T with
  | zero => simp [blackwellMarketState]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    conv_lhs => unfold blackwellMarketState blackwellMarketStep
    unfold dayProfit blackwellMarket
    rw [← execProfit_eq_portfolioProfit]

/-- **Automatic Zero Blackwell Steering (`blackwellMarket_steering_zero`)**:
On every round `t`, `∑_w max(0, S_t w) * profit_t(w) = 0` holds **identically**! -/
theorem blackwellMarket_steering_zero (eval : World → Φ → R)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (t : ℕ) :
    ∑ w : World, max 0 (blackwellMarketState eval strat t w) *
      execProfit (blackwellMarket eval strat t) eval
        (strat t (blackwellMarket eval strat t)) w = 0 := by
  let S := blackwellMarketState eval strat t
  let total := ∑ w : World, max 0 (S w)
  have htot_nn : 0 ≤ total := Finset.sum_nonneg fun w _ => le_max_left 0 _
  by_cases hpos : 0 < total
  · have hzero := mixture_expected_execProfit_zero eval (blackwellDist S)
      (blackwellDist_sum_one S) (strat t (blackwellMarket eval strat t))
    have hfac : ∀ w : World, max 0 (S w) = total * blackwellDist S w := fun w => by
      unfold blackwellDist
      have hpos' : 0 < ∑ u : World, max 0 (S u) := hpos
      simp only [hpos', ↓reduceIte]
      dsimp only [total]
      field_simp [ne_of_gt hpos']
    calc ∑ w : World, max 0 (S w) *
            execProfit (blackwellMarket eval strat t) eval
              (strat t (blackwellMarket eval strat t)) w
        = total * ∑ w : World, blackwellDist S w *
            execProfit (blackwellMarket eval strat t) eval
              (strat t (blackwellMarket eval strat t)) w := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by rw [hfac w, mul_assoc]
      _ = 0 := by
          have hzero' : ∑ w : World, blackwellDist S w *
              execProfit (blackwellMarket eval strat t) eval
                (strat t (blackwellMarket eval strat t)) w = 0 := hzero
          rw [hzero', mul_zero]
  · have htot0 : total = 0 := le_antisymm (not_lt.mp hpos) htot_nn
    have hall0 : ∀ w : World, max 0 (S w) = 0 := fun w =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => le_max_left 0 (S u))).mp htot0 w
        (Finset.mem_univ w)
    exact Finset.sum_eq_zero fun w _ => by rw [hall0 w, zero_mul]

/-- **Flagship Anytime Parameter-Free Blackwell Market Maker Bound**:
Against ANY bounded strategy `strat` (even simultaneous & discontinuous!) with
`|execProfit| ≤ M` on `[0, 1]`-valued prices, `blackwellMarket` caps cumulative profit in EVERY
world `w` at `(max 0 (∑_{t < T} dayProfit))^2 ≤ T * |World| * M^2`! -/
theorem blackwellMarket_worldProfit_sq_bound (eval : World → Φ → R)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) {M : R}
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M)
    (T : ℕ) (w : World) :
    let P := blackwellMarket eval strat
    max 0 (∑ t ∈ Finset.range T,
      dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w t) ^ 2 ≤
      (T : R) * ((Fintype.card World : R) * M ^ 2) := by
  let g : ℕ → World → R := fun t u =>
    execProfit (blackwellMarket eval strat t) eval (strat t (blackwellMarket eval strat t)) u
  have hnorm : ∀ t, ∑ u : World, g t u ^ 2 ≤ (Fintype.card World : R) * M ^ 2 := by
    intro t
    calc ∑ u : World, g t u ^ 2
        ≤ ∑ _u : World, M ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hb := hbound t (blackwellMarket eval strat t) u
            (blackwellMarket_01 eval hW01 strat t)
          have hsq : |g t u| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (g t u)]
          simpa [sq_abs] using hsq
      _ = (Fintype.card World : R) * M ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcoord := blackwell_coord_sq_le (blackwellMarketState eval strat) g
    (fun _ => rfl) (fun _ _ => rfl)
    (fun t => (blackwellMarket_steering_zero eval strat t).le) hnorm T w
  rwa [blackwellMarketState_eq_sum] at hcoord

/-- **Blackwell Inexploitability Under Square-Summable Exposure**:
If a strategy `strat` has square-summable per-day profit bounds `∑_{t < T} B_t^2 ≤ C`, then
`blackwellMarket` bounds `worldProfit` by `C + 1` forever—so `strat` CANNOT exploit
`blackwellMarket`! -/
theorem blackwellMarket_not_exploits_of_sq_summable (eval : World → Φ → R)
    (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (strat : ℕ → (Φ → R) → ExecPortfolio Φ R) (B : ℕ → R) {C : R} (hC0 : 0 ≤ C)
    (hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ B t)
    (hsum : ∀ T, ∑ t ∈ Finset.range T, (Fintype.card World : R) * B t ^ 2 ≤ C) :
    let P := blackwellMarket eval strat
    ¬ ExploitsStream (WorldStream.const (Set.univ : Set World)) eval P
        (fun n => (strat n (P n)).toPortfolio) := by
  intro P ⟨_, hhi⟩
  obtain ⟨N, w, _, hgt⟩ := hhi (C + 1)
  let g : ℕ → World → R := fun t u =>
    execProfit (blackwellMarket eval strat t) eval (strat t (blackwellMarket eval strat t)) u
  have hnorm : ∀ t, ∑ u : World, g t u ^ 2 ≤ (Fintype.card World : R) * B t ^ 2 := fun t => by
    calc ∑ u : World, g t u ^ 2
        ≤ ∑ _u : World, B t ^ 2 := Finset.sum_le_sum fun u _ => by
          have hb := hbound t (blackwellMarket eval strat t) u
            (blackwellMarket_01 eval hW01 strat t)
          have hsq : |g t u| ^ 2 ≤ B t ^ 2 := by nlinarith [abs_nonneg (g t u)]
          simpa [sq_abs] using hsq
      _ = (Fintype.card World : R) * B t ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq := blackwell_bounded_of_sq_summable (blackwellMarketState eval strat) g
    (fun t => (Fintype.card World : R) * B t ^ 2) (fun _ => rfl) (fun _ _ => rfl)
    (fun t => (blackwellMarket_steering_zero eval strat t).le) hnorm hsum (N + 1) w
  rw [blackwellMarketState_eq_sum] at hsq
  change C + 1 < ∑ t ∈ Finset.range (N + 1),
      dayProfit (blackwellMarket eval strat) eval
        (fun n => (strat n (blackwellMarket eval strat n)).toPortfolio) w t at hgt
  set Wp := ∑ t ∈ Finset.range (N + 1),
      dayProfit (blackwellMarket eval strat) eval
        (fun n => (strat n (blackwellMarket eval strat n)).toPortfolio) w t
  have hW_pos : 0 ≤ Wp := by linarith
  rw [max_eq_right hW_pos] at hsq
  -- Since `Wp > C + 1 ≥ 1`, `Wp^2 > Wp > C`, contradicting `Wp^2 ≤ C`!
  nlinarith

end OnlineMarketMakers

/-! ## §4 Computable Predictable Market Maker & 3-Way Separation -/

section PredictableVsSimultaneous

variable {Φ World R : Type*}

/-- A trading strategy `S` is **strictly causal (predictable)** if its day-`n` portfolio depends
only on strictly past prices `P 0, ..., P (n - 1)` (no simultaneous dependence on `P n`). -/
def IsStrictlyCausal [Zero R] (S : Market Φ R → Trader Φ R) : Prop :=
  ∀ P Q : Market Φ R, ∀ n : ℕ, (∀ k < n, P k = Q k) → S P n = S Q n

section GreedyPredictable

variable [DecidableEq Φ] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Net share quantity on claim `φ` in an executable portfolio `orders`. -/
def netShares (orders : ExecPortfolio Φ R) (φ : Φ) : R :=
  ((orders.filter fun p => decide (p.1 = φ)).map Prod.snd).sum

/-- Computable greedy single-day price vector against a known (predictable) portfolio `orders`:
charges `1` on net buys, pays `0` on net sells, and quotes `1 / 2` on zero-net claims. -/
def greedyPrice (orders : ExecPortfolio Φ R) (φ : Φ) : R :=
  let q := netShares orders φ
  if 0 < q then 1 else if q < 0 then 0 else 1 / 2

theorem greedyPrice_01 (orders : ExecPortfolio Φ R) (φ : Φ) :
    0 ≤ greedyPrice orders φ ∧ greedyPrice orders φ ≤ 1 := by
  unfold greedyPrice
  dsimp only
  split_ifs <;> constructor <;> norm_num

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem netShares_cons (p : Φ × R) (ps : ExecPortfolio Φ R) (φ : Φ) :
    netShares (p :: ps) φ = (if p.1 = φ then p.2 else 0) + netShares ps φ := by
  unfold netShares
  by_cases h : p.1 = φ
  · simp [h]
  · simp [h]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact grouping of `execProfit` by claim using `netShares` over any `Finset Φ` containing all
traded claims. -/
theorem execProfit_eq_sum_netShares (V : Φ → R) (eval : World → Φ → R)
    (orders : ExecPortfolio Φ R) (w : World) (T : Finset Φ)
    (hsub : ∀ p ∈ orders, p.1 ∈ T) :
    execProfit V eval orders w =
      ∑ φ ∈ T, netShares orders φ * (eval w φ - V φ) := by
  induction orders with
  | nil =>
    simp [execProfit, netShares]
  | cons p ps ih =>
    have hpT : p.1 ∈ T := hsub p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1 ∈ T := fun q hq => hsub q (List.mem_cons_of_mem p hq)
    rw [execProfit_cons, ih hps]
    have hstep :
        ∑ φ ∈ T, netShares (p :: ps) φ * (eval w φ - V φ) =
        (∑ φ ∈ T, (if p.1 = φ then p.2 * (eval w φ - V φ) else 0)) +
        ∑ φ ∈ T, netShares ps φ * (eval w φ - V φ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [netShares_cons]
      split_ifs <;> ring
    rw [hstep, Finset.sum_ite_eq T p.1 (fun φ => p.2 * (eval w φ - V φ))]
    simp [hpT]

/-- **Greedy Predictable Zero-Profit Guarantee**:
Against ANY known portfolio `orders`, `greedyPrice orders` guarantees `execProfit ≤ 0` in EVERY
`[0, 1]`-valued world `w`! -/
theorem greedyPrice_profit_nonpos (eval : World → Φ → R)
    (orders : ExecPortfolio Φ R) (w : World) (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    execProfit (greedyPrice orders) eval orders w ≤ 0 := by
  let T : Finset Φ := (orders.map Prod.fst).toFinset
  rw [execProfit_eq_sum_netShares (greedyPrice orders) eval orders w T
    (fun p hp => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))]
  refine Finset.sum_nonpos fun φ _ => ?_
  unfold greedyPrice
  dsimp only
  split_ifs with hpos hneg
  · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (hw φ).2)
  · exact mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith [(hw φ).1])
  · have hq0 : netShares orders φ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    rw [hq0, zero_mul]

/-- Computable history list `[P 0, ..., P (n - 1)]` built recursively by `greedyPredictableHist`. -/
def greedyPredictableHist (strat : List (Φ → R) → ExecPortfolio Φ R) : ℕ → List (Φ → R)
  | 0 => []
  | n + 1 =>
    let hist := greedyPredictableHist strat n
    hist ++ [greedyPrice (strat hist)]

/-- **Computable Greedy Predictable Market Maker (`greedyPredictableMarket`)**:
100% computable (zero Sperner, zero `Classical`!), running in `O(|orders|)` per day against ANY
predictable strategy `strat : List (Φ → R) → ExecPortfolio Φ R`! -/
def greedyPredictableMarket (strat : List (Φ → R) → ExecPortfolio Φ R) : Market Φ R :=
  fun n => greedyPrice (strat (greedyPredictableHist strat n))

theorem greedyPredictableMarket_01 (strat : List (Φ → R) → ExecPortfolio Φ R) (n : ℕ) (φ : Φ) :
    0 ≤ greedyPredictableMarket strat n φ ∧ greedyPredictableMarket strat n φ ≤ 1 :=
  greedyPrice_01 _ φ

/-- **Exact Zero-Profit Inexploitability of `greedyPredictableMarket`**:
For ANY predictable strategy `strat` and ANY `[0, 1]`-valued `WorldStream W`,
`greedyPredictableMarket strat` caps `dayProfit ≤ 0` and `worldProfit ≤ 0` on EVERY day and in
EVERY plausible world—so `strat` CANNOT exploit it! -/
theorem greedyPredictableMarket_not_exploits
    {W : WorldStream World} {eval : World → Φ → R}
    (hW01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (strat : List (Φ → R) → ExecPortfolio Φ R) :
    let P := greedyPredictableMarket strat
    let T : Trader Φ R := fun n => (strat (greedyPredictableHist strat n)).toPortfolio
    (∀ n, ∀ w ∈ W.atDay n, dayProfit P eval T w n ≤ 0) ∧
    (∀ N, ∀ w ∈ W.atDay N, worldProfit P eval T w N ≤ 0) ∧
    ¬ ExploitsStream W eval P T := by
  intro P T
  have hday : ∀ n, ∀ w ∈ W.atDay n, dayProfit P eval T w n ≤ 0 := by
    intro n w hw
    unfold dayProfit T P greedyPredictableMarket
    rw [← execProfit_eq_portfolioProfit]
    exact greedyPrice_profit_nonpos eval _ w (hW01 w (W.anti (Nat.zero_le n) hw))
  have hworld : ∀ N, ∀ w ∈ W.atDay N, worldProfit P eval T w N ≤ 0 := by
    intro N w hw
    unfold worldProfit
    exact Finset.sum_nonpos fun n hn =>
      hday n w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw)
  refine ⟨hday, hworld, fun ⟨_, hhi⟩ => ?_⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi 0
  linarith [hworld N w hw]

end GreedyPredictable

/-- **Impossibility for Simultaneous Discontinuous Strategies
(`simultaneous_discontinuous_no_marketMaker_cap`)**:
On `World = Bool` (`eval false () = 0`, `eval true () = 1`), the discontinuous simultaneous
step strategy `S P n := if P n () ≤ 1/2 then +1 else -1` guarantees that for **EVERY**
`[0, 1]`-valued market `P` and EVERY day `n`, some world `w ∈ {false, true}` achieves
`dayProfit ≥ 1 / 2`!
Together with `greedyPredictableMarket_not_exploits` (predictable `≤ 0`), `Existence.lean`
(continuous simultaneous `≤ ε`), and `blackwellMarket_worldProfit_sq_bound` (discontinuous
simultaneous still capped at `O(√T)` cumulative profit!), this yields a sharp 3-way separation. -/
theorem simultaneous_discontinuous_no_marketMaker_cap :
    ∃ (eval : Bool → Unit → ℚ) (S : Market Unit ℚ → Trader Unit ℚ),
      (∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) ∧
      IsCausal S ∧
      ∀ (P : Market Unit ℚ), (∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1) →
        ∀ n, ∃ w : Bool, (1 / 2 : ℚ) ≤ dayProfit P eval (S P) w n := by
  let eval : Bool → Unit → ℚ := fun w _ => if w then 1 else 0
  let S : Market Unit ℚ → Trader Unit ℚ :=
    fun P n => if P n () ≤ 1 / 2 then Finsupp.single () 1 else Finsupp.single () (-1)
  refine ⟨eval, S, ?_, ?_, ?_⟩
  · intro w _; cases w <;> simp [eval]
  · intro P Q n hPQ
    dsimp [S]
    rw [congrFun (hPQ n le_rfl) ()]
  · intro P _ n
    dsimp [dayProfit, S]
    by_cases h : P n () ≤ 1 / 2
    · refine ⟨true, ?_⟩
      simp only [h, ↓reduceIte, portfolioProfit_single, eval, one_mul]
      linarith
    · refine ⟨false, ?_⟩
      simp only [h, ↓reduceIte, portfolioProfit_single, eval, Bool.false_eq_true]
      linarith

end PredictableVsSimultaneous

/-! ## §5 Kernel-Verified Executable `ℚ` Benchmarks (`rfl` / `decide`) -/

section ExecutableBenchmarks

/-- Concrete 2-world Boolean claim valuation (`eval false () = 0`, `eval true () = 1`). -/
def boolEval : Bool → Unit → ℚ := fun w _ => if w then 1 else 0

/-- Constant `+1` buy strategy (`ExecPortfolio Unit ℚ`). -/
def buyOneStrat : ℕ → (Unit → ℚ) → ExecPortfolio Unit ℚ := fun _ _ => [((), 1)]

/-- Discontinuous simultaneous step trader: buys `+1` when `V () ≤ 1/2`, sells `-1` otherwise. -/
def discStepStrat : ℕ → (Unit → ℚ) → ExecPortfolio Unit ℚ :=
  fun _ V => if V () ≤ 1 / 2 then [((), 1)] else [((), -1)]

/-- Kernel-verified `ℚ` trajectory of `mwuMarket` (`η = 1/4`, `M = 1`) against `buyOneStrat`:
* Day 0: uniform prior `P 0 () = 1/2`.
* Day 1: after `+1` buy (`profit(true) = +1/2, profit(false) = -1/2`), MWU shifts smoothly to
  `P 1 () = 15 / 28 > 1/2`! -/
theorem mwuMarket_bool_bench :
    mwuMarket boolEval (1 / 4 : ℚ) (1 : ℚ) buyOneStrat 0 () = 1 / 2 ∧
    mwuMarket boolEval (1 / 4 : ℚ) (1 : ℚ) buyOneStrat 1 () = 15 / 28 := by
  constructor
  · simp [mwuMarket, mixturePrice, normWeights, mwuMarketWeights, boolEval]
  · simp [mwuMarket, mixturePrice, normWeights, mwuMarketWeights, mwuMarketStep,
      boolEval, buyOneStrat, execProfit]
    norm_num

/-- Kernel-verified `ℚ` trajectory of parameter-free `blackwellMarket` against `discStepStrat`:
* Day 0: `S_0 = (0, 0)` ⟹ uniform `P 0 () = 1/2` ⟹ trader buys `+1` ⟹ `S_1 = (-1/2, +1/2)`.
* Day 1: `S_1_+ = (0, 1/2)` ⟹ `P 1 () = 1` ⟹ trader sells `-1` ⟹ `S_2 = (+1/2, +1/2)`.
* Day 2: `S_2_+ = (1/2, 1/2)` ⟹ `P 2 () = 1/2` (mean-reverting oscillation, `O(√T)` profit!). -/
theorem blackwellMarket_bool_bench :
    blackwellMarket boolEval discStepStrat 0 () = 1 / 2 ∧
    blackwellMarket boolEval discStepStrat 1 () = 1 ∧
    blackwellMarket boolEval discStepStrat 2 () = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [blackwellMarket, mixturePrice, blackwellDist, blackwellMarketState, boolEval]
  · simp [blackwellMarket, mixturePrice, blackwellDist, blackwellMarketState,
      blackwellMarketStep, boolEval, discStepStrat, execProfit]
    norm_num
  · simp [blackwellMarket, mixturePrice, blackwellDist, blackwellMarketState,
      blackwellMarketStep, boolEval, discStepStrat, execProfit]
    norm_num

/-- Kernel-verified `ℚ` trajectory of `greedyPredictableMarket` against a predictable trader
buying `+1` on day 0 and selling `-1` on day 1: prices immediately snap to `1` then `0`! -/
theorem greedyPredictableMarket_bench :
    let strat : List (Unit → ℚ) → ExecPortfolio Unit ℚ :=
      fun h => if h.length = 0 then [((), 1)] else [((), -1)]
    greedyPredictableMarket strat 0 () = 1 ∧
    greedyPredictableMarket strat 1 () = 0 := by
  constructor <;>
    simp [greedyPredictableMarket, greedyPredictableHist, greedyPrice, netShares]

end ExecutableBenchmarks

end Rati.LogicalInduction.Online
