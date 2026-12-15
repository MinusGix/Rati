/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Rati.LogicalInduction.Online

/-!
# Computable Defensive Logical Induction via 1D Rational Bisection (`ℝ`-Free over `ℚ`)

This module implements **Pillar 1 — Computable Defensive Logical Induction** over `ℚ` with
zero Sperner fixed-point grids, zero real numbers `ℝ`, zero `log`/`exp`, and 100% kernel-executable
algorithms:

## Architecture & Main Results

1. **§1 1D Rational Bisection Defensive Forecasting (`O(log₂(1/ε))` per step, ZERO Sperner)**:
   * `bisectStep`, `bisectIter`, `bisectForecast`, `defensiveForecast`: 100% executable 1D
     rational bisection maintaining `0 ≤ D a` and `D b ≤ 0` with `b - a = 1 / 2^k`.
   * `bisectZero_in_unit`, `bisectZero_abs_le`, and **`defensiveForecast_steering_bound`**:
     for EVERY `L`-Lipschitz rational function `D : ℚ → ℚ` on `[0, 1]` and EVERY `y ∈ [0, 1]`,
     `D (defensiveForecast D k) * (y - defensiveForecast D k) ≤ L / 2^k`.
   * Multi-critic Shafer–Vovk Defensive Forecasting (`defensiveState`, `defensivePot`,
     `defensiveForecastSeq`) with computable precision schedule
     `bisectSteps M = if M ≤ 1 then 0 else Nat.log 2 ⌈M⌉₊ + 1`.
   * `defensive_potential_step_le` and **`defensive_forecasting_regret_bound_rat`**:
     for EVERY horizon `T`, EVERY adaptive `[0, 1]` outcome adversary, and EVERY continuous
     `L`-Lipschitz `B`-bounded critic `i : ι` (even critics inspecting TODAY'S forecast `p_t`!):
     `(∑_{t < T} c i t (p_t) * (y_t - p_t))^2 ≤ (2 + |ι| * B^2) * T`.

2. **§2 Dynamic-Vocabulary Executable Anytime Logical Inductor & Unification**:
   * `DynDeductiveStream Φ`: dynamic deductive stream delivering a day-`t` query `query t` and
     finite batches of newly deduced truths/refutations `deducedAt t`, inducing a shrinking
     `WorldStream World` via `DynDeductiveStream.toWorldStream`.
   * Concrete continuous `L`-Lipschitz critics: deductive truth/refutation critics
     (`provedCritic`, `refutedCritic`), `ctsIndBetween` calibration critics (`calibWindowCritic`),
     and self-referential Liar critics (`liarCritic`).
   * Executable Sequential Defensive Logical Inductor (`seqDefLIPrice`, `seqDefLIMarket`) with:
     - **`seqDefLI_critic_regret_bound_rat`**: explicit `O(√T)` cumulative profit bound against
       every continuous price-dependent critic in the bank.
     - **`seqDefLI_settled_deduction_mistake_bound`**: explicit `((badDays.card) * ε)^2 ≤ C * T`
       mistake bound on both proved and refuted deductive claims.
     - **`defensive_unifies_blackwell_and_lia`**: formal bridge proving that (a) for
       price-independent critics (`L = 0`), defensive forecasting collapses to exact zero-slack
       Blackwell steering (`Online.blackwell_coord_sq_le`), and (b) via `ℚ`-exact Abel summation,
       any `O(√T)` defensive forecast sequence satisfies `¬ ExploitsStream` against the
       harmonic-budgeted (`1 / (t + 1)`) versions of every critic in the bank!

3. **§3 Kernel-Verified Executable Benchmarks**:
   * `bench_defensive_liar_bisection`: exact convergence `defensiveForecast (fun p => 1/2 - p) 4
     = 1/2` on the self-referential Liar critic in 1 bisection step, zero Sperner!
   * `bench_seqDefLI_trajectory`: 3-round executable trajectory of `defensiveState` against a
     bias critic and a continuous `FairBot` (`ctsIndGt`) threshold critic exercising left boundary,
     right boundary, and 4-step interior bisection, verifying exact rational forecasts and the
     quadratic potential bound directly in Lean's kernel.
-/

namespace Rati.LogicalInduction.DefensiveLI

open scoped BigOperators
open Rati.Math Rati.LogicalInduction Rati.LogicalInduction.Online

/-! ## §1 1D Rational Bisection Defensive Forecasting (`O(log₂(1/ε))` per step) -/

section BisectionDefensiveForecasting

/-- A rational function `f : ℚ → ℚ` is `L`-Lipschitz on the unit interval `[0, 1]`. -/
def IsLipschitzOnUnit (f : ℚ → ℚ) (L : ℚ) : Prop :=
  ∀ x y : ℚ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |f x - f y| ≤ L * |x - y|

theorem IsLipschitzOnUnit.nonneg {f : ℚ → ℚ} {L : ℚ} (hL : IsLipschitzOnUnit f L) : 0 ≤ L := by
  have h := hL 1 0 (by norm_num) le_rfl le_rfl (by norm_num)
  simpa using le_trans (abs_nonneg (f 1 - f 0)) h

theorem IsLipschitzOnUnit.mono {f : ℚ → ℚ} {L₁ L₂ : ℚ}
    (hL : IsLipschitzOnUnit f L₁) (hle : L₁ ≤ L₂) : IsLipschitzOnUnit f L₂ :=
  fun x y hx0 hx1 hy0 hy1 =>
    le_trans (hL x y hx0 hx1 hy0 hy1) (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

theorem IsLipschitzOnUnit.const (c : ℚ) : IsLipschitzOnUnit (fun _ => c) 0 := by
  intro x y _ _ _ _
  simp

theorem IsLipschitzOnUnit.linear (a b : ℚ) : IsLipschitzOnUnit (fun p => a * p + b) |a| := by
  intro x y _ _ _ _
  have h : (a * x + b) - (a * y + b) = a * (x - y) := by ring
  rw [h, abs_mul]

/-- Elementary contraction property of `max c ·` over `ℚ`. -/
theorem abs_max_sub_max_le (c a b : ℚ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

/-- Elementary contraction property of `min c ·` over `ℚ`. -/
theorem abs_min_sub_min_le (c a b : ℚ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_right hb]

/-- Elementary 2-argument Lipschitz bound for `min`:
`|min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂|`. -/
theorem abs_min_sub_min_le_max (a₁ b₁ a₂ b₂ : ℚ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  rw [abs_le]
  have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
  have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
  constructor
  · have h1 : min a₂ b₂ - max |a₁ - a₂| |b₁ - b₂| ≤ a₁ := by
      have := min_le_left a₂ b₂; linarith
    have h2 : min a₂ b₂ - max |a₁ - a₂| |b₁ - b₂| ≤ b₁ := by
      have := min_le_right a₂ b₂; linarith
    linarith [le_min h1 h2]
  · have h1 : min a₁ b₁ - max |a₁ - a₂| |b₁ - b₂| ≤ a₂ := by
      have := min_le_left a₁ b₁; linarith
    have h2 : min a₁ b₁ - max |a₁ - a₂| |b₁ - b₂| ≤ b₂ := by
      have := min_le_right a₁ b₁; linarith
    linarith [le_min h1 h2]

theorem IsLipschitzOnUnit.ctsIndGt {δ : ℚ} (hδ : 0 < δ) (a : ℚ) :
    IsLipschitzOnUnit (fun p => ctsIndGt δ p a) (1 / δ) := by
  intro x y _ _ _ _
  unfold Rati.Math.ctsIndGt
  calc |max 0 (min 1 ((x - a) / δ)) - max 0 (min 1 ((y - a) / δ))|
      ≤ |min 1 ((x - a) / δ) - min 1 ((y - a) / δ)| := abs_max_sub_max_le 0 _ _
    _ ≤ |(x - a) / δ - (y - a) / δ| := abs_min_sub_min_le 1 _ _
    _ = |(x - y) / δ| := by congr 1; ring
    _ = |x - y| / |δ| := abs_div _ _
    _ = (1 / δ) * |x - y| := by rw [abs_of_pos hδ]; ring

theorem IsLipschitzOnUnit.ctsIndLt {δ : ℚ} (hδ : 0 < δ) (b : ℚ) :
    IsLipschitzOnUnit (fun p => ctsIndLt δ p b) (1 / δ) := by
  intro x y _ _ _ _
  unfold Rati.Math.ctsIndLt Rati.Math.ctsIndGt
  calc |max 0 (min 1 ((b - x) / δ)) - max 0 (min 1 ((b - y) / δ))|
      ≤ |min 1 ((b - x) / δ) - min 1 ((b - y) / δ)| := abs_max_sub_max_le 0 _ _
    _ ≤ |(b - x) / δ - (b - y) / δ| := abs_min_sub_min_le 1 _ _
    _ = |-(x - y) / δ| := by congr 1; ring
    _ = |-(x - y)| / |δ| := abs_div _ _
    _ = (1 / δ) * |x - y| := by rw [abs_neg, abs_of_pos hδ]; ring

theorem IsLipschitzOnUnit.ctsIndBetween {δ : ℚ} (hδ : 0 < δ) (a b : ℚ) :
    IsLipschitzOnUnit (fun p => ctsIndBetween δ a b p) (1 / δ) := by
  intro x y hx0 hx1 hy0 hy1
  unfold Rati.Math.ctsIndBetween
  refine le_trans (abs_min_sub_min_le_max _ _ _ _) (max_le ?_ ?_)
  · exact IsLipschitzOnUnit.ctsIndGt hδ a x y hx0 hx1 hy0 hy1
  · exact IsLipschitzOnUnit.ctsIndLt hδ b x y hx0 hx1 hy0 hy1

/-- Linear combinations `D(p) = ∑ i, G i * f i p` of `L`-Lipschitz functions are
`((∑ i, |G i|) * L)`-Lipschitz on `[0, 1]`. -/
theorem IsLipschitzOnUnit.sum_mul {ι : Type*} [Fintype ι]
    (G : ι → ℚ) (f : ι → ℚ → ℚ) {L : ℚ}
    (hf : ∀ i, IsLipschitzOnUnit (f i) L) :
    IsLipschitzOnUnit (fun p => ∑ i : ι, G i * f i p) ((∑ i : ι, |G i|) * L) := by
  intro x y hx0 hx1 hy0 hy1
  calc |(∑ i : ι, G i * f i x) - (∑ i : ι, G i * f i y)|
      = |∑ i : ι, G i * (f i x - f i y)| := by
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : ι, |G i * (f i x - f i y)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |G i| * |f i x - f i y| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : ι, |G i| * (L * |x - y|) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hf i x y hx0 hx1 hy0 hy1) (abs_nonneg _)
    _ = (∑ i : ι, |G i|) * L * |x - y| := by
        rw [← Finset.sum_mul, mul_assoc]

/-- Single step of 1D rational bisection maintaining `D(lo) ≥ 0` and `D(hi) ≤ 0`. -/
def bisectStep (D : ℚ → ℚ) (lo hi : ℚ) : ℚ × ℚ :=
  let m := (lo + hi) / 2
  if 0 ≤ D m then (m, hi) else (lo, m)

/-- `k`-step iterated 1D rational bisection on `[lo, hi]`. -/
def bisectIter (D : ℚ → ℚ) (lo hi : ℚ) : ℕ → ℚ × ℚ
  | 0 => (lo, hi)
  | k + 1 =>
    let p := bisectIter D lo hi k
    bisectStep D p.1 p.2

/-- Left endpoint after `k` bisection steps on `[0, 1]`. -/
def bisectForecast (D : ℚ → ℚ) (k : ℕ) : ℚ :=
  (bisectIter D 0 1 k).1

/-- **Computable 1D Shafer–Vovk Defensive Forecaster (`defensiveForecast`)**:
- If `D 0 ≤ 0`: outputs `0` (`D 0 * (y - 0) ≤ 0` for all `y ∈ [0, 1]`).
- Else if `0 ≤ D 1`: outputs `1` (`D 1 * (y - 1) ≤ 0` for all `y ∈ [0, 1]`).
- Otherwise `D 0 > 0` and `D 1 < 0`: runs `k` steps of 1D rational bisection on `[0, 1]`. -/
def defensiveForecast (D : ℚ → ℚ) (k : ℕ) : ℚ :=
  if D 0 ≤ 0 then 0
  else if 0 ≤ D 1 then 1
  else bisectForecast D k

/-- Interval containment and exact halving invariant of `bisectIter`. -/
theorem bisectIter_bounds (D : ℚ → ℚ) {lo hi : ℚ} (hle : lo ≤ hi) (k : ℕ) :
    let ab := bisectIter D lo hi k
    lo ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ hi ∧ ab.2 - ab.1 = (hi - lo) / (2 : ℚ) ^ k := by
  induction k with
  | zero =>
    simp only [bisectIter, pow_zero, div_one]
    exact ⟨le_rfl, hle, le_rfl, trivial⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, hlen⟩
    dsimp only [bisectIter, bisectStep]
    split_ifs
    · refine ⟨by linarith, by linarith, h3, ?_⟩
      rw [pow_succ]
      linarith [show (bisectIter D lo hi k).2 - ((bisectIter D lo hi k).1 +
          (bisectIter D lo hi k).2) / 2 =
          ((bisectIter D lo hi k).2 - (bisectIter D lo hi k).1) / 2 by ring,
        show (hi - lo) / ((2 : ℚ) ^ k * 2) = ((hi - lo) / (2 : ℚ) ^ k) / 2 by ring]
    · refine ⟨h1, by linarith, by linarith, ?_⟩
      rw [pow_succ]
      linarith [show ((bisectIter D lo hi k).1 + (bisectIter D lo hi k).2) / 2 -
          (bisectIter D lo hi k).1 =
          ((bisectIter D lo hi k).2 - (bisectIter D lo hi k).1) / 2 by ring,
        show (hi - lo) / ((2 : ℚ) ^ k * 2) = ((hi - lo) / (2 : ℚ) ^ k) / 2 by ring]

/-- **Exact Sign-Bracketing Invariant (`bisectIter_invariant`)**:
Starting from `0 ≤ D lo` and `D hi ≤ 0` with `lo ≤ hi`, after `k` steps
`(a, b) = bisectIter D lo hi k` satisfies `lo ≤ a ≤ b ≤ hi`, `b - a = (hi - lo) / 2^k`,
`0 ≤ D a`, and `D b ≤ 0`. -/
theorem bisectIter_invariant (D : ℚ → ℚ) {lo hi : ℚ} (hle : lo ≤ hi)
    (hlo : 0 ≤ D lo) (hhi : D hi ≤ 0) (k : ℕ) :
    let ab := bisectIter D lo hi k
    lo ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ hi ∧
      ab.2 - ab.1 = (hi - lo) / (2 : ℚ) ^ k ∧
      0 ≤ D ab.1 ∧ D ab.2 ≤ 0 := by
  have hb := bisectIter_bounds D hle k
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ?_⟩
  clear hb
  induction k with
  | zero => exact ⟨hlo, hhi⟩
  | succ k ih =>
    dsimp only [bisectIter, bisectStep]
    split_ifs with hm
    · exact ⟨hm, ih.2⟩
    · exact ⟨ih.1, (not_le.mp hm).le⟩

/-- `bisectForecast D k` always lies in `[0, 1]`. -/
theorem bisectZero_in_unit (D : ℚ → ℚ) (k : ℕ) :
    0 ≤ bisectForecast D k ∧ bisectForecast D k ≤ 1 := by
  have hb := bisectIter_bounds D (lo := 0) (hi := 1) (by norm_num) k
  exact ⟨hb.1, le_trans hb.2.1 hb.2.2.1⟩

/-- `defensiveForecast D k` always lies in `[0, 1]`. -/
theorem defensiveForecast_in_unit (D : ℚ → ℚ) (k : ℕ) :
    0 ≤ defensiveForecast D k ∧ defensiveForecast D k ≤ 1 := by
  unfold defensiveForecast
  split_ifs
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · exact bisectZero_in_unit D k

/-- **Approximate Zero Theorem (`bisectZero_abs_le`)**:
If `D` is `L`-Lipschitz on `[0, 1]` with `0 ≤ D 0` and `D 1 ≤ 0`, then
`|D (bisectForecast D k)| ≤ L / 2^k`! -/
theorem bisectZero_abs_le (D : ℚ → ℚ) {L : ℚ} (hL : IsLipschitzOnUnit D L)
    (h0 : 0 ≤ D 0) (h1 : D 1 ≤ 0) (k : ℕ) :
    |D (bisectForecast D k)| ≤ L / (2 : ℚ) ^ k := by
  have hinv := bisectIter_invariant D (lo := 0) (hi := 1) (by norm_num) h0 h1 k
  rcases hinv with ⟨ha0, hab, hb1, hlen, hDa, hDb⟩
  have ha1 : (bisectIter D 0 1 k).1 ≤ 1 := le_trans hab hb1
  have hb0 : 0 ≤ (bisectIter D 0 1 k).2 := le_trans ha0 hab
  have hlip := hL (bisectIter D 0 1 k).1 (bisectIter D 0 1 k).2 ha0 ha1 hb0 hb1
  have habs_x : |(bisectIter D 0 1 k).1 - (bisectIter D 0 1 k).2| = 1 / (2 : ℚ) ^ k := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), hlen, sub_zero]
  rw [habs_x] at hlip
  have hDa_le :
      D (bisectIter D 0 1 k).1 ≤ |D (bisectIter D 0 1 k).1 - D (bisectIter D 0 1 k).2| := by
    have hdiff :
        D (bisectIter D 0 1 k).1 ≤ D (bisectIter D 0 1 k).1 - D (bisectIter D 0 1 k).2 := by
      linarith
    exact le_trans hdiff (le_abs_self _)
  unfold bisectForecast
  rw [abs_of_nonneg hDa]
  calc D (bisectIter D 0 1 k).1
      ≤ L * (1 / (2 : ℚ) ^ k) := le_trans hDa_le hlip
    _ = L / (2 : ℚ) ^ k := by ring

/-- **FLAGSHIP 1D BISECTION STEERING THEOREM (`defensiveForecast_steering_bound`)**:
For **ANY** `L`-Lipschitz function `D : ℚ → ℚ` on `[0, 1]`, **ANY** bisection depth `k : ℕ`, and
**ANY** outcome `y ∈ [0, 1]`:
`D (defensiveForecast D k) * (y - defensiveForecast D k) ≤ L / 2^k`! -/
theorem defensiveForecast_steering_bound (D : ℚ → ℚ) {L : ℚ} (hL : IsLipschitzOnUnit D L)
    (k : ℕ) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    D (defensiveForecast D k) * (y - defensiveForecast D k) ≤ L / (2 : ℚ) ^ k := by
  have hL0 : 0 ≤ L := hL.nonneg
  have hrhs_nn : 0 ≤ L / (2 : ℚ) ^ k := div_nonneg hL0 (pow_nonneg (by norm_num) k)
  unfold defensiveForecast
  split_ifs with h0 h1
  · rw [sub_zero]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg h0 hy0) hrhs_nn
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)) hrhs_nn
  · have h0' : 0 ≤ D 0 := (not_le.mp h0).le
    have h1' : D 1 ≤ 0 := (not_le.mp h1).le
    have hinv := bisectIter_invariant D (lo := 0) (hi := 1) (by norm_num) h0' h1' k
    have hDp_nn : 0 ≤ D (bisectForecast D k) := hinv.2.2.2.2.1
    have hp0 : 0 ≤ bisectForecast D k := hinv.1
    have habs := bisectZero_abs_le D hL h0' h1' k
    rw [abs_of_nonneg hDp_nn] at habs
    have hdiff_le : y - bisectForecast D k ≤ 1 := by linarith
    calc D (bisectForecast D k) * (y - bisectForecast D k)
        ≤ D (bisectForecast D k) * 1 := mul_le_mul_of_nonneg_left hdiff_le hDp_nn
      _ = D (bisectForecast D k) := mul_one _
      _ ≤ L / (2 : ℚ) ^ k := habs

/-! ### Computable Precision Schedule & Multi-Critic Shafer–Vovk Potential -/

/-- Computable number of bisection steps `k = O(log₂ M)` guaranteeing `M ≤ 2^k`
(so `M / 2^k ≤ 1`). -/
def bisectSteps (M : ℚ) : ℕ :=
  if M ≤ 1 then 0 else Nat.log 2 ⌈M⌉₊ + 1

/-- Computable number of bisection steps guaranteeing `M / 2^k ≤ δ` for `δ > 0`. -/
def bisectStepsFor (M δ : ℚ) : ℕ :=
  bisectSteps (M / δ)

theorem le_two_pow_bisectSteps (M : ℚ) : M ≤ (2 : ℚ) ^ bisectSteps M := by
  unfold bisectSteps
  split_ifs with h
  · simpa using h
  · have hceil : M ≤ (⌈M⌉₊ : ℚ) := Nat.le_ceil M
    have hlt : ⌈M⌉₊ < 2 ^ (Nat.log 2 ⌈M⌉₊ + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌈M⌉₊
    have hq : (⌈M⌉₊ : ℚ) ≤ (2 : ℚ) ^ (Nat.log 2 ⌈M⌉₊ + 1) := by
      exact_mod_cast hlt.le
    exact le_trans hceil hq

theorem div_two_pow_bisectSteps_le_one (M : ℚ) :
    M / (2 : ℚ) ^ bisectSteps M ≤ 1 := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ bisectSteps M := pow_pos (by norm_num) _
  exact (div_le_one hpos).mpr (le_two_pow_bisectSteps M)

theorem div_two_pow_bisectStepsFor_le (M : ℚ) {δ : ℚ} (hδ : 0 < δ) :
    M / (2 : ℚ) ^ bisectStepsFor M δ ≤ δ := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ bisectStepsFor M δ := pow_pos (by norm_num) _
  have h := le_two_pow_bisectSteps (M / δ)
  have h1 : M ≤ δ * (2 : ℚ) ^ bisectStepsFor M δ := by
    have := (div_le_iff₀ hδ).mp h
    simpa [bisectStepsFor, mul_comm] using this
  exact (div_le_iff₀ hpos).mpr h1

section MultiCriticDefensive

variable {ι : Type*} [Fintype ι]

/-- Aggregate Shafer–Vovk critic steering direction `D(p) = ∑ i, G i * c i t p`. -/
def defensiveDir (c : ι → ℕ → ℚ → ℚ) (G : ι → ℚ) (t : ℕ) (p : ℚ) : ℚ :=
  ∑ i : ι, G i * c i t p

/-- Computable per-round bisection depth `k_t = bisectSteps ((∑ i, |G i|) * L)`. -/
def defensivePrecision (L : ℚ) (G : ι → ℚ) : ℕ :=
  bisectSteps ((∑ i : ι, |G i|) * L)

/-- Computable single-step defensive forecast from cumulative critic state `G`. -/
def defensiveAction (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (G : ι → ℚ) (t : ℕ) : ℚ :=
  defensiveForecast (defensiveDir c G t) (defensivePrecision L G)

/-- Quadratic Shafer–Vovk defensive forecasting potential `Φ(G) = ∑ i, (G i)^2`. -/
def defensivePot (G : ι → ℚ) : ℚ :=
  ∑ i : ι, G i ^ 2

theorem defensivePot_nonneg (G : ι → ℚ) : 0 ≤ defensivePot G :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem defensivePot_zero : defensivePot (fun _ : ι => (0 : ℚ)) = 0 := by
  simp [defensivePot]

theorem defensiveAction_in_unit (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (G : ι → ℚ) (t : ℕ) :
    0 ≤ defensiveAction c L G t ∧ defensiveAction c L G t ≤ 1 :=
  defensiveForecast_in_unit _ _

/-- **Single-Step Defensive Potential Inequality (`defensive_potential_step_le`)**:
Against ANY `L`-Lipschitz, `B`-bounded bank of continuous critics `c` (which may inspect TODAY'S
forecast `p = defensiveAction c L G t`!) and ANY outcome `y ∈ [0, 1]`:
`defensivePot (G + c_t(p) * (y - p)) ≤ defensivePot G + 2 + |ι| * B^2`! -/
theorem defensive_potential_step_le (c : ι → ℕ → ℚ → ℚ) {L B : ℚ}
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    (G : ι → ℚ) (t : ℕ) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let p := defensiveAction c L G t
    defensivePot (fun i => G i + c i t p * (y - p)) ≤
      defensivePot G + 2 + (Fintype.card ι : ℚ) * B ^ 2 := by
  intro p
  have hp := defensiveAction_in_unit c L G t
  have hD_lip : IsLipschitzOnUnit (defensiveDir c G t) ((∑ i : ι, |G i|) * L) :=
    IsLipschitzOnUnit.sum_mul G (fun i => c i t) (fun i => hlip i t)
  have hsteer : defensiveDir c G t p * (y - p) ≤ 1 :=
    le_trans
      (defensiveForecast_steering_bound (defensiveDir c G t) hD_lip
        (defensivePrecision L G) hy0 hy1)
      (div_two_pow_bisectSteps_le_one _)
  have hexpand :
      defensivePot (fun i => G i + c i t p * (y - p)) =
        defensivePot G + 2 * (defensiveDir c G t p * (y - p)) +
          ∑ i : ι, (c i t p * (y - p)) ^ 2 := by
    unfold defensivePot defensiveDir
    calc ∑ i : ι, (G i + c i t p * (y - p)) ^ 2
        = ∑ i : ι, (G i ^ 2 + 2 * (G i * c i t p * (y - p)) + (c i t p * (y - p)) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : ι, G i ^ 2) + 2 * (∑ i : ι, G i * c i t p * (y - p)) +
            ∑ i : ι, (c i t p * (y - p)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i : ι, G i ^ 2) + 2 * ((∑ i : ι, G i * c i t p) * (y - p)) +
            ∑ i : ι, (c i t p * (y - p)) ^ 2 := by
          rw [Finset.sum_mul]
  have hnorm : ∑ i : ι, (c i t p * (y - p)) ^ 2 ≤ (Fintype.card ι : ℚ) * B ^ 2 := by
    calc ∑ i : ι, (c i t p * (y - p)) ^ 2
        ≤ ∑ _i : ι, B ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci : |c i t p| ≤ B := hbound i t p hp.1 hp.2
          have hci_sq : c i t p ^ 2 ≤ B ^ 2 := by
            have h1 : |c i t p| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (c i t p)]
            simpa [sq_abs] using h1
          have hdiff_sq : (y - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
          rw [mul_pow]
          nlinarith [sq_nonneg (c i t p), sq_nonneg (y - p)]
      _ = (Fintype.card ι : ℚ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- Computable cumulative signed critic-profit state `G_t : ι → ℚ` of multi-critic defensive
forecasting against an **adaptive** `[0, 1]` outcome adversary `adv : ℕ → ℚ → ℚ` (which observes
today's forecast `p_t` before choosing `y_t`). -/
def defensiveState (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (adv : ℕ → ℚ → ℚ) : ℕ → ι → ℚ
  | 0 => fun _ => 0
  | t + 1 =>
    let G := defensiveState c L adv t
    let p := defensiveAction c L G t
    let y := adv t p
    fun i => G i + c i t p * (y - p)

/-- Day-`t` forecast `p_t ∈ [0, 1]` produced by multi-critic defensive forecasting. -/
def defensiveForecastSeq (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  defensiveAction c L (defensiveState c L adv t) t

/-- Day-`t` realized outcome `y_t` chosen by the adaptive adversary `adv`. -/
def defensiveOutcome (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  adv t (defensiveForecastSeq c L adv t)

theorem defensiveForecastSeq_in_unit (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (adv : ℕ → ℚ → ℚ) (t : ℕ) :
    0 ≤ defensiveForecastSeq c L adv t ∧ defensiveForecastSeq c L adv t ≤ 1 :=
  defensiveAction_in_unit c L _ t

/-- Exact cumulative profit identity for `defensiveState`. -/
theorem defensiveState_eq_sum (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (adv : ℕ → ℚ → ℚ) (T : ℕ) (i : ι) :
    defensiveState c L adv T i =
      ∑ t ∈ Finset.range T,
        c i t (defensiveForecastSeq c L adv t) *
          (defensiveOutcome c L adv t - defensiveForecastSeq c L adv t) := by
  induction T with
  | zero => simp [defensiveState]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- **Anytime Quadratic Potential Bound (`defensive_potential_bound`)**:
`defensivePot (defensiveState c L adv T) ≤ (2 + |ι| * B^2) * T`. -/
theorem defensive_potential_bound (c : ι → ℕ → ℚ → ℚ) {L B : ℚ}
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1)
    (T : ℕ) :
    defensivePot (defensiveState c L adv T) ≤ (2 + (Fintype.card ι : ℚ) * B ^ 2) * (T : ℚ) := by
  induction T with
  | zero =>
    change defensivePot (fun _ : ι => (0 : ℚ)) ≤ _
    rw [defensivePot_zero]
    simp
  | succ T ih =>
    have hp := defensiveForecastSeq_in_unit c L adv T
    have hy := hadv T (defensiveForecastSeq c L adv T) hp.1 hp.2
    dsimp only [defensiveForecastSeq] at hy
    have hstep := defensive_potential_step_le c hlip hbound
      (defensiveState c L adv T) T hy.1 hy.2
    dsimp only at hstep
    change defensivePot (fun i => defensiveState c L adv T i +
      c i T (defensiveAction c L (defensiveState c L adv T) T) *
        (adv T (defensiveAction c L (defensiveState c L adv T) T) -
          defensiveAction c L (defensiveState c L adv T) T)) ≤ _
    push_cast
    linarith

/-- **FLAGSHIP `ℚ`-EXACT MULTI-CRITIC DEFENSIVE FORECASTING REGRET BOUND
(`defensive_forecasting_regret_bound_rat`)**:
For **EVERY** horizon `T : ℕ`, **EVERY** adaptive `[0, 1]` outcome adversary `adv`, and **EVERY**
continuous `L`-Lipschitz `B`-bounded critic `i : ι` (even critics inspecting TODAY'S forecast
`p_t`!):
`(∑_{t < T} c i t (p_t) * (y_t - p_t))^2 ≤ (2 + |ι| * B^2) * T`! -/
theorem defensive_forecasting_regret_bound_rat (c : ι → ℕ → ℚ → ℚ) {L B : ℚ}
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1)
    (T : ℕ) (i : ι) :
    (∑ t ∈ Finset.range T,
      c i t (defensiveForecastSeq c L adv t) *
        (defensiveOutcome c L adv t - defensiveForecastSeq c L adv t)) ^ 2 ≤
      (2 + (Fintype.card ι : ℚ) * B ^ 2) * (T : ℚ) := by
  rw [← defensiveState_eq_sum c L adv T i]
  have hsingle : defensiveState c L adv T i ^ 2 ≤ defensivePot (defensiveState c L adv T) :=
    Finset.single_le_sum (f := fun j => defensiveState c L adv T j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_trans hsingle (defensive_potential_bound c hlip hbound adv hadv T)

/-- Time-averaged `O(1/√T)` rate of multi-critic defensive forecasting over `ℚ`. -/
theorem defensive_forecasting_avg_regret_bound_rat (c : ι → ℕ → ℚ → ℚ) {L B : ℚ}
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1)
    {T : ℕ} (hT : 0 < T) (i : ι) :
    ((∑ t ∈ Finset.range T,
      c i t (defensiveForecastSeq c L adv t) *
        (defensiveOutcome c L adv t - defensiveForecastSeq c L adv t)) / (T : ℚ)) ^ 2 ≤
      (2 + (Fintype.card ι : ℚ) * B ^ 2) / (T : ℚ) := by
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hT
  have hreg := defensive_forecasting_regret_bound_rat c hlip hbound adv hadv T i
  rw [div_pow, div_le_div_iff₀ (pow_pos hTpos 2) hTpos]
  calc _ ≤ ((2 + (Fintype.card ι : ℚ) * B ^ 2) * (T : ℚ)) * (T : ℚ) :=
        mul_le_mul_of_nonneg_right hreg hTpos.le
    _ = (2 + (Fintype.card ι : ℚ) * B ^ 2) * (T : ℚ) ^ 2 := by ring

end MultiCriticDefensive

end BisectionDefensiveForecasting

/-! ## §2 Dynamic-Vocabulary Executable Anytime Logical Inductor & Unification -/

section DynamicLogicalInductor

/-- A dynamic deductive stream over claim vocabulary `Φ`:
on each day `t : ℕ`, a query claim `query t : Φ` is presented, together with a finite list
`deducedAt t : List (Φ × Bool)` of newly deduced truth assignments (`true` = proved `1`,
`false` = refuted `0`). -/
structure DynDeductiveStream (Φ : Type*) where
  /-- Query claim priced on day `t`. -/
  query : ℕ → Φ
  /-- Finite batch of newly deduced facts (`true` = proved, `false` = refuted) on day `t`. -/
  deducedAt : ℕ → List (Φ × Bool)

namespace DynDeductiveStream

variable {Φ : Type*}

/-- Cumulative list of all deductive facts deduced through day `t` (inclusive). -/
def deducedUpTo (D : DynDeductiveStream Φ) : ℕ → List (Φ × Bool)
  | 0 => D.deducedAt 0
  | t + 1 => D.deducedUpTo t ++ D.deducedAt (t + 1)

theorem deducedUpTo_mono (D : DynDeductiveStream Φ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ x ∈ D.deducedUpTo m, x ∈ D.deducedUpTo n := by
  induction hmn with
  | refl => intro _ hx; exact hx
  | step _ ih =>
    intro x hx
    exact List.mem_append_left _ (ih x hx)

/-- Induced shrinking `WorldStream World` (`PC(D_t)`) of worlds consistent with all facts deduced
by day `t`. -/
def toWorldStream {World : Type*} (D : DynDeductiveStream Φ) (eval : World → Φ → ℚ) :
    WorldStream World where
  atDay t := {w | ∀ p ∈ D.deducedUpTo t, eval w p.1 = if p.2 then 1 else 0}
  anti _ _ hmn _ hw p hp := hw p (D.deducedUpTo_mono hmn p hp)

/-- Computable check whether claim `φ` has been proved (`true`) by day `t`. -/
def isProvedBy [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) (φ : Φ) : Bool :=
  (D.deducedUpTo t).any fun p => decide (p.1 = φ ∧ p.2 = true)

/-- Computable check whether claim `φ` has been refuted (`false`) by day `t`. -/
def isRefutedBy [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) (φ : Φ) : Bool :=
  (D.deducedUpTo t).any fun p => decide (p.1 = φ ∧ p.2 = false)

theorem eval_eq_one_of_isProvedBy {World : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ)
    (eval : World → Φ → ℚ) {t : ℕ} {w : World} (hw : w ∈ (D.toWorldStream eval).atDay t)
    {φ : Φ} (hpr : D.isProvedBy t φ = true) : eval w φ = 1 := by
  unfold isProvedBy at hpr
  rw [List.any_eq_true] at hpr
  rcases hpr with ⟨p, hmem, hp⟩
  rw [decide_eq_true_eq] at hp
  have heq := hw p hmem
  rw [hp.1, hp.2] at heq
  simpa using heq

theorem eval_eq_zero_of_isRefutedBy {World : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ)
    (eval : World → Φ → ℚ) {t : ℕ} {w : World} (hw : w ∈ (D.toWorldStream eval).atDay t)
    {φ : Φ} (href : D.isRefutedBy t φ = true) : eval w φ = 0 := by
  unfold isRefutedBy at href
  rw [List.any_eq_true] at href
  rcases href with ⟨p, hmem, hp⟩
  rw [decide_eq_true_eq] at hp
  have heq := hw p hmem
  rw [hp.1, hp.2] at heq
  simpa using heq

end DynDeductiveStream

/-! ### Standard Continuous `L`-Lipschitz Critics for Dynamic Logical Induction -/

section StandardCritics

/-- Deductive proof critic: buys `+1` share whenever `D.query t` is proved by day `t`. -/
def provedCritic {Φ : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) (_ : ℚ) : ℚ :=
  if D.isProvedBy t (D.query t) then 1 else 0

/-- Deductive refutation critic: sells `-1` share whenever `D.query t` is refuted by day `t`. -/
def refutedCritic {Φ : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) (_ : ℚ) : ℚ :=
  if D.isRefutedBy t (D.query t) then -1 else 0

/-- Continuous `ctsIndBetween` calibration-window critic inspecting today's price `p_t`. -/
def calibWindowCritic (δ a b : ℚ) (_ : ℕ) (p : ℚ) : ℚ :=
  ctsIndBetween δ a b p

/-- Self-referential Liar critic `1/2 - p` inspecting today's price `p_t`. -/
def liarCritic (_ : ℕ) (p : ℚ) : ℚ :=
  1 / 2 - p

theorem provedCritic_lip {Φ : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) :
    IsLipschitzOnUnit (provedCritic D t) 0 :=
  IsLipschitzOnUnit.const _

theorem provedCritic_bound {Φ : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) (p : ℚ) :
    |provedCritic D t p| ≤ 1 := by
  unfold provedCritic
  split_ifs <;> norm_num

theorem refutedCritic_lip {Φ : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) :
    IsLipschitzOnUnit (refutedCritic D t) 0 :=
  IsLipschitzOnUnit.const _

theorem refutedCritic_bound {Φ : Type*} [DecidableEq Φ] (D : DynDeductiveStream Φ) (t : ℕ) (p : ℚ) :
    |refutedCritic D t p| ≤ 1 := by
  unfold refutedCritic
  split_ifs <;> norm_num

theorem calibWindowCritic_lip {δ : ℚ} (hδ : 0 < δ) (a b : ℚ) (t : ℕ) :
    IsLipschitzOnUnit (calibWindowCritic δ a b t) (1 / δ) :=
  IsLipschitzOnUnit.ctsIndBetween hδ a b

theorem calibWindowCritic_bound (δ a b : ℚ) (t : ℕ) (p : ℚ) :
    |calibWindowCritic δ a b t p| ≤ 1 := by
  unfold calibWindowCritic
  rw [abs_of_nonneg (ctsIndBetween_nonneg δ a b p)]
  exact ctsIndBetween_le_one δ a b p

theorem liarCritic_lip (t : ℕ) : IsLipschitzOnUnit (liarCritic t) 1 := by
  have h : liarCritic t = fun p => (-1 : ℚ) * p + 1 / 2 := by
    funext p; unfold liarCritic; ring
  rw [h]
  simpa using IsLipschitzOnUnit.linear (-1) (1 / 2)

theorem liarCritic_bound (t : ℕ) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |liarCritic t p| ≤ 1 := by
  unfold liarCritic
  rw [abs_le]
  constructor <;> linarith

end StandardCritics

/-! ### Executable Sequential Defensive Logical Inductor (`seqDefLI`) -/

section SequentialDefensiveLI

variable {Φ ι : Type*} [Fintype ι]

/-- Day-`t` forecast for `D.query t` produced by the Sequential Defensive Logical Inductor
`seqDefLI` against continuous `L`-Lipschitz critics `c` and outcome oracle `adv`. -/
def seqDefLIPrice (_D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ) (L : ℚ)
    (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  defensiveForecastSeq c L adv t

/-- Full `Market Φ ℚ` wrapper of `seqDefLI`: quotes `seqDefLIPrice` on the day-`t` query
`D.query t` and neutral `1 / 2` on off-query claims. 100% computable over `ℚ`! -/
def seqDefLIMarket [DecidableEq Φ] (D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ) (L : ℚ)
    (adv : ℕ → ℚ → ℚ) : Market Φ ℚ :=
  fun t φ => if φ = D.query t then seqDefLIPrice D c L adv t else 1 / 2

@[simp]
theorem seqDefLIMarket_query [DecidableEq Φ] (D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ)
    (L : ℚ) (adv : ℕ → ℚ → ℚ) (t : ℕ) :
    seqDefLIMarket D c L adv t (D.query t) = defensiveForecastSeq c L adv t := by
  simp [seqDefLIMarket, seqDefLIPrice]

theorem seqDefLIMarket_01 [DecidableEq Φ] (D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ)
    (L : ℚ) (adv : ℕ → ℚ → ℚ) (t : ℕ) (φ : Φ) :
    0 ≤ seqDefLIMarket D c L adv t φ ∧ seqDefLIMarket D c L adv t φ ≤ 1 := by
  unfold seqDefLIMarket seqDefLIPrice
  split_ifs
  · exact defensiveForecastSeq_in_unit c L adv t
  · constructor <;> norm_num

omit [Fintype ι] in
/-- Causal single-claim `Trader Φ ℚ` induced by a continuous price-dependent critic `c i`:
on day `t`, observes today's market price `P t (D.query t)` and buys `c i t (P t (D.query t))`
shares of `D.query t`! -/
noncomputable def criticTrader (D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ)
    (P : Market Φ ℚ) (i : ι) : Trader Φ ℚ :=
  fun t => Finsupp.single (D.query t) (c i t (P t (D.query t)))

omit [Fintype ι] in
theorem criticTrader_isCausal (D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ) (i : ι) :
    IsCausal (fun P => criticTrader D c P i) := by
  intro P Q n hPQ
  dsimp only [criticTrader]
  rw [congrFun (hPQ n le_rfl) (D.query n)]

omit [Fintype ι] in
theorem dayProfit_criticTrader_eq {World : Type*} (D : DynDeductiveStream Φ)
    (c : ι → ℕ → ℚ → ℚ) (eval : World → Φ → ℚ) (P : Market Φ ℚ) (i : ι) (w : World) (t : ℕ) :
    dayProfit P eval (criticTrader D c P i) w t =
      c i t (P t (D.query t)) * (eval w (D.query t) - P t (D.query t)) := by
  simp [dayProfit, criticTrader, portfolioProfit_single]

/-- **Sequential Defensive Logical Inductor Critic Regret Bound
(`seqDefLI_critic_regret_bound_rat`)**:
For ANY world `w` with `[0, 1]`-valued `eval w`, running `seqDefLIMarket` with outcome oracle
`fun t _ => eval w (D.query t)` guarantees against **EVERY** continuous `L`-Lipschitz `B`-bounded
price-dependent critic `i : ι` (even critics that inspect TODAY'S price `P t (D.query t)`!) and
**EVERY** horizon `T : ℕ`:
`(∑_{t < T} dayProfit P eval (criticTrader D c P i) w t)^2 ≤ (2 + |ι| * B^2) * T`! -/
theorem seqDefLI_critic_regret_bound_rat {World : Type*} [DecidableEq Φ]
    (D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ) {L B : ℚ}
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    (eval : World → Φ → ℚ) (w : World) (hw01 : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (T : ℕ) (i : ι) :
    let adv : ℕ → ℚ → ℚ := fun t _ => eval w (D.query t)
    let P := seqDefLIMarket D c L adv
    (∑ t ∈ Finset.range T, dayProfit P eval (criticTrader D c P i) w t) ^ 2 ≤
      (2 + (Fintype.card ι : ℚ) * B ^ 2) * (T : ℚ) := by
  intro adv P
  have hsum_eq :
      ∑ t ∈ Finset.range T, dayProfit P eval (criticTrader D c P i) w t =
      ∑ t ∈ Finset.range T,
        c i t (defensiveForecastSeq c L adv t) *
          (defensiveOutcome c L adv t - defensiveForecastSeq c L adv t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [dayProfit_criticTrader_eq]
    simp [P, adv, defensiveOutcome]
  rw [hsum_eq]
  exact defensive_forecasting_regret_bound_rat c hlip hbound adv
    (fun t _ _ _ => hw01 (D.query t)) T i

/-- **Settled Deductive Mistake Bound (`seqDefLI_settled_deduction_mistake_bound`)**:
If the critic bank contains the deductive proof critic (`c i_p = provedCritic D`) and deductive
refutation critic (`c i_r = refutedCritic D`), and outcomes agree with a world `w` consistent with
all deduced facts (`w ∈ (D.toWorldStream eval).limit`), then for **EVERY** `ε > 0` and **EVERY**
horizon `T : ℕ`, the counts of `ε`-violations on proved claims (`p_t ≤ 1 - ε`) and on refuted
claims (`ε ≤ p_t`) each satisfy the explicit finite-day quadratic mistake bound:
`((badDays.card : ℚ) * ε)^2 ≤ (2 + |ι| * B^2) * T`! -/
theorem seqDefLI_settled_deduction_mistake_bound {World : Type*} [DecidableEq Φ]
    (D : DynDeductiveStream Φ) (c : ι → ℕ → ℚ → ℚ) {L B : ℚ}
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    (eval : World → Φ → ℚ) (w : World) (hw01 : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (hw_cons : w ∈ (D.toWorldStream eval).limit)
    (i_p i_r : ι)
    (h_proved : ∀ t p, c i_p t p = provedCritic D t p)
    (h_refuted : ∀ t p, c i_r t p = refutedCritic D t p)
    {ε : ℚ} (hε : 0 < ε) (T : ℕ) :
    let adv : ℕ → ℚ → ℚ := fun t _ => eval w (D.query t)
    let p : ℕ → ℚ := seqDefLIPrice D c L adv
    let badProved := (Finset.range T).filter fun t =>
      D.isProvedBy t (D.query t) = true ∧ p t ≤ 1 - ε
    let badRefuted := (Finset.range T).filter fun t =>
      D.isRefutedBy t (D.query t) = true ∧ ε ≤ p t
    ((badProved.card : ℚ) * ε) ^ 2 ≤ (2 + (Fintype.card ι : ℚ) * B ^ 2) * (T : ℚ) ∧
    ((badRefuted.card : ℚ) * ε) ^ 2 ≤ (2 + (Fintype.card ι : ℚ) * B ^ 2) * (T : ℚ) := by
  intro adv p badProved badRefuted
  have hadv : ∀ t q, 0 ≤ q → q ≤ 1 → 0 ≤ adv t q ∧ adv t q ≤ 1 :=
    fun t _ _ _ => hw01 (D.query t)
  constructor
  · -- Proved claims: every day yields `≥ 0`, and every `badProved` day yields `≥ ε`!
    have hreg := defensive_forecasting_regret_bound_rat c hlip hbound adv hadv T i_p
    have hday_nn : ∀ t, 0 ≤ c i_p t (p t) * (adv t (p t) - p t) := fun t => by
      rw [h_proved]
      unfold provedCritic
      split_ifs with hpr
      · have hev : eval w (D.query t) = 1 :=
          D.eval_eq_one_of_isProvedBy eval (WorldStream.limit_subset _ t hw_cons) hpr
        have hp1 : p t ≤ 1 := (defensiveForecastSeq_in_unit c L adv t).2
        change 0 ≤ 1 * (eval w (D.query t) - p t)
        rw [hev]; linarith
      · simp
    have hsum_ge : (badProved.card : ℚ) * ε ≤
        ∑ t ∈ Finset.range T, c i_p t (p t) * (adv t (p t) - p t) := by
      have h1 : (badProved.card : ℚ) * ε ≤
          ∑ t ∈ badProved, c i_p t (p t) * (adv t (p t) - p t) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun t ht => ?_
        rcases (Finset.mem_filter.mp ht).2 with ⟨hpr, hple⟩
        rw [h_proved]
        unfold provedCritic
        simp only [hpr, ↓reduceIte, one_mul]
        have hev : eval w (D.query t) = 1 :=
          D.eval_eq_one_of_isProvedBy eval (WorldStream.limit_subset _ t hw_cons) hpr
        change ε ≤ eval w (D.query t) - p t
        rw [hev]; linarith
      have h2 : ∑ t ∈ badProved, c i_p t (p t) * (adv t (p t) - p t) ≤
          ∑ t ∈ Finset.range T, c i_p t (p t) * (adv t (p t) - p t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hday_nn t)
      exact le_trans h1 h2
    have hnn : 0 ≤ (badProved.card : ℚ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
    have hsq : ((badProved.card : ℚ) * ε) ^ 2 ≤
        (∑ t ∈ Finset.range T, c i_p t (p t) * (adv t (p t) - p t)) ^ 2 := by
      nlinarith
    exact le_trans hsq hreg
  · -- Refuted claims: every day yields `≥ 0`, and every `badRefuted` day yields `≥ ε`!
    have hreg := defensive_forecasting_regret_bound_rat c hlip hbound adv hadv T i_r
    have hday_nn : ∀ t, 0 ≤ c i_r t (p t) * (adv t (p t) - p t) := fun t => by
      rw [h_refuted]
      unfold refutedCritic
      split_ifs with href
      · have hev : eval w (D.query t) = 0 :=
          D.eval_eq_zero_of_isRefutedBy eval (WorldStream.limit_subset _ t hw_cons) href
        have hp0 : 0 ≤ p t := (defensiveForecastSeq_in_unit c L adv t).1
        change 0 ≤ (-1) * (eval w (D.query t) - p t)
        rw [hev]; linarith
      · simp
    have hsum_ge : (badRefuted.card : ℚ) * ε ≤
        ∑ t ∈ Finset.range T, c i_r t (p t) * (adv t (p t) - p t) := by
      have h1 : (badRefuted.card : ℚ) * ε ≤
          ∑ t ∈ badRefuted, c i_r t (p t) * (adv t (p t) - p t) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun t ht => ?_
        rcases (Finset.mem_filter.mp ht).2 with ⟨href, hpge⟩
        rw [h_refuted]
        unfold refutedCritic
        simp only [href, ↓reduceIte]
        have hev : eval w (D.query t) = 0 :=
          D.eval_eq_zero_of_isRefutedBy eval (WorldStream.limit_subset _ t hw_cons) href
        change ε ≤ (-1) * (eval w (D.query t) - p t)
        rw [hev]; linarith
      have h2 : ∑ t ∈ badRefuted, c i_r t (p t) * (adv t (p t) - p t) ≤
          ∑ t ∈ Finset.range T, c i_r t (p t) * (adv t (p t) - p t) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hday_nn t)
      exact le_trans h1 h2
    have hnn : 0 ≤ (badRefuted.card : ℚ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
    have hsq : ((badRefuted.card : ℚ) * ε) ^ 2 ≤
        (∑ t ∈ Finset.range T, c i_r t (p t) * (adv t (p t) - p t)) ^ 2 := by
      nlinarith
    exact le_trans hsq hreg

end SequentialDefensiveLI

/-! ### Unification Bridge: Zero-Slack Blackwell Reduction & Harmonic Non-Exploitation -/

section UnificationBridge

/-- Zero-slack Blackwell state driven by `defensiveForecast` at `k = 0` against price-independent
critics `c : ι → ℕ → ℚ`. -/
def defensiveBlackwellState {ι : Type*} [Fintype ι] (c : ι → ℕ → ℚ)
    (adv : ℕ → ℚ → ℚ) : ℕ → ι → ℚ
  | 0 => fun _ => 0
  | t + 1 =>
    let S := defensiveBlackwellState c adv t
    let p := defensiveForecast (fun _ => ∑ i : ι, max 0 (S i) * c i t) 0
    let y := adv t p
    fun i => S i + c i t * (y - p)

/-- Day-`t` forecast of `defensiveBlackwellState`. -/
def defensiveBlackwellForecast {ι : Type*} [Fintype ι] (c : ι → ℕ → ℚ)
    (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  defensiveForecast (fun _ => ∑ i : ι, max 0 (defensiveBlackwellState c adv t i) * c i t) 0

/-- **Part (a) of Unification**: For price-independent (`0`-Lipschitz) critics `c : ι → ℕ → ℚ`,
`defensiveForecast` at `k = 0` satisfies the **exact zero-slack Blackwell steering inequality**
`∑_i max 0 (S_t i) * g_t i ≤ 0` and reduces directly to `Online.blackwell_coord_sq_le` with ZERO
bisection slack! -/
theorem defensive_priceIndep_reduces_to_blackwell {ι : Type*} [Fintype ι]
    (c : ι → ℕ → ℚ) {B : ℚ} (hbound : ∀ i t, |c i t| ≤ B)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1)
    (T : ℕ) (i : ι) :
    let p := defensiveBlackwellForecast c adv
    (∀ t, ∑ j : ι, max 0 (defensiveBlackwellState c adv t j) *
        (c j t * (adv t (p t) - p t)) ≤ 0) ∧
    max 0 (∑ t ∈ Finset.range T, c i t * (adv t (p t) - p t)) ^ 2 ≤
      (T : ℚ) * ((Fintype.card ι : ℚ) * B ^ 2) := by
  intro p
  let g : ℕ → ι → ℚ := fun t j => c j t * (adv t (p t) - p t)
  have hsteer : ∀ t, ∑ j : ι, max 0 (defensiveBlackwellState c adv t j) * g t j ≤ 0 := by
    intro t
    have hp := defensiveForecast_in_unit
      (fun _ => ∑ j : ι, max 0 (defensiveBlackwellState c adv t j) * c j t) 0
    have hy := hadv t (p t) hp.1 hp.2
    have hconst : IsLipschitzOnUnit
        (fun _ => ∑ j : ι, max 0 (defensiveBlackwellState c adv t j) * c j t) 0 :=
      IsLipschitzOnUnit.const _
    have hst := defensiveForecast_steering_bound _ hconst 0 hy.1 hy.2
    simp only [pow_zero, div_one] at hst
    calc ∑ j : ι, max 0 (defensiveBlackwellState c adv t j) * g t j
        = (∑ j : ι, max 0 (defensiveBlackwellState c adv t j) * c j t) * (adv t (p t) - p t) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by dsimp [g]; ring
      _ ≤ 0 := hst
  have hnorm : ∀ t, ∑ j : ι, g t j ^ 2 ≤ (Fintype.card ι : ℚ) * B ^ 2 := by
    intro t
    have hp : 0 ≤ p t ∧ p t ≤ 1 := defensiveForecast_in_unit _ 0
    have hy := hadv t (p t) hp.1 hp.2
    calc ∑ j : ι, g t j ^ 2
        ≤ ∑ _j : ι, B ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcj : |c j t| ≤ B := hbound j t
          have hcj_sq : c j t ^ 2 ≤ B ^ 2 := by
            have h1 : |c j t| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (c j t)]
            simpa [sq_abs] using h1
          have hdiff_sq : (adv t (p t) - p t) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2, hy.1, hy.2]
          dsimp [g]
          rw [mul_pow]
          nlinarith [sq_nonneg (c j t), sq_nonneg (adv t (p t) - p t)]
      _ = (Fintype.card ι : ℚ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hstate_eq : ∀ n j, defensiveBlackwellState c adv n j = ∑ t ∈ Finset.range n, g t j := by
    intro n j
    induction n with
    | zero => simp [defensiveBlackwellState]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  refine ⟨hsteer, ?_⟩
  have hbw := blackwell_coord_sq_le (defensiveBlackwellState c adv) g
    (fun _ => rfl) (fun _ _ => rfl) hsteer hnorm T i
  rwa [hstate_eq T i] at hbw

/-! ### `ℚ`-Exact Abel Summation & Harmonic Non-Exploitation (`ℝ`-Free) -/

/-- Exact closed form for the alternating half-power geometric series over `ℚ`:
`∑_{e ≤ E} 1 / 2^(e / 2) = 4 - (if E % 2 = 0 then 3 else 2) / 2^(E / 2)`. -/
theorem sum_inv_two_pow_half_eq (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), (1 : ℚ) / (2 : ℚ) ^ (e / 2) =
      4 - (if E % 2 = 0 then (3 : ℚ) else 2) / (2 : ℚ) ^ (E / 2) := by
  induction E with
  | zero => simp; norm_num
  | succ E ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases heven : E % 2 = 0
    · have hodd : (E + 1) % 2 ≠ 0 := by omega
      have hdiv : (E + 1) / 2 = E / 2 := by omega
      simp only [heven, hodd, hdiv, ↓reduceIte]
      ring
    · have heven' : (E + 1) % 2 = 0 := by omega
      have hdiv : (E + 1) / 2 = E / 2 + 1 := by omega
      simp only [heven, heven', hdiv, ↓reduceIte, pow_succ]
      have hne : (2 : ℚ) ^ (E / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne]
      ring

theorem sum_inv_two_pow_half_le_four (E : ℕ) :
    ∑ e ∈ Finset.range (E + 1), (1 : ℚ) / (2 : ℚ) ^ (e / 2) ≤ 4 := by
  rw [sum_inv_two_pow_half_eq]
  have hnn : 0 ≤ (if E % 2 = 0 then (3 : ℚ) else 2) / (2 : ℚ) ^ (E / 2) := by
    split_ifs <;> positivity
  linarith

/-- Dyadic-block bound for `Nat.sqrt k + 1`: whenever `k < 2 ^ (e + 1)`,
`Nat.sqrt k + 1 ≤ 2 * 2 ^ (e / 2)`. -/
theorem sqrt_add_one_le_two_mul_pow_half {e k : ℕ} (hk : k < 2 ^ (e + 1)) :
    Nat.sqrt k + 1 ≤ 2 * 2 ^ (e / 2) := by
  have hsq : 2 ^ (e + 1) ≤ (2 * 2 ^ (e / 2)) * (2 * 2 ^ (e / 2)) := by
    calc 2 ^ (e + 1) ≤ 2 ^ (2 * (e / 2) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 * 2 ^ (e / 2)) * (2 * 2 ^ (e / 2)) := by
        rw [pow_add, two_mul, pow_add]; ring
  have hlt : k < (2 * 2 ^ (e / 2)) * (2 * 2 ^ (e / 2)) := lt_of_lt_of_le hk hsq
  have hsqrt : Nat.sqrt k < 2 * 2 ^ (e / 2) := Nat.sqrt_lt.mpr hlt
  omega

/-- **`ℚ`-Exact Convergent `p = 3/2` Series Bound (`sum_sqrt_div_mul_succ_le_eight`)**:
For EVERY `N : ℕ`, `∑_{t < N} (Nat.sqrt (t + 1) + 1) / ((t + 1) * (t + 2)) ≤ 8`! -/
theorem sum_sqrt_div_mul_succ_le_eight (N : ℕ) :
    ∑ t ∈ Finset.range N,
      ((Nat.sqrt (t + 1) : ℚ) + 1) / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) ≤ 8 := by
  let f : ℕ → ℚ := fun k => ((Nat.sqrt k : ℚ) + 1) / ((k : ℚ) * ((k : ℚ) + 1))
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by dsimp [f]; positivity
  -- Reindex `t ∈ range N` as `k = t + 1 ∈ Ico 1 (N + 1)`
  have hreindex :
      ∑ t ∈ Finset.range N,
        ((Nat.sqrt (t + 1) : ℚ) + 1) / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) =
      ∑ k ∈ Finset.Ico 1 (N + 1), f k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ N + 1)]
      congr 1
      dsimp [f]
      push_cast
      ring
  rw [hreindex]
  -- Cover `Ico 1 (N + 1)` by dyadic blocks `Ico (2^e) (2^(e+1))` for `e ≤ E = Nat.log 2 (N + 1)`
  set E := Nat.log 2 (N + 1)
  have hcov : Finset.Ico 1 (N + 1) ⊆ Finset.Ico 1 (2 ^ (E + 1)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    exact ⟨hk.1, lt_trans hk.2 (Nat.lt_pow_succ_log_self (by norm_num) (N + 1))⟩
  have hpart : ∀ M : ℕ,
      ∑ k ∈ Finset.Ico 1 (2 ^ M), f k =
        ∑ e ∈ Finset.range M, ∑ k ∈ Finset.Ico (2 ^ e) (2 ^ (e + 1)), f k := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      have h2 : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
      exact (Finset.sum_Ico_consecutive f h1 h2).symm
  have hblock : ∀ e : ℕ,
      ∑ k ∈ Finset.Ico (2 ^ e) (2 ^ (e + 1)), f k ≤ 2 * ((1 : ℚ) / (2 : ℚ) ^ (e / 2)) := by
    intro e
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ e := pow_pos (by norm_num) e
    have hterm : ∀ k ∈ Finset.Ico (2 ^ e) (2 ^ (e + 1)),
        f k ≤ (2 * (2 : ℚ) ^ (e / 2)) / ((2 : ℚ) ^ e * (2 : ℚ) ^ e) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hnum : (Nat.sqrt k : ℚ) + 1 ≤ 2 * (2 : ℚ) ^ (e / 2) := by
        exact_mod_cast sqrt_add_one_le_two_mul_pow_half hk.2
      have hk_ge : (2 : ℚ) ^ e ≤ (k : ℚ) := by exact_mod_cast hk.1
      have hden_le : (2 : ℚ) ^ e * (2 : ℚ) ^ e ≤ (k : ℚ) * ((k : ℚ) + 1) := by
        nlinarith [hpow_pos]
      dsimp [f]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden_le
    calc ∑ k ∈ Finset.Ico (2 ^ e) (2 ^ (e + 1)), f k
        ≤ ∑ _k ∈ Finset.Ico (2 ^ e) (2 ^ (e + 1)),
            (2 * (2 : ℚ) ^ (e / 2)) / ((2 : ℚ) ^ e * (2 : ℚ) ^ e) :=
          Finset.sum_le_sum hterm
      _ = ((2 ^ (e + 1) - 2 ^ e : ℕ) : ℚ) *
            ((2 * (2 : ℚ) ^ (e / 2)) / ((2 : ℚ) ^ e * (2 : ℚ) ^ e)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (2 : ℚ) ^ e * ((2 * (2 : ℚ) ^ (e / 2)) / ((2 : ℚ) ^ e * (2 : ℚ) ^ e)) := by
          have hsub : 2 ^ (e + 1) - 2 ^ e = 2 ^ e := by rw [pow_succ]; omega
          rw [hsub]; push_cast; rfl
      _ = 2 * ((2 : ℚ) ^ (e / 2) / (2 : ℚ) ^ e) := by
          field_simp [ne_of_gt hpow_pos]
      _ ≤ 2 * ((1 : ℚ) / (2 : ℚ) ^ (e / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_div_iff₀ hpow_pos (pow_pos (by norm_num) _), one_mul]
          have hnat : 2 ^ (e / 2) * 2 ^ (e / 2) ≤ 2 ^ e := by
            calc 2 ^ (e / 2) * 2 ^ (e / 2) = 2 ^ (2 * (e / 2)) := by rw [two_mul, pow_add]
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast hnat
  calc ∑ k ∈ Finset.Ico 1 (N + 1), f k
      ≤ ∑ k ∈ Finset.Ico 1 (2 ^ (E + 1)), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun k _ _ => hf_nn k)
    _ = ∑ e ∈ Finset.range (E + 1), ∑ k ∈ Finset.Ico (2 ^ e) (2 ^ (e + 1)), f k := hpart (E + 1)
    _ ≤ ∑ e ∈ Finset.range (E + 1), 2 * ((1 : ℚ) / (2 : ℚ) ^ (e / 2)) :=
        Finset.sum_le_sum fun e _ => hblock e
    _ = 2 * ∑ e ∈ Finset.range (E + 1), (1 : ℚ) / (2 : ℚ) ^ (e / 2) := by rw [← Finset.mul_sum]
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_half_le_four E) (by norm_num)
    _ = 8 := by norm_num

/-- **Discrete Abel Summation Identity** over `ℚ`:
`∑_{t ≤ N} α_t * d_t = α_N * S_{N+1} + ∑_{t < N} (α_t - α_{t+1}) * S_{t+1}`
where `S_k = ∑_{j < k} d_j`. -/
theorem abel_summation_range (α d : ℕ → ℚ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), α t * d t =
      α N * (∑ j ∈ Finset.range (N + 1), d j) +
      ∑ t ∈ Finset.range N, (α t - α (t + 1)) * (∑ j ∈ Finset.range (t + 1), d j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun t =>
      (α t - α (t + 1)) * (∑ j ∈ Finset.range (t + 1), d j)),
      Finset.sum_range_succ (f := d) (N + 1)]
    ring

/-- **`ℚ`-Exact Harmonic-Damped Bound from `O(√T)` Cumulative Bound**:
If a sequence `d : ℕ → ℚ` has `O(√T)` partial sums `(∑_{t < k} d t)^2 ≤ C * k` for all `k ≤ N + 1`
(with `0 ≤ C`), then its harmonic-weighted sum `∑_{t ≤ N} (1 / (t + 1)) * d t` (whose weights
`∑ 1 / (t + 1)` diverge!) is uniformly bounded by `5 * (C + 1)`! -/
theorem harmonic_sum_le_of_sqrt_bound (d : ℕ → ℚ) {C : ℚ} (hC : 0 ≤ C) (N : ℕ)
    (hsqrt : ∀ k ≤ N + 1, (∑ j ∈ Finset.range k, d j) ^ 2 ≤ C * (k : ℚ)) :
    ∑ t ∈ Finset.range (N + 1), (1 / ((t + 1 : ℕ) : ℚ)) * d t ≤ 5 * (C + 1) := by
  let S : ℕ → ℚ := fun k => ∑ j ∈ Finset.range k, d j
  have hS_abs : ∀ k ≤ N + 1, |S k| ≤ ((C + 1) / 2) * ((Nat.sqrt k : ℚ) + 1) := by
    intro k hk
    set r : ℚ := (Nat.sqrt k : ℚ) + 1
    have hr_pos : 0 < r := by positivity
    have hk_lt : (k : ℚ) < r ^ 2 := by
      have hnat : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
      have hq : (k : ℚ) < ((Nat.sqrt k + 1 : ℕ) : ℚ) ^ 2 := by rw [sq]; exact_mod_cast hnat
      simpa only [Nat.cast_add, Nat.cast_one] using hq
    have hS_sq : S k ^ 2 ≤ C * r ^ 2 :=
      le_trans (hsqrt k hk) (mul_le_mul_of_nonneg_left hk_lt.le hC)
    have h2 : 2 * |S k| * r ≤ (C + 1) * r ^ 2 := by
      have ham : 2 * |S k| * r ≤ |S k| ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (|S k| - r)]
      rw [sq_abs] at ham
      linarith
    nlinarith
  rw [abel_summation_range (fun t => 1 / ((t + 1 : ℕ) : ℚ)) d N]
  have hbdry :
      (1 / ((N + 1 : ℕ) : ℚ)) * S (N + 1) ≤ C + 1 := by
    have hN1_pos : (0 : ℚ) < ((N + 1 : ℕ) : ℚ) := by positivity
    have hsqrt_le : (Nat.sqrt (N + 1) : ℚ) + 1 ≤ 2 * ((N + 1 : ℕ) : ℚ) := by
      have hnat : Nat.sqrt (N + 1) + 1 ≤ 2 * (N + 1) := by
        have := Nat.sqrt_le_self (N + 1); omega
      exact_mod_cast hnat
    have h1 : S (N + 1) ≤ ((C + 1) / 2) * ((Nat.sqrt (N + 1) : ℚ) + 1) :=
      le_trans (le_abs_self _) (hS_abs (N + 1) le_rfl)
    have h2 : S (N + 1) ≤ (C + 1) * ((N + 1 : ℕ) : ℚ) := by nlinarith
    calc (1 / ((N + 1 : ℕ) : ℚ)) * S (N + 1)
        ≤ (1 / ((N + 1 : ℕ) : ℚ)) * ((C + 1) * ((N + 1 : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C + 1 := by field_simp [ne_of_gt hN1_pos]
  have htail :
      ∑ t ∈ Finset.range N,
        (1 / ((t + 1 : ℕ) : ℚ) - 1 / ((t + 2 : ℕ) : ℚ)) * S (t + 1) ≤ 4 * (C + 1) := by
    calc ∑ t ∈ Finset.range N,
            (1 / ((t + 1 : ℕ) : ℚ) - 1 / ((t + 2 : ℕ) : ℚ)) * S (t + 1)
        ≤ ∑ t ∈ Finset.range N,
            ((C + 1) / 2) *
              (((Nat.sqrt (t + 1) : ℚ) + 1) / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_le : t + 1 ≤ N + 1 := by
            have := Finset.mem_range.mp ht; omega
          have hdiff :
              1 / ((t + 1 : ℕ) : ℚ) - 1 / ((t + 2 : ℕ) : ℚ) =
                1 / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) := by
            have h1 : ((t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have h2 : ((t + 2 : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp [h1, h2]
            push_cast; ring
          rw [hdiff]
          have hS_le : S (t + 1) ≤ ((C + 1) / 2) * ((Nat.sqrt (t + 1) : ℚ) + 1) :=
            le_trans (le_abs_self _) (hS_abs (t + 1) ht_le)
          have hmul := mul_le_mul_of_nonneg_left hS_le
            (by positivity : (0 : ℚ) ≤ 1 / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)))
          linarith [show (1 / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ))) *
              (((C + 1) / 2) * ((Nat.sqrt (t + 1) : ℚ) + 1)) =
              ((C + 1) / 2) *
                (((Nat.sqrt (t + 1) : ℚ) + 1) / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ))) by ring]
      _ = ((C + 1) / 2) * ∑ t ∈ Finset.range N,
            ((Nat.sqrt (t + 1) : ℚ) + 1) / (((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((C + 1) / 2) * 8 :=
          mul_le_mul_of_nonneg_left (sum_sqrt_div_mul_succ_le_eight N) (by linarith)
      _ = 4 * (C + 1) := by ring
  linarith

/-- Harmonic-budgeted (`1 / (t + 1)`-scaled) version of a trader `T₀ : Trader Φ ℚ`.
Note that `∑ 1 / (t + 1)` diverges, so constant-error markets are STILL exploited by
`harmonicTrader T₀`, whereas any `O(√T)` defensive market cannot be exploited! -/
noncomputable def harmonicTrader {Φ : Type*} (T₀ : Trader Φ ℚ) : Trader Φ ℚ :=
  fun t => (1 / ((t + 1 : ℕ) : ℚ)) • T₀ t

/-- **Non-Exploitation of `O(√T)` Markets Against Harmonic-Budgeted Traders
(`not_exploitsStream_harmonic_of_sqrt_bound`)**:
If for every `N`, every `w ∈ W.atDay N`, and every `k ≤ N + 1`,
`(∑_{t < k} dayProfit P eval T₀ w t)^2 ≤ C * k`, then `harmonicTrader T₀` has wealth uniformly
bounded above by `5 * (C + 1)` and therefore **`¬ ExploitsStream W eval P (harmonicTrader T₀)`**! -/
theorem not_exploitsStream_harmonic_of_sqrt_bound {Φ World : Type*}
    {W : WorldStream World} {eval : World → Φ → ℚ} {P : Market Φ ℚ} {T₀ : Trader Φ ℚ}
    {C : ℚ} (hC : 0 ≤ C)
    (hsqrt : ∀ N : ℕ, ∀ w ∈ W.atDay N, ∀ k ≤ N + 1,
      (∑ t ∈ Finset.range k, dayProfit P eval T₀ w t) ^ 2 ≤ C * (k : ℚ)) :
    (∀ N : ℕ, ∀ w ∈ W.atDay N, worldProfit P eval (harmonicTrader T₀) w N ≤ 5 * (C + 1)) ∧
    ¬ ExploitsStream W eval P (harmonicTrader T₀) := by
  have hcap : ∀ N : ℕ, ∀ w ∈ W.atDay N,
      worldProfit P eval (harmonicTrader T₀) w N ≤ 5 * (C + 1) := by
    intro N w hw
    have hwp : worldProfit P eval (harmonicTrader T₀) w N =
        ∑ t ∈ Finset.range (N + 1), (1 / ((t + 1 : ℕ) : ℚ)) * dayProfit P eval T₀ w t := by
      unfold worldProfit dayProfit harmonicTrader
      refine Finset.sum_congr rfl fun t _ => portfolioProfit_smul P eval _ (T₀ t) w t
    rw [hwp]
    exact harmonic_sum_le_of_sqrt_bound (fun t => dayProfit P eval T₀ w t) hC N (hsqrt N w hw)
  refine ⟨hcap, fun ⟨_, hhi⟩ => ?_⟩
  obtain ⟨N, w, hw, hgt⟩ := hhi (5 * (C + 1))
  linarith [hcap N w hw]

/-- **FLAGSHIP UNIFICATION THEOREM (`defensive_unifies_blackwell_and_lia`)**:
Unifies online Blackwell approachability (`Online.lean`) and Logical Induction (`Market.lean`)
through 1D rational bisection defensive forecasting:
1. **(Blackwell Reduction)**: Against any finite bank of price-independent (`0`-Lipschitz)
   `B`-bounded critics `c₀`, `defensiveForecast` at `k = 0` achieves exact zero-slack Blackwell
   steering (`≤ 0`) and yields `Online.blackwell_coord_sq_le` with ZERO bisection slack.
2. **(Logical Induction Non-Exploitation)**: Against any finite bank of continuous `L`-Lipschitz
   `B`-bounded price-dependent critics `c` (including self-referential traders inspecting today's
   price `P t (D.query t)`!) on a dynamic deductive stream `D` and `[0, 1]`-valued world `w`,
   `seqDefLIMarket` achieves `¬ ExploitsStream (WorldStream.const {w}) eval P (harmonicTrader
   (criticTrader D c P i))` for EVERY critic `i : ι`! -/
theorem defensive_unifies_blackwell_and_lia {Φ World ι : Type*} [DecidableEq Φ] [Fintype ι]
    (D : DynDeductiveStream Φ)
    (c₀ : ι → ℕ → ℚ) (c : ι → ℕ → ℚ → ℚ) {L B : ℚ}
    (hbound₀ : ∀ i t, |c₀ i t| ≤ B)
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    (eval : World → Φ → ℚ) (w : World) (hw01 : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    let adv : ℕ → ℚ → ℚ := fun t _ => eval w (D.query t)
    let P := seqDefLIMarket D c L adv
    (∀ T i,
      max 0 (∑ t ∈ Finset.range T,
        c₀ i t * (adv t (defensiveBlackwellForecast c₀ adv t) -
          defensiveBlackwellForecast c₀ adv t)) ^ 2 ≤
        (T : ℚ) * ((Fintype.card ι : ℚ) * B ^ 2)) ∧
    (∀ i : ι,
      ¬ ExploitsStream (WorldStream.const ({w} : Set World)) eval P
          (harmonicTrader (criticTrader D c P i))) := by
  intro adv P
  have hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1 :=
    fun t _ _ _ => hw01 (D.query t)
  constructor
  · intro T i
    exact (defensive_priceIndep_reduces_to_blackwell c₀ hbound₀ adv hadv T i).2
  · intro i
    have hC : 0 ≤ 2 + (Fintype.card ι : ℚ) * B ^ 2 := by positivity
    refine (not_exploitsStream_harmonic_of_sqrt_bound (W := WorldStream.const ({w} : Set World))
      (eval := eval) (P := P) (T₀ := criticTrader D c P i) hC ?_).2
    intro _ w' hw' k _
    have hww : w' = w := Set.mem_singleton_iff.mp hw'
    subst hww
    exact seqDefLI_critic_regret_bound_rat D c hlip hbound eval w' hw01 k i

end UnificationBridge

end DynamicLogicalInductor

/-! ## §3 Kernel-Verified Executable Benchmarks -/

section KernelBenchmarks

/-- **Benchmark 1 — Self-Referential Liar Critic (`bench_defensive_liar_bisection`)**:
On the exact Liar critic `D(p) = 1 / 2 - p` (which bets `+1` for `p < 1/2` and `-1` for `p > 1/2`),
`defensiveForecast` converges to the exact fixed point `1 / 2` in 1 bisection step and preserves
`defensiveForecast (fun p => 1 / 2 - p) 4 = 1 / 2` — verified directly in Lean's kernel with
zero Sperner grids! -/
theorem bench_defensive_liar_bisection :
    defensiveForecast (fun p => 1 / 2 - p) 1 = 1 / 2 ∧
    defensiveForecast (fun p => 1 / 2 - p) 4 = 1 / 2 := by
  constructor <;>
    simp only [defensiveForecast, bisectForecast, bisectIter, bisectStep] <;>
    norm_num

/-- Concrete 2-critic benchmark bank over `Bool`:
- `false`: constant bias critic (`c false t p = 1`, `0`-Lipschitz, bounded by `1`).
- `true`: continuous price-dependent `FairBot` threshold critic
  `c true t p = 1 - 2 * ctsIndGt (1 / 2) p (1 / 4)` (`4`-Lipschitz, bounded by `1`: bets `+1` on
  `[0, 1/4]`, ramps linearly through `0` at `p = 1/2`, and bets `-1` on `[3/4, 1]`). -/
def benchCritics : Bool → ℕ → ℚ → ℚ
  | false, _, _ => 1
  | true, _, p => 1 - 2 * ctsIndGt (1 / 2) p (1 / 4)

/-- Concrete 3-round rational outcome sequence `y 0 = 1`, `y 1 = 0`, `y 2 = 1`. -/
def benchOutcomes : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, _ => 0
  | _, _ => 1

theorem benchCritics_lip (i : Bool) (t : ℕ) : IsLipschitzOnUnit (benchCritics i t) 4 := by
  cases i
  · exact (IsLipschitzOnUnit.const 1).mono (by norm_num)
  · intro x y hx0 hx1 hy0 hy1
    have hct := IsLipschitzOnUnit.ctsIndGt (δ := (1 / 2 : ℚ)) (by norm_num) (1 / 4)
      x y hx0 hx1 hy0 hy1
    have hsub : benchCritics true t x - benchCritics true t y =
        (-2) * (ctsIndGt (1 / 2) x (1 / 4) - ctsIndGt (1 / 2) y (1 / 4)) := by
      unfold benchCritics; ring
    rw [hsub, abs_mul]
    norm_num at hct ⊢
    linarith

theorem benchCritics_bound (i : Bool) (t : ℕ) (p : ℚ) : |benchCritics i t p| ≤ 1 := by
  cases i
  · simp [benchCritics]
  · unfold benchCritics
    have h0 := ctsIndGt_nonneg (1 / 2 : ℚ) p (1 / 4)
    have h1 := ctsIndGt_le_one (1 / 2 : ℚ) p (1 / 4)
    rw [abs_le]
    constructor <;> linarith

/-- **Benchmark 2 — Multi-Round Executable Trajectory (`bench_seqDefLI_trajectory`)**:
Runs 3 rounds of `defensiveState` against `benchCritics` (bias + continuous `FairBot` threshold
critic, `L = 4`, `B = 1`) on `benchOutcomes` (`1, 0, 1`), exercising ALL THREE branches of
`defensiveForecast` (left boundary `0`, right boundary `1`, and 4-step interior bisection to
`1 / 2`) and verifying exact rational forecasts, exact final state `(1 / 2, 2)`, and the quadratic
potential inequality `17 / 4 ≤ (2 + 2 * 1^2) * 3 = 12` directly in Lean's kernel! -/
theorem bench_seqDefLI_trajectory :
    defensiveForecastSeq benchCritics 4 benchOutcomes 0 = 0 ∧
    defensiveForecastSeq benchCritics 4 benchOutcomes 1 = 1 ∧
    defensiveForecastSeq benchCritics 4 benchOutcomes 2 = 1 / 2 ∧
    defensiveState benchCritics 4 benchOutcomes 3 false = 1 / 2 ∧
    defensiveState benchCritics 4 benchOutcomes 3 true = 2 ∧
    defensivePot (defensiveState benchCritics 4 benchOutcomes 3) = 17 / 4 ∧
    defensivePot (defensiveState benchCritics 4 benchOutcomes 3) ≤
      (2 + (Fintype.card Bool : ℚ) * (1 : ℚ) ^ 2) * (3 : ℚ) := by
  have hG1f : defensiveState benchCritics 4 benchOutcomes 1 false = 1 := by
    simp [defensiveState, defensiveAction, defensiveDir, defensiveForecast,
      benchCritics, benchOutcomes]
  have hG1t : defensiveState benchCritics 4 benchOutcomes 1 true = 1 := by
    simp [defensiveState, defensiveAction, defensiveDir, defensiveForecast,
      benchCritics, benchOutcomes, ctsIndGt]
  have hp0 : defensiveForecastSeq benchCritics 4 benchOutcomes 0 = 0 := by
    simp [defensiveForecastSeq, defensiveState, defensiveAction, defensiveDir,
      defensiveForecast, benchCritics]
  have hp1 : defensiveForecastSeq benchCritics 4 benchOutcomes 1 = 1 := by
    have hdir : defensiveDir benchCritics (defensiveState benchCritics 4 benchOutcomes 1) 1 =
        fun p => 1 + (1 - 2 * ctsIndGt (1 / 2) p (1 / 4)) := by
      funext p
      unfold defensiveDir
      rw [Fintype.sum_bool, hG1f, hG1t]
      simp [benchCritics]
      ring
    unfold defensiveForecastSeq defensiveAction
    rw [hdir]
    simp only [defensiveForecast, ctsIndGt]
    norm_num
  have hG2f : defensiveState benchCritics 4 benchOutcomes 2 false = 0 := by
    change defensiveState benchCritics 4 benchOutcomes 1 false +
      benchCritics false 1 (defensiveForecastSeq benchCritics 4 benchOutcomes 1) *
        (benchOutcomes 1 (defensiveForecastSeq benchCritics 4 benchOutcomes 1) -
          defensiveForecastSeq benchCritics 4 benchOutcomes 1) = 0
    rw [hG1f, hp1]
    norm_num [benchCritics, benchOutcomes]
  have hG2t : defensiveState benchCritics 4 benchOutcomes 2 true = 2 := by
    change defensiveState benchCritics 4 benchOutcomes 1 true +
      benchCritics true 1 (defensiveForecastSeq benchCritics 4 benchOutcomes 1) *
        (benchOutcomes 1 (defensiveForecastSeq benchCritics 4 benchOutcomes 1) -
          defensiveForecastSeq benchCritics 4 benchOutcomes 1) = 2
    rw [hG1t, hp1]
    norm_num [benchCritics, benchOutcomes, ctsIndGt]
  have hprec2 : defensivePrecision 4 (defensiveState benchCritics 4 benchOutcomes 2) = 4 := by
    unfold defensivePrecision
    rw [Fintype.sum_bool, hG2f, hG2t]
    norm_num [bisectSteps]
    decide
  have hp2 : defensiveForecastSeq benchCritics 4 benchOutcomes 2 = 1 / 2 := by
    unfold defensiveForecastSeq defensiveAction
    rw [hprec2]
    have hdir : defensiveDir benchCritics (defensiveState benchCritics 4 benchOutcomes 2) 2 =
        fun p => 2 * (1 - 2 * ctsIndGt (1 / 2) p (1 / 4)) := by
      funext p
      unfold defensiveDir
      rw [Fintype.sum_bool, hG2f, hG2t]
      simp [benchCritics]
    rw [hdir]
    simp only [defensiveForecast, bisectForecast, bisectIter, bisectStep, ctsIndGt]
    norm_num
  have hG3f : defensiveState benchCritics 4 benchOutcomes 3 false = 1 / 2 := by
    change defensiveState benchCritics 4 benchOutcomes 2 false +
      benchCritics false 2 (defensiveForecastSeq benchCritics 4 benchOutcomes 2) *
        (benchOutcomes 2 (defensiveForecastSeq benchCritics 4 benchOutcomes 2) -
          defensiveForecastSeq benchCritics 4 benchOutcomes 2) = 1 / 2
    rw [hG2f, hp2]
    norm_num [benchCritics, benchOutcomes]
  have hG3t : defensiveState benchCritics 4 benchOutcomes 3 true = 2 := by
    change defensiveState benchCritics 4 benchOutcomes 2 true +
      benchCritics true 2 (defensiveForecastSeq benchCritics 4 benchOutcomes 2) *
        (benchOutcomes 2 (defensiveForecastSeq benchCritics 4 benchOutcomes 2) -
          defensiveForecastSeq benchCritics 4 benchOutcomes 2) = 2
    rw [hG2t, hp2]
    norm_num [benchCritics, benchOutcomes, ctsIndGt]
  have hpot3 : defensivePot (defensiveState benchCritics 4 benchOutcomes 3) = 17 / 4 := by
    unfold defensivePot
    rw [Fintype.sum_bool, hG3f, hG3t]
    norm_num
  refine ⟨hp0, hp1, hp2, hG3f, hG3t, hpot3, ?_⟩
  rw [hpot3]
  norm_num

end KernelBenchmarks

end Rati.LogicalInduction.DefensiveLI
