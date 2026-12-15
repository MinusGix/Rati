/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.ContextualBanditLI
import Rati.LogicalInduction.Omniprediction

/-!
# Label-Efficient Bandit Omniprediction & Adaptive-Adversary Contextual Bandit Regret

This module develops **100% `ℝ`-free, `log`-free, `exp`-free, `Real.sqrt`-free** label-efficient
bandit omniprediction and high-probability adaptive-adversary contextual bandit regret purely over
`ℚ`, composing `Omniprediction.lean`, `BanditDefensiveLI.lean`, and `ContextualBanditLI.lean`:

## Architecture & Main Results

1. **§1 Label-Efficient (Partial-Feedback) Online Multicalibration & Bandit Omniprediction**:
   * Constructs the piecewise-linear tent partition of unity `tentWeight m k p` on the uniform
     `(m + 2)`-point grid `gridPt m k = k / (m + 1)` over `[0, 1]`, proving:
     - `tentWeight_nonneg`, `tentWeight_le_one`, `tentWeight_sum_one`, `tentWeight_sq_sum_le_one`,
       `tentWeight_lip`, and `abs_sub_gridPt_le_of_tentWeight_pos`.
   * Instantiates `BanditDefensiveLI.banditDefensiveState` / `banditDefensiveForecast` on the
     `(m + 1)`-Lipschitz tent-weighted critic bank `banditMultiCalCritic ctx m (i, k) t p =
     ctx i t * tentWeight m k p`, where true labels `y_t ∈ [0, 1]` are ONLY observed when an
     independent query coin `z_t = true` fires with probability `q_t ∈ [γ, 1]`.
   * Proves **`banditMultiCal_expected_err_bound_rat`** directly via
     `BanditDefensiveLI.bandit_defensive_expected_regret_rat`, the sharper `m`-independent expected
     potential bound **`banditMultiCal_expected_pot_bound`** (`≤ (2 + |ι| / γ) * T` via
     `∑_k tentWeight^2 ≤ 1`), and the `L1`-across-buckets multicalibration bound
     **`banditMultiCal_expected_l1_bound_rat`**.
   * Wires directly into **Expected Decision-Theoretic Omniprediction**:
     - **`banditMultiCal_omniprediction_sq_bound_rat`** (exact squared bound, zero `ratCeilSqrt`
       slack),
     - **`banditMultiCal_is_online_omnipredictor_rat`** (paying only `1 / √γ` for querying labels
       on a `γ`-fraction of rounds, simultaneously for ALL `[0, L]`-bounded losses `ℓ` and ALL
       hypotheses `h` in the context bank!), and
     - **`banditMultiCal_eps_omnipredictor_rat`** (explicit `ε`-average regret guarantee over finite
       hypothesis classes `ℋ : H → ℕ → A`).

2. **§2 High-Probability `1 - δ` Adaptive-Adversary Contextual Bandit Regret Purely Over `ℚ`**:
   * Lifts §2 of `ContextualBanditLI.lean` from stateless arms to **Contextual Bandits over finite
     policy classes `Π`** (`pol : Fin (M + 1) → X → Fin (k + 1)`) against a **genuinely adaptive
     adversary** where BOTH the round-`t` context `adaptCtx t hist : X` AND the round-`t` loss
     vector `adaptLoss t hist : Fin (k + 1) → ℚ` depend arbitrarily on the full past action history
     `hist : Fin t → Fin (k + 1)`.
   * Proves the four `|Π|`-independent concentration bounds via exact adaptive martingale-difference
     orthogonality and Markov's inequality:
     - **`adaptCtx_estErr_mean_zero`** & **`adaptCtx_estErr_second_moment_le`**
       (`≤ ((k + 1) / γ) * T`, independent of `|Π|`),
     - **`adaptCtx_playErr_second_moment_le`** (`≤ T`),
     - **`adaptCtx_qEstErr_second_moment_le`** (`≤ (1 / (1 - γ)) * T`),
     - **`adaptCtx_varSum_expect_le`** (`≤ ((k + 1) / (1 - γ)) * T`, independent of `|Π|`).
   * Reduces pathwise regret directly to `ContextualBanditLI.ctxEXP3_pathwise_regret_bound`
     (`adaptCtx_pathwise_regret_bound`) and combines all four tails via `rat_union_bound` and
     `ratCeilSqrt` to prove **`contextual_adapt_high_prob_regret_rat`** — an explicit `1 - δ`
     high-probability realized contextual bandit regret bound purely over `ℚ`!

3. **§3 Kernel-Verified Concrete Rational Benchmarks**:
   * **`bench_bandit_omniprediction`**: concrete `m = 1` (3-grid-point tent `{0, 1/2, 1}`),
     query rate `γ = 1/4`, verifying `tentWeight_sum_one`, `banditMultiCal_expected_err_bound_rat`,
     and explicit label-efficient omniprediction bound in Lean's kernel.
   * **`bench_contextual_adapt_martingale`**: concrete 2-round genuinely adaptive context-and-loss
     adversary on `Bool` contexts, `Fin 2` actions, and `Fin 4` policies, verifying
     `∑ adaptCtxPathProb = 1`, `E[ctxEstErr] = 0`, `E[ctxEstErr^2] ≤ (2 / γ) * 2`,
     `E[adaptCtxVarSum] ≤ (2 / (1 - γ)) * 2`, and an explicit Chebyshev tail bound!
-/

namespace Rati.LogicalInduction.BanditOmniprediction

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.Online Rati.LogicalInduction.OnlineCalibration
  Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
  Rati.LogicalInduction.BanditDefensiveLI Rati.LogicalInduction.ContextualBanditLI

/-! ## §1 Label-Efficient Online Multicalibration & Bandit Omniprediction -/

section LabelEfficientOmniprediction

/-! ### §1.1 Piecewise-Linear Tent Partition of Unity on `[0, 1]` -/

/-- Uniform `(m + 2)`-point grid on `[0, 1]`: `gridPt m k = k / (m + 1)`. -/
def gridPt (m : ℕ) (k : Fin (m + 2)) : ℚ :=
  (k.1 : ℚ) / (m + 1 : ℚ)

theorem gridPt_nonneg (m : ℕ) (k : Fin (m + 2)) : 0 ≤ gridPt m k := by
  unfold gridPt
  positivity

theorem gridPt_le_one (m : ℕ) (k : Fin (m + 2)) : gridPt m k ≤ 1 := by
  unfold gridPt
  have hden : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  rw [div_le_one hden]
  have hk : k.1 ≤ m + 1 := Nat.le_of_lt_succ k.2
  exact_mod_cast hk

/-- Piecewise-linear tent basis weight centered at `gridPt m k` with half-width `1 / (m + 1)`:
`tentWeight m k p = max 0 (1 - (m + 1) * |p - k / (m + 1)|)`. -/
def tentWeight (m : ℕ) (k : Fin (m + 2)) (p : ℚ) : ℚ :=
  max 0 (1 - (m + 1 : ℚ) * |p - gridPt m k|)

theorem tentWeight_nonneg (m : ℕ) (k : Fin (m + 2)) (p : ℚ) :
    0 ≤ tentWeight m k p :=
  le_max_left 0 _

theorem tentWeight_le_one (m : ℕ) (k : Fin (m + 2)) (p : ℚ) :
    tentWeight m k p ≤ 1 := by
  unfold tentWeight
  refine max_le zero_le_one ?_
  have hnn : 0 ≤ (m + 1 : ℚ) * |p - gridPt m k| :=
    mul_nonneg (by positivity) (abs_nonneg _)
  linarith

theorem tentWeight_lip (m : ℕ) (k : Fin (m + 2)) :
    IsLipschitzOnUnit (tentWeight m k) (m + 1 : ℚ) := by
  intro x y _ _ _ _
  unfold tentWeight
  have hm_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  calc |max 0 (1 - (m + 1 : ℚ) * |x - gridPt m k|) -
          max 0 (1 - (m + 1 : ℚ) * |y - gridPt m k|)|
      ≤ |(1 - (m + 1 : ℚ) * |x - gridPt m k|) -
          (1 - (m + 1 : ℚ) * |y - gridPt m k|)| := abs_max_sub_max_le 0 _ _
    _ = |(m + 1 : ℚ) * (|y - gridPt m k| - |x - gridPt m k|)| := by
          congr 1; ring
    _ = (m + 1 : ℚ) * |(|y - gridPt m k| - |x - gridPt m k|)| := by
          rw [abs_mul, abs_of_pos hm_pos]
    _ ≤ (m + 1 : ℚ) * |(y - gridPt m k) - (x - gridPt m k)| :=
          mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hm_pos.le
    _ = (m + 1 : ℚ) * |x - y| := by
          have hsub : (y - gridPt m k) - (x - gridPt m k) = -(x - y) := by ring
          rw [hsub, abs_neg]

theorem abs_sub_gridPt_le_of_tentWeight_pos {m : ℕ} {k : Fin (m + 2)} {p : ℚ}
    (hpos : 0 < tentWeight m k p) :
    |p - gridPt m k| ≤ 1 / (m + 1 : ℚ) := by
  have hm_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  unfold tentWeight at hpos
  have hgt : 0 < 1 - (m + 1 : ℚ) * |p - gridPt m k| := by
    rcases lt_max_iff.mp hpos with h | h
    · exact absurd h (lt_irrefl 0)
    · exact h
  rw [le_div_iff₀ hm_pos]
  linarith

theorem tentWeight_mul_abs_sub_gridPt_le (m : ℕ) (k : Fin (m + 2)) (p : ℚ) :
    tentWeight m k p * |p - gridPt m k| ≤ tentWeight m k p / (m + 1 : ℚ) := by
  rcases eq_or_lt_of_le (tentWeight_nonneg m k p) with h0 | hpos
  · rw [← h0, zero_mul, zero_div]
  · calc tentWeight m k p * |p - gridPt m k|
        ≤ tentWeight m k p * (1 / (m + 1 : ℚ)) :=
          mul_le_mul_of_nonneg_left (abs_sub_gridPt_le_of_tentWeight_pos hpos) hpos.le
      _ = tentWeight m k p / (m + 1 : ℚ) := by ring

/-- Exact rescaled identity: `tentWeight m k p = max 0 (1 - |(m + 1) * p - k|)`. -/
theorem tentWeight_eq_scaled (m : ℕ) (k : Fin (m + 2)) (p : ℚ) :
    tentWeight m k p = max 0 (1 - |(m + 1 : ℚ) * p - (k.1 : ℚ)|) := by
  have hm_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hm_ne : (m + 1 : ℚ) ≠ 0 := ne_of_gt hm_pos
  unfold tentWeight gridPt
  have hmul : (m + 1 : ℚ) * |p - (k.1 : ℚ) / (m + 1 : ℚ)| =
      |(m + 1 : ℚ) * p - (k.1 : ℚ)| := by
    calc (m + 1 : ℚ) * |p - (k.1 : ℚ) / (m + 1 : ℚ)|
        = |(m + 1 : ℚ)| * |p - (k.1 : ℚ) / (m + 1 : ℚ)| := by rw [abs_of_pos hm_pos]
      _ = |(m + 1 : ℚ) * (p - (k.1 : ℚ) / (m + 1 : ℚ))| := (abs_mul _ _).symm
      _ = |(m + 1 : ℚ) * p - (k.1 : ℚ)| := by congr 1; field_simp [hm_ne]
  rw [hmul]

/-- **Exact Tent Partition of Unity on `[0, 1]` (`tentWeight_sum_one`)**:
For EVERY `p ∈ [0, 1]`, `∑ k : Fin (m + 2), tentWeight m k p = 1`! -/
theorem tentWeight_sum_one (m : ℕ) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Fin (m + 2), tentWeight m k p = 1 := by
  simp_rw [tentWeight_eq_scaled]
  set u : ℚ := (m + 1 : ℚ) * p
  have hm_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hu0 : 0 ≤ u := mul_nonneg hm_pos.le hp0
  have hu1 : u ≤ (m + 1 : ℚ) := by
    calc u = (m + 1 : ℚ) * p := rfl
      _ ≤ (m + 1 : ℚ) * 1 := mul_le_mul_of_nonneg_left hp1 hm_pos.le
      _ = (m + 1 : ℚ) := mul_one _
  rcases eq_or_lt_of_le hu1 with hu_eq | hu_lt
  · -- Right endpoint `p = 1`, `u = m + 1`: only `k = Fin.last (m + 1)` is nonzero
    let klast : Fin (m + 2) := ⟨m + 1, by omega⟩
    have hite : ∀ k : Fin (m + 2),
        max 0 (1 - |u - (k.1 : ℚ)|) = if k = klast then 1 else 0 := fun k => by
      by_cases hk : k = klast
      · subst hk
        simp only [↓reduceIte, klast, hu_eq]
        push_cast
        norm_num
      · simp only [hk, ↓reduceIte]
        have hklt : k.1 < m + 1 := by
          have hne : k.1 ≠ m + 1 := fun h => hk (Fin.ext h)
          omega
        have hkle : (k.1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Nat.le_of_lt_succ hklt)
        have hge : (1 : ℚ) ≤ u - (k.1 : ℚ) := by linarith
        rw [abs_of_nonneg (by linarith)]
        exact max_eq_left (by linarith)
    simp_rw [hite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · -- Interior `[0, 1)`, `0 ≤ u < m + 1`: only `j = ⌊u⌋₊` and `j + 1` are nonzero
    set j : ℕ := ⌊u⌋₊
    have hj_le : (j : ℚ) ≤ u := Nat.floor_le hu0
    have hj_lt_succ : u < (j : ℚ) + 1 := Nat.lt_floor_add_one u
    have hj_lt : j < m + 1 := by
      have hq : (j : ℚ) < ((m + 1 : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
    let j₁ : Fin (m + 2) := ⟨j, by omega⟩
    let j₂ : Fin (m + 2) := ⟨j + 1, by omega⟩
    have hne12 : j₁ ≠ j₂ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [j₁, j₂] at hv
      omega
    have hsplit : ∀ k : Fin (m + 2),
        max 0 (1 - |u - (k.1 : ℚ)|) =
          (if k = j₁ then (j : ℚ) + 1 - u else 0) +
          (if k = j₂ then u - (j : ℚ) else 0) := fun k => by
      by_cases hk1 : k = j₁
      · subst hk1
        simp only [↓reduceIte, hne12, add_zero, j₁]
        rw [abs_of_nonneg (by linarith)]
        have hnn : 0 ≤ (j : ℚ) + 1 - u := by linarith
        have heq : 1 - (u - (j : ℚ)) = (j : ℚ) + 1 - u := by ring
        rw [heq, max_eq_right hnn]
      · by_cases hk2 : k = j₂
        · subst hk2
          simp only [hk1, ↓reduceIte, zero_add, j₂]
          push_cast
          have hneg : u - ((j : ℚ) + 1) ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          have hnn : 0 ≤ u - (j : ℚ) := by linarith
          have heq : 1 - -(u - ((j : ℚ) + 1)) = u - (j : ℚ) := by ring
          rw [heq, max_eq_right hnn]
        · simp only [hk1, hk2, ↓reduceIte, add_zero]
          have hne1 : k.1 ≠ j := fun h => hk1 (Fin.ext h)
          have hne2 : k.1 ≠ j + 1 := fun h => hk2 (Fin.ext h)
          have hge1 : (1 : ℚ) ≤ |u - (k.1 : ℚ)| := by
            rcases lt_or_gt_of_ne hne1 with hlt | hgt
            · have hk_le : (k.1 : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast hlt
              rw [abs_of_nonneg (by linarith)]
              linarith
            · have hk_ge : (j : ℚ) + 2 ≤ (k.1 : ℚ) := by
                have h2 : j + 2 ≤ k.1 := by omega
                exact_mod_cast h2
              rw [abs_of_nonpos (by linarith)]
              linarith
          exact max_eq_left (by linarith)
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- **Sharp `L²` Sum Bound (`tentWeight_sq_sum_le_one`)**:
Because `0 ≤ tentWeight m k p ≤ 1` and `∑ k, tentWeight m k p = 1`,
`∑ k : Fin (m + 2), tentWeight m k p ^ 2 ≤ 1` (completely independent of `m`!). -/
theorem tentWeight_sq_sum_le_one (m : ℕ) {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Fin (m + 2), tentWeight m k p ^ 2 ≤ 1 := by
  calc ∑ k : Fin (m + 2), tentWeight m k p ^ 2
      ≤ ∑ k : Fin (m + 2), tentWeight m k p := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h0 := tentWeight_nonneg m k p
        have h1 := tentWeight_le_one m k p
        nlinarith
    _ = 1 := tentWeight_sum_one m hp0 hp1

/-! ### §1.2 Label-Efficient Bandit Multicalibration Forecaster -/

section BanditMultiCalibration

variable {ι : Type*} [Fintype ι]

/-- Tent-weighted multicalibration critic bank indexed by `ι × Fin (m + 2)`:
for context `i : ι` and grid bucket `k : Fin (m + 2)`,
`banditMultiCalCritic ctx m (i, k) t p = ctx i t * tentWeight m k p`. -/
def banditMultiCalCritic (ctx : ι → ℕ → ℚ) (m : ℕ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (p : ℚ) : ℚ :=
  ctx ik.1 t * tentWeight m ik.2 p

omit [Fintype ι] in
theorem banditMultiCalCritic_lip {ctx : ι → ℕ → ℚ}
    (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1) (m : ℕ)
    (ik : ι × Fin (m + 2)) (t : ℕ) :
    IsLipschitzOnUnit (banditMultiCalCritic ctx m ik t) (m + 1 : ℚ) := by
  intro x y hx0 hx1 hy0 hy1
  unfold banditMultiCalCritic
  have hc0 := (hctx ik.1 t).1
  have hc1 := (hctx ik.1 t).2
  have hlip := tentWeight_lip m ik.2 x y hx0 hx1 hy0 hy1
  calc |ctx ik.1 t * tentWeight m ik.2 x - ctx ik.1 t * tentWeight m ik.2 y|
      = |ctx ik.1 t * (tentWeight m ik.2 x - tentWeight m ik.2 y)| := by congr 1; ring
    _ = |ctx ik.1 t| * |tentWeight m ik.2 x - tentWeight m ik.2 y| := abs_mul _ _
    _ = ctx ik.1 t * |tentWeight m ik.2 x - tentWeight m ik.2 y| := by rw [abs_of_nonneg hc0]
    _ ≤ 1 * ((m + 1 : ℚ) * |x - y|) :=
        mul_le_mul hc1 hlip (abs_nonneg _) zero_le_one
    _ = (m + 1 : ℚ) * |x - y| := one_mul _

omit [Fintype ι] in
theorem banditMultiCalCritic_bound {ctx : ι → ℕ → ℚ}
    (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1) (m : ℕ)
    (ik : ι × Fin (m + 2)) (t : ℕ) (p : ℚ) :
    |banditMultiCalCritic ctx m ik t p| ≤ 1 := by
  unfold banditMultiCalCritic
  have hnn : 0 ≤ ctx ik.1 t * tentWeight m ik.2 p :=
    mul_nonneg (hctx ik.1 t).1 (tentWeight_nonneg m ik.2 p)
  have hle : ctx ik.1 t * tentWeight m ik.2 p ≤ 1 := by
    calc ctx ik.1 t * tentWeight m ik.2 p
        ≤ 1 * 1 := mul_le_mul (hctx ik.1 t).2 (tentWeight_le_one m ik.2 p)
          (tentWeight_nonneg m ik.2 p) zero_le_one
      _ = 1 := one_mul 1
  rwa [abs_of_nonneg hnn]

/-- Cumulative importance-weighted state of the label-efficient bandit multicalibration
forecaster on context bank `ctx : ι → ℕ → ℚ` and `(m + 2)`-point tent grid. -/
def banditMultiCalState (ctx : ι → ℕ → ℚ) (m : ℕ) (q y : ℕ → ℚ) :
    (t : ℕ) → (Fin t → Bool) → ι × Fin (m + 2) → ℚ :=
  banditDefensiveState (banditMultiCalCritic ctx m) (m + 1 : ℚ) q y

/-- Round-`t` forecast `p_t ∈ [0, 1]` of the label-efficient bandit multicalibration forecaster
given past query outcomes `z : Fin t → Bool`. -/
def banditMultiCalForecast (ctx : ι → ℕ → ℚ) (m : ℕ) (q y : ℕ → ℚ)
    (t : ℕ) (z : Fin t → Bool) : ℚ :=
  banditDefensiveForecast (banditMultiCalCritic ctx m) (m + 1 : ℚ) q y t z

theorem banditMultiCalForecast_in_unit (ctx : ι → ℕ → ℚ) (m : ℕ) (q y : ℕ → ℚ)
    (t : ℕ) (z : Fin t → Bool) :
    0 ≤ banditMultiCalForecast ctx m q y t z ∧ banditMultiCalForecast ctx m q y t z ≤ 1 :=
  defensiveAction_in_unit (banditMultiCalCritic ctx m) (m + 1 : ℚ)
    (banditMultiCalState ctx m q y t z) t

/-- **Direct Label-Efficient Bandit Multicalibration Error Bound
(`banditMultiCal_expected_err_bound_rat`)**:
Plugging `banditMultiCalCritic` directly into `bandit_defensive_expected_regret_rat`
yields for EVERY context `i : ι` and EVERY tent bucket `k : Fin (m + 2)`:
`(E_z[∑_{t < T} ctx i t * tentWeight m k p_t * (y_t - p_t)])^2 ≤ (2 + |ι| * (m + 2) / γ) * T`! -/
theorem banditMultiCal_expected_err_bound_rat
    {ctx : ι → ℕ → ℚ} (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1)
    (T : ℕ) (i : ι) (k : Fin (m + 2)) :
    (∑ z : Fin T → Bool, queryPathProb q T z *
        ∑ t : Fin T,
          let p := banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
          ctx i t.1 * tentWeight m k p * (y t.1 - p)) ^ 2 ≤
      (2 + (Fintype.card ι : ℚ) * ((m + 2 : ℕ) : ℚ) / γ) * (T : ℚ) := by
  have h := bandit_defensive_expected_regret_rat
    (c := banditMultiCalCritic ctx m) (L := (m + 1 : ℚ)) (B := 1) hγ
    (fun ik t => banditMultiCalCritic_lip hctx m ik t)
    (fun ik t p _ _ => banditMultiCalCritic_bound hctx m ik t p)
    hq hy T (i, k)
  simpa only [banditMultiCalForecast, banditMultiCalCritic, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, one_pow, mul_one] using h

/-- Exact unbiasedness of `banditMultiCalState` across query trajectories `z : Fin T → Bool`. -/
theorem banditMultiCal_unbiased (ctx : ι → ℕ → ℚ) (m : ℕ)
    {γ : ℚ} (hγ : 0 < γ) {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    (y : ℕ → ℚ) (T : ℕ) (ik : ι × Fin (m + 2)) :
    ∑ z : Fin T → Bool, queryPathProb q T z * banditMultiCalState ctx m q y T z ik =
      ∑ z : Fin T → Bool, queryPathProb q T z *
        ∑ t : Fin T,
          let p := banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
          ctx ik.1 t.1 * tentWeight m ik.2 p * (y t.1 - p) := by
  induction T with
  | zero => simp [banditMultiCalState, banditDefensiveState]
  | succ k ih =>
    rw [sum_fin_succ_eq_sum_snoc, sum_fin_succ_eq_sum_snoc]
    have hL : ∀ z' : Fin k → Bool,
        ∑ b : Bool,
          queryPathProb q (k + 1) (Fin.snoc z' b) *
            banditMultiCalState ctx m q y (k + 1) (Fin.snoc z' b) ik =
        queryPathProb q k z' * banditMultiCalState ctx m q y k z' ik +
          queryPathProb q k z' *
            (let p := banditMultiCalForecast ctx m q y k z'
             ctx ik.1 k * tentWeight m ik.2 p * (y k - p)) := by
      intro z'
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
      dsimp only [banditMultiCalState]
      rw [banditDefensiveState_snoc, banditDefensiveState_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hqne : q k ≠ 0 := ne_of_gt (lt_of_lt_of_le hγ (hq k).1)
      set G := banditDefensiveState (banditMultiCalCritic ctx m) (m + 1 : ℚ) q y k z'
      set p := defensiveAction (banditMultiCalCritic ctx m) (m + 1 : ℚ) G k
      have hub := (bandit_critic_unbiased hqne (banditMultiCalCritic ctx m ik k p) p (y k)).2
      have halg :
          queryPathProb q k z' * q k *
              (G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true) +
            queryPathProb q k z' * (1 - q k) *
              (G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false) =
          queryPathProb q k z' * G ik +
            queryPathProb q k z' *
              (q k * iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true +
                (1 - q k) *
                  iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false) := by
        ring
      rw [halg, hub]
      rfl
    have hR : ∀ z' : Fin k → Bool,
        ∑ b : Bool,
          queryPathProb q (k + 1) (Fin.snoc z' b) *
            (∑ t : Fin (k + 1),
              let p := banditMultiCalForecast ctx m q y t.1
                (pathPrefix (Nat.le_of_lt t.2) (Fin.snoc z' b))
              ctx ik.1 t.1 * tentWeight m ik.2 p * (y t.1 - p)) =
        queryPathProb q k z' *
            (∑ t : Fin k,
              let p := banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z')
              ctx ik.1 t.1 * tentWeight m ik.2 p * (y t.1 - p)) +
          queryPathProb q k z' *
            (let p := banditMultiCalForecast ctx m q y k z'
             ctx ik.1 k * tentWeight m ik.2 p * (y k - p)) := by
      intro z'
      have hsum_split : ∀ b : Bool,
          (∑ t : Fin (k + 1),
            let p := banditMultiCalForecast ctx m q y t.1
              (pathPrefix (Nat.le_of_lt t.2) (Fin.snoc z' b))
            ctx ik.1 t.1 * tentWeight m ik.2 p * (y t.1 - p)) =
          (∑ t : Fin k,
            let p := banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z')
            ctx ik.1 t.1 * tentWeight m ik.2 p * (y t.1 - p)) +
            (let p := banditMultiCalForecast ctx m q y k z'
             ctx ik.1 k * tentWeight m ik.2 p * (y k - p)) := fun b => by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hp := pathPrefix_snoc_of_le (Nat.le_of_lt t.2) z' b
          dsimp only
          rw [hp]; rfl
        · have hp : pathPrefix (Nat.le_of_lt (Fin.last k).2) (Fin.snoc z' b) = z' := by
            have h := pathPrefix_snoc_of_le (le_refl k) z' b
            rwa [pathPrefix_refl] at h
          dsimp only
          rw [hp]; rfl
      simp_rw [hsum_split]
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hL, hR]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih]

/-- **Sharp `m`-Independent Expected Potential Bound (`banditMultiCal_expected_pot_bound`)**:
Because `∑_{k : Fin (m + 2)} tentWeight m k p ^ 2 ≤ 1`, the expected quadratic potential across
ALL `|ι| * (m + 2)` critics grows by ONLY `2 + |ι| / γ` per round (independent of grid size `m`!):
`E_z[defensivePot (banditMultiCalState ctx m q y T z)] ≤ (2 + |ι| / γ) * T`! -/
theorem banditMultiCal_expected_pot_bound
    {ctx : ι → ℕ → ℚ} (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (T : ℕ) :
    ∑ z : Fin T → Bool,
        queryPathProb q T z * defensivePot (banditMultiCalState ctx m q y T z) ≤
      (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  set C : ℚ := 2 + (Fintype.card ι : ℚ) / γ
  induction T with
  | zero => simp [banditMultiCalState, banditDefensiveState, defensivePot]
  | succ k ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ z' : Fin k → Bool,
        ∑ b : Bool,
          queryPathProb q (k + 1) (Fin.snoc z' b) *
            defensivePot (banditMultiCalState ctx m q y (k + 1) (Fin.snoc z' b)) ≤
        queryPathProb q k z' *
          (defensivePot (banditMultiCalState ctx m q y k z') + C) := by
      intro z'
      set G := banditMultiCalState ctx m q y k z'
      set p := defensiveAction (banditMultiCalCritic ctx m) (m + 1 : ℚ) G k
      have hp := defensiveAction_in_unit (banditMultiCalCritic ctx m) (m + 1 : ℚ) G k
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
      have hGtrue : banditMultiCalState ctx m q y (k + 1) (Fin.snoc z' true) =
          fun ik => G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true :=
        funext fun ik => banditDefensiveState_snoc _ _ _ _ k z' true ik
      have hGfalse : banditMultiCalState ctx m q y (k + 1) (Fin.snoc z' false) =
          fun ik => G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false :=
        funext fun ik => banditDefensiveState_snoc _ _ _ _ k z' false ik
      rw [hGtrue, hGfalse]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hfac :
          queryPathProb q k z' * q k *
              defensivePot (fun ik =>
                G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true) +
            queryPathProb q k z' * (1 - q k) *
              defensivePot (fun ik =>
                G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false) =
          queryPathProb q k z' *
            (q k * defensivePot (fun ik =>
                G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true) +
              (1 - q k) * defensivePot (fun ik =>
                G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false)) := by
        ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (queryPathProb_nonneg hq01 k z')
      have hexp :
          q k * defensivePot (fun ik =>
              G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true) +
            (1 - q k) * defensivePot (fun ik =>
              G ik + iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false) =
          defensivePot G +
            2 * ∑ ik : ι × Fin (m + 2), G ik *
              (q k * iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true +
                (1 - q k) *
                  iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false) +
            ∑ ik : ι × Fin (m + 2),
              (q k * iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true ^ 2 +
                (1 - q k) *
                  iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false ^ 2) := by
        unfold defensivePot
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ik _ => by ring
      rw [hexp]
      have hqpos : 0 < q k := lt_of_lt_of_le hγ (hq k).1
      have hqne : q k ≠ 0 := ne_of_gt hqpos
      have hD_lip : IsLipschitzOnUnit (defensiveDir (banditMultiCalCritic ctx m) G k)
          ((∑ ik : ι × Fin (m + 2), |G ik|) * (m + 1 : ℚ)) :=
        IsLipschitzOnUnit.sum_mul G (fun ik => banditMultiCalCritic ctx m ik k)
          (fun ik => banditMultiCalCritic_lip hctx m ik k)
      have hsteer : defensiveDir (banditMultiCalCritic ctx m) G k p * (y k - p) ≤ 1 :=
        le_trans
          (defensiveForecast_steering_bound (defensiveDir (banditMultiCalCritic ctx m) G k) hD_lip
            (defensivePrecision (m + 1 : ℚ) G) (hy k).1 (hy k).2)
          (div_two_pow_bisectSteps_le_one _)
      have hcross :
          ∑ ik : ι × Fin (m + 2), G ik *
            (q k * iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true +
              (1 - q k) *
                iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false) ≤ 1 := by
        have hrew : ∀ ik : ι × Fin (m + 2),
            q k * iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true +
              (1 - q k) *
                iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false =
            banditMultiCalCritic ctx m ik k p * (y k - p) := fun ik =>
          (bandit_critic_unbiased hqne (banditMultiCalCritic ctx m ik k p) p (y k)).2
        simp_rw [hrew]
        have hdir : ∑ ik : ι × Fin (m + 2), G ik * (banditMultiCalCritic ctx m ik k p * (y k - p)) =
            defensiveDir (banditMultiCalCritic ctx m) G k p * (y k - p) := by
          unfold defensiveDir
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ik _ => by ring
        rw [hdir]
        exact hsteer
      have hvar :
          ∑ ik : ι × Fin (m + 2),
            (q k * iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) true ^ 2 +
              (1 - q k) *
                iwCriticGain (banditMultiCalCritic ctx m ik k p) (q k) p (y k) false ^ 2) ≤
          (Fintype.card ι : ℚ) / γ := by
        rw [Fintype.sum_prod_type]
        calc ∑ i : ι, ∑ j : Fin (m + 2),
              (q k * iwCriticGain (banditMultiCalCritic ctx m (i, j) k p) (q k) p (y k) true ^ 2 +
                (1 - q k) *
                  iwCriticGain (banditMultiCalCritic ctx m (i, j) k p) (q k) p (y k) false ^ 2)
            ≤ ∑ _i : ι, (1 : ℚ) / γ := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc ∑ j : Fin (m + 2),
                    (q k * iwCriticGain
                        (banditMultiCalCritic ctx m (i, j) k p) (q k) p (y k) true ^ 2 +
                      (1 - q k) * iwCriticGain
                        (banditMultiCalCritic ctx m (i, j) k p) (q k) p (y k) false ^ 2)
                  ≤ ∑ j : Fin (m + 2), tentWeight m j p ^ 2 / γ := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    have hbd : |banditMultiCalCritic ctx m (i, j) k p| ≤ tentWeight m j p := by
                      unfold banditMultiCalCritic
                      rw [abs_mul, abs_of_nonneg (hctx i k).1,
                        abs_of_nonneg (tentWeight_nonneg m j p)]
                      calc ctx i k * tentWeight m j p
                          ≤ 1 * tentWeight m j p :=
                            mul_le_mul_of_nonneg_right (hctx i k).2 (tentWeight_nonneg m j p)
                        _ = tentWeight m j p := one_mul _
                    exact bandit_critic_second_moment_le hγ (hq k).1 hbd hp.1 hp.2 (hy k).1 (hy k).2
                _ = (∑ j : Fin (m + 2), tentWeight m j p ^ 2) / γ := by rw [Finset.sum_div]
                _ ≤ 1 / γ := div_le_div_of_nonneg_right (tentWeight_sq_sum_le_one m hp.1 hp.2) hγ.le
          _ = (Fintype.card ι : ℚ) / γ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      dsimp only [C]
      linarith
    calc ∑ z' : Fin k → Bool, ∑ b : Bool,
          queryPathProb q (k + 1) (Fin.snoc z' b) *
            defensivePot (banditMultiCalState ctx m q y (k + 1) (Fin.snoc z' b))
        ≤ ∑ z' : Fin k → Bool,
            queryPathProb q k z' * (defensivePot (banditMultiCalState ctx m q y k z') + C) :=
          Finset.sum_le_sum fun z' _ => hstep z'
      _ = (∑ z' : Fin k → Bool,
            queryPathProb q k z' * defensivePot (banditMultiCalState ctx m q y k z')) + C := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, queryPathProb_sum_one q k, one_mul]
      _ ≤ C * ((k + 1 : ℕ) : ℚ) := by
          push_cast; linarith

/-- **Sharp `L1`-Across-Buckets Label-Efficient Multicalibration Bound
(`banditMultiCal_expected_l1_bound_rat`)**:
For EVERY context `i : ι`, summing absolute expected calibration errors over all `m + 2` tent
buckets satisfies:
`(∑_k |E_z[∑_{t < T} ctx i t * tentWeight m k p_t * (y_t - p_t)]|)^2`
`  ≤ (m + 2) * (2 + |ι| / γ) * T`! -/
theorem banditMultiCal_expected_l1_bound_rat
    {ctx : ι → ℕ → ℚ} (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1)
    (T : ℕ) (i : ι) :
    (∑ k : Fin (m + 2),
        |∑ z : Fin T → Bool, queryPathProb q T z *
          ∑ t : Fin T,
            let p := banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
            ctx i t.1 * tentWeight m k p * (y t.1 - p)|) ^ 2 ≤
      ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  let E : Fin (m + 2) → ℚ := fun k =>
    ∑ z : Fin T → Bool, queryPathProb q T z *
      ∑ t : Fin T,
        let p := banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
        ctx i t.1 * tentWeight m k p * (y t.1 - p)
  have hE_sq_sum : ∑ k : Fin (m + 2), (E k) ^ 2 ≤ (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) := by
    calc ∑ k : Fin (m + 2), (E k) ^ 2
        = ∑ k : Fin (m + 2),
            (∑ z : Fin T → Bool,
              queryPathProb q T z * banditMultiCalState ctx m q y T z (i, k)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [banditMultiCal_unbiased ctx m hγ hq y T (i, k)]
      _ ≤ ∑ k : Fin (m + 2),
            ∑ z : Fin T → Bool,
              queryPathProb q T z * (banditMultiCalState ctx m q y T z (i, k)) ^ 2 :=
          Finset.sum_le_sum fun k _ =>
            sq_expect_le_expect_sq (queryPathProb_nonneg hq01 T) (queryPathProb_sum_one q T) _
      _ = ∑ z : Fin T → Bool,
            queryPathProb q T z *
              ∑ k : Fin (m + 2), (banditMultiCalState ctx m q y T z (i, k)) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ z : Fin T → Bool,
            queryPathProb q T z * defensivePot (banditMultiCalState ctx m q y T z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (queryPathProb_nonneg hq01 T z)
          unfold defensivePot
          rw [Fintype.sum_prod_type]
          exact Finset.single_le_sum
            (f := fun i' => ∑ k : Fin (m + 2), (banditMultiCalState ctx m q y T z (i', k)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
      _ ≤ (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) :=
          banditMultiCal_expected_pot_bound hctx m hγ hq hy T
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2))) (fun k => |E k|)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have habs_sq : ∑ k : Fin (m + 2), |E k| ^ 2 = ∑ k : Fin (m + 2), (E k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => sq_abs (E k)
  rw [habs_sq] at hcs
  calc (∑ k : Fin (m + 2), |E k|) ^ 2
      ≤ ((m + 2 : ℕ) : ℚ) * ∑ k : Fin (m + 2), (E k) ^ 2 := hcs
    _ ≤ ((m + 2 : ℕ) : ℚ) * ((2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) :=
        mul_le_mul_of_nonneg_left hE_sq_sum (Nat.cast_nonneg _)
    _ = ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) := by ring

/-! ### §1.3 Expected Decision-Theoretic Label-Efficient Bandit Omniprediction -/

/-- Expected cumulative loss of the tent-weighted Bayes rule under `banditMultiCalForecast`:
at round `t` with forecast `p_t ∈ [0, 1]`, action `br (gridPt m k)` is played with probability
`tentWeight m k p_t`. -/
def banditOmniExpLoss {A : Type*} (ctx : ι → ℕ → ℚ) (m : ℕ) (q y : ℕ → ℚ)
    (ℓ : A → Bool → ℚ) (br : ℚ → A) (T : ℕ) : ℚ :=
  ∑ z : Fin T → Bool, queryPathProb q T z *
    ∑ t : Fin T, ∑ k : Fin (m + 2),
      tentWeight m k (banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)) *
        affLoss ℓ (br (gridPt m k)) (y t.1)

/-- **Exact Squared Label-Efficient Bandit Omniprediction Bound
(`banditMultiCal_omniprediction_sq_bound_rat`)**:
Simultaneously for EVERY `[0, L]`-bounded loss `ℓ : A → Bool → ℚ` and EVERY hypothesis `h : ℕ → A`
whose action indicators `hypIndicator h a` are in `ctx`, the expected excess decision regret above
the discretization floor `(2 * L / (m + 1)) * T` satisfies the exact squared rational bound
(zero `ratCeilSqrt` slack):
`max 0 (regret - (2 * L / (m + 1)) * T)^2 ≤ (2 * L * |A|)^2 * (m + 2) * (2 + |ι| / γ) * T`! -/
theorem banditMultiCal_omniprediction_sq_bound_rat
    {A : Type*} [Fintype A] [DecidableEq A]
    {ctx : ι → ℕ → ℚ} (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (T : ℕ)
    (h : ℕ → A) (idx : A → ι) (hidx : ∀ a t, ctx (idx a) t = hypIndicator h a t)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    let regret := banditOmniExpLoss ctx m q y ℓ br T - ∑ t : Fin T, affLoss ℓ (h t.1) (y t.1)
    max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ^ 2 ≤
      (2 * L * (Fintype.card A : ℚ)) ^ 2 *
        (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) := by
  intro regret
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  have hL0 : 0 ≤ L := le_trans (hL (h 0) true).1 (hL (h 0) true).2
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ L := fun a => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a true).1, (hL a true).2, (hL a false).1, (hL a false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  let pOf : (Fin T → Bool) → Fin T → ℚ := fun z t =>
    banditMultiCalForecast ctx m q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
  have hpOf_unit : ∀ z t, 0 ≤ pOf z t ∧ pOf z t ≤ 1 := fun z t =>
    banditMultiCalForecast_in_unit ctx m q y t.1 _
  -- Step 1: Rewrite hypothesis loss as expectation over `queryPathProb` and `tentWeight`
  have hhyp :
      ∑ t : Fin T, affLoss ℓ (h t.1) (y t.1) =
      ∑ z : Fin T → Bool, queryPathProb q T z *
        ∑ t : Fin T, ∑ k : Fin (m + 2),
          tentWeight m k (pOf z t) * affLoss ℓ (h t.1) (y t.1) := by
    have hinner : ∀ z : Fin T → Bool,
        ∑ t : Fin T, ∑ k : Fin (m + 2),
          tentWeight m k (pOf z t) * affLoss ℓ (h t.1) (y t.1) =
        ∑ t : Fin T, affLoss ℓ (h t.1) (y t.1) := fun z => by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, tentWeight_sum_one m (hpOf_unit z t).1 (hpOf_unit z t).2, one_mul]
    simp_rw [hinner, ← Finset.sum_mul, queryPathProb_sum_one q T, one_mul]
  -- Step 2: Pointwise Bayes-optimality + tent-support grid-snapping decomposition
  have hdecomp :
      regret ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        ∑ z : Fin T → Bool, queryPathProb q T z *
          ∑ t : Fin T, ∑ k : Fin (m + 2),
            tentWeight m k (pOf z t) * (y t.1 - pOf z t) *
              (Δ (br (gridPt m k)) - Δ (h t.1)) := by
    dsimp only [regret, banditOmniExpLoss]
    rw [hhyp, ← Finset.sum_sub_distrib]
    have hpt : ∀ z : Fin T → Bool,
        (∑ t : Fin T, ∑ k : Fin (m + 2),
            tentWeight m k (pOf z t) * affLoss ℓ (br (gridPt m k)) (y t.1)) -
          (∑ t : Fin T, ∑ k : Fin (m + 2),
            tentWeight m k (pOf z t) * affLoss ℓ (h t.1) (y t.1)) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ t : Fin T, ∑ k : Fin (m + 2),
            tentWeight m k (pOf z t) * (y t.1 - pOf z t) *
              (Δ (br (gridPt m k)) - Δ (h t.1)) := fun z => by
      rw [← Finset.sum_sub_distrib]
      have hdisc : (2 * L / (m + 1 : ℚ)) * (T : ℚ) =
          ∑ _t : Fin T, (2 * L / (m + 1 : ℚ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      rw [hdisc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Finset.sum_sub_distrib]
      have hround_disc : (2 * L / (m + 1 : ℚ)) =
          ∑ k : Fin (m + 2), (tentWeight m k (pOf z t) / (m + 1 : ℚ)) * (2 * L) := by
        have h1 : ∑ k : Fin (m + 2), (tentWeight m k (pOf z t) / (m + 1 : ℚ)) * (2 * L) =
            (∑ k : Fin (m + 2), tentWeight m k (pOf z t)) * (2 * L / (m + 1 : ℚ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, tentWeight_sum_one m (hpOf_unit z t).1 (hpOf_unit z t).2, one_mul]
      rw [hround_disc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hopt : affLoss ℓ (br (gridPt m k)) (gridPt m k) ≤
          affLoss ℓ (h t.1) (gridPt m k) := hbr k (h t.1)
      have h1 := affLoss_sub ℓ (br (gridPt m k)) (y t.1) (gridPt m k)
      have h2 := affLoss_sub ℓ (h t.1) (y t.1) (gridPt m k)
      have hsplit_loss :
          affLoss ℓ (br (gridPt m k)) (y t.1) - affLoss ℓ (h t.1) (y t.1) ≤
            (y t.1 - pOf z t) * (Δ (br (gridPt m k)) - Δ (h t.1)) +
            (pOf z t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (h t.1)) := by
        dsimp only [Δ]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsplit_loss (tentWeight_nonneg m k (pOf z t))
      have hsnap :
          tentWeight m k (pOf z t) *
              ((pOf z t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (h t.1))) ≤
            (tentWeight m k (pOf z t) / (m + 1 : ℚ)) * (2 * L) := by
        calc tentWeight m k (pOf z t) *
                ((pOf z t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (h t.1)))
            ≤ |tentWeight m k (pOf z t) *
                ((pOf z t - gridPt m k) * (Δ (br (gridPt m k)) - Δ (h t.1)))| := le_abs_self _
          _ = tentWeight m k (pOf z t) * |pOf z t - gridPt m k| *
                |Δ (br (gridPt m k)) - Δ (h t.1)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (tentWeight_nonneg m k (pOf z t)), mul_assoc]
          _ ≤ (tentWeight m k (pOf z t) / (m + 1 : ℚ)) * (2 * L) :=
              mul_le_mul (tentWeight_mul_abs_sub_gridPt_le m k (pOf z t))
                (hΔ_diff _ _) (abs_nonneg _)
                (div_nonneg (tentWeight_nonneg m k (pOf z t)) (by positivity))
      linarith
    calc ∑ z : Fin T → Bool,
          (queryPathProb q T z *
              ∑ t : Fin T, ∑ k : Fin (m + 2),
                tentWeight m k (pOf z t) * affLoss ℓ (br (gridPt m k)) (y t.1) -
            queryPathProb q T z *
              ∑ t : Fin T, ∑ k : Fin (m + 2),
                tentWeight m k (pOf z t) * affLoss ℓ (h t.1) (y t.1))
        = ∑ z : Fin T → Bool,
            queryPathProb q T z *
              ((∑ t : Fin T, ∑ k : Fin (m + 2),
                  tentWeight m k (pOf z t) * affLoss ℓ (br (gridPt m k)) (y t.1)) -
                (∑ t : Fin T, ∑ k : Fin (m + 2),
                  tentWeight m k (pOf z t) * affLoss ℓ (h t.1) (y t.1))) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ ∑ z : Fin T → Bool,
            queryPathProb q T z *
              ((2 * L / (m + 1 : ℚ)) * (T : ℚ) +
                ∑ t : Fin T, ∑ k : Fin (m + 2),
                  tentWeight m k (pOf z t) * (y t.1 - pOf z t) *
                    (Δ (br (gridPt m k)) - Δ (h t.1))) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hpt z) (queryPathProb_nonneg hq01 T z)
      _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
            ∑ z : Fin T → Bool, queryPathProb q T z *
              ∑ t : Fin T, ∑ k : Fin (m + 2),
                tentWeight m k (pOf z t) * (y t.1 - pOf z t) *
                  (Δ (br (gridPt m k)) - Δ (h t.1)) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, queryPathProb_sum_one q T, one_mul]
  -- Step 3: Partition the expected multicalibration term by `a = h t.1`
  let E : A → Fin (m + 2) → ℚ := fun a k =>
    ∑ z : Fin T → Bool, queryPathProb q T z *
      ∑ t : Fin T, ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)
  have hpart :
      ∑ z : Fin T → Bool, queryPathProb q T z *
        ∑ t : Fin T, ∑ k : Fin (m + 2),
          tentWeight m k (pOf z t) * (y t.1 - pOf z t) *
            (Δ (br (gridPt m k)) - Δ (h t.1)) =
      ∑ a : A, ∑ k : Fin (m + 2), (Δ (br (gridPt m k)) - Δ a) * E a k := by
    have hstep_z : ∀ z : Fin T → Bool,
        queryPathProb q T z *
          ∑ t : Fin T, ∑ k : Fin (m + 2),
            tentWeight m k (pOf z t) * (y t.1 - pOf z t) *
              (Δ (br (gridPt m k)) - Δ (h t.1)) =
        ∑ a : A, ∑ k : Fin (m + 2),
          (Δ (br (gridPt m k)) - Δ a) *
            (queryPathProb q T z *
              ∑ t : Fin T,
                ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) := fun z => by
      have hinner :
          ∑ t : Fin T, ∑ k : Fin (m + 2),
            tentWeight m k (pOf z t) * (y t.1 - pOf z t) *
              (Δ (br (gridPt m k)) - Δ (h t.1)) =
          ∑ t : Fin T, ∑ k : Fin (m + 2), ∑ a : A,
            (Δ (br (gridPt m k)) - Δ a) *
              (ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
        have hite :
            ∑ a : A, (Δ (br (gridPt m k)) - Δ a) *
                (ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) =
            ∑ a : A, if a = h t.1 then
              (Δ (br (gridPt m k)) - Δ a) *
                (tentWeight m k (pOf z t) * (y t.1 - pOf z t)) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hidx a t.1]
          unfold hypIndicator
          by_cases ha : a = h t.1
          · subst ha; simp
          · have ha' : h t.1 ≠ a := Ne.symm ha
            simp [ha, ha']
        rw [hite, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      rw [hinner]
      have hcomm :
          ∑ t : Fin T, ∑ k : Fin (m + 2), ∑ a : A,
            (Δ (br (gridPt m k)) - Δ a) *
              (ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) =
          ∑ a : A, ∑ k : Fin (m + 2),
            (Δ (br (gridPt m k)) - Δ a) *
              (∑ t : Fin T,
                ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) := by
        calc ∑ t : Fin T, ∑ k : Fin (m + 2), ∑ a : A,
                (Δ (br (gridPt m k)) - Δ a) *
                  (ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t))
            = ∑ t : Fin T, ∑ a : A, ∑ k : Fin (m + 2),
                (Δ (br (gridPt m k)) - Δ a) *
                  (ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) :=
              Finset.sum_congr rfl fun t _ => Finset.sum_comm
          _ = ∑ a : A, ∑ t : Fin T, ∑ k : Fin (m + 2),
                (Δ (br (gridPt m k)) - Δ a) *
                  (ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) :=
              Finset.sum_comm
          _ = ∑ a : A, ∑ k : Fin (m + 2), ∑ t : Fin T,
                (Δ (br (gridPt m k)) - Δ a) *
                  (ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : A, ∑ k : Fin (m + 2),
                (Δ (br (gridPt m k)) - Δ a) *
                  (∑ t : Fin T,
                    ctx (idx a) t.1 * tentWeight m k (pOf z t) * (y t.1 - pOf z t)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
                (Finset.mul_sum _ _ _).symm
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hstep_z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
  -- Step 4: Bound `regret - (2 * L / (m + 1)) * T` via `L1`-across-buckets bound and Cauchy–Schwarz
  let S : A → ℚ := fun a => ∑ k : Fin (m + 2), |E a k|
  have hS_nn : ∀ a, 0 ≤ S a := fun a => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hS_sq : ∀ a, (S a) ^ 2 ≤ ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ) :=
    fun a => banditMultiCal_expected_l1_bound_rat hctx m hγ hq hy T (idx a)
  have hexcess_le :
      regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤ (2 * L) * ∑ a : A, S a := by
    have h1 : regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤
        ∑ a : A, ∑ k : Fin (m + 2), (Δ (br (gridPt m k)) - Δ a) * E a k := by
      rw [← hpart]; linarith
    have h2 : ∑ a : A, ∑ k : Fin (m + 2), (Δ (br (gridPt m k)) - Δ a) * E a k ≤
        (2 * L) * ∑ a : A, S a := by
      calc ∑ a : A, ∑ k : Fin (m + 2), (Δ (br (gridPt m k)) - Δ a) * E a k
          ≤ ∑ a : A, ∑ k : Fin (m + 2), (2 * L) * |E a k| := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => ?_
            calc (Δ (br (gridPt m k)) - Δ a) * E a k
                ≤ |(Δ (br (gridPt m k)) - Δ a) * E a k| := le_abs_self _
              _ = |Δ (br (gridPt m k)) - Δ a| * |E a k| := abs_mul _ _
              _ ≤ (2 * L) * |E a k| :=
                  mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
        _ = ∑ a : A, (2 * L) * S a :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ = (2 * L) * ∑ a : A, S a := (Finset.mul_sum _ _ _).symm
    exact le_trans h1 h2
  have hsumS_nn : 0 ≤ (2 * L) * ∑ a : A, S a :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => hS_nn a)
  have hmax_le : max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ≤ (2 * L) * ∑ a : A, S a :=
    max_le hsumS_nn hexcess_le
  have hmax_nn : 0 ≤ max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) := le_max_left 0 _
  have hcsA := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset A) S
  rw [Finset.card_univ] at hcsA
  have hsumS_sq : (∑ a : A, S a) ^ 2 ≤
      (Fintype.card A : ℚ) ^ 2 *
        (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) := by
    calc (∑ a : A, S a) ^ 2
        ≤ (Fintype.card A : ℚ) * ∑ a : A, (S a) ^ 2 := hcsA
      _ ≤ (Fintype.card A : ℚ) *
            ∑ _a : A, (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hS_sq a) (Nat.cast_nonneg _)
      _ = (Fintype.card A : ℚ) ^ 2 *
            (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ^ 2
      ≤ ((2 * L) * ∑ a : A, S a) ^ 2 := by nlinarith
    _ = (2 * L) ^ 2 * (∑ a : A, S a) ^ 2 := mul_pow _ _ 2
    _ ≤ (2 * L) ^ 2 *
          ((Fintype.card A : ℚ) ^ 2 *
            (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ))) :=
        mul_le_mul_of_nonneg_left hsumS_sq (sq_nonneg _)
    _ = (2 * L * (Fintype.card A : ℚ)) ^ 2 *
          (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) := by ring

/-- **FLAGSHIP LABEL-EFFICIENT BANDIT OMNIPREDICTION THEOREM
(`banditMultiCal_is_online_omnipredictor_rat`)**:
Querying true labels `y_t ∈ [0, 1]` ONLY on a `γ`-fraction of rounds (`q_t ∈ [γ, 1]`),
`banditMultiCalForecast` guarantees that simultaneously for **EVERY** `[0, L]`-bounded loss
`ℓ : A → Bool → ℚ` and **EVERY** hypothesis `h : ℕ → A` whose action indicators lie in `ctx`,
playing the tent-weighted Bayes act achieves expected cumulative regret:
`≤ (2 * L / (m + 1)) * T + 2 * L * |A| * ratCeilSqrt ((m + 2) * (2 + |ι| / γ) * T)`
purely over `ℚ` (paying only `1 / √γ` for partial label feedback)! -/
theorem banditMultiCal_is_online_omnipredictor_rat
    {A : Type*} [Fintype A] [DecidableEq A]
    {ctx : ι → ℕ → ℚ} (hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1)
    (m : ℕ) {γ : ℚ} (hγ : 0 < γ)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (T : ℕ)
    (h : ℕ → A) (idx : A → ι) (hidx : ∀ a t, ctx (idx a) t = hypIndicator h a t)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    banditOmniExpLoss ctx m q y ℓ br T - ∑ t : Fin T, affLoss ℓ (h t.1) (y t.1) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      2 * L * (Fintype.card A : ℚ) *
        ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)) := by
  have hL0 : 0 ≤ L := le_trans (hL (h 0) true).1 (hL (h 0) true).2
  set V : ℚ := ((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ) / γ) * (T : ℚ)
  set regret := banditOmniExpLoss ctx m q y ℓ br T - ∑ t : Fin T, affLoss ℓ (h t.1) (y t.1)
  have hsq := banditMultiCal_omniprediction_sq_bound_rat hctx m hγ hq hy T h idx hidx ℓ hL br hbr
  have hV_le : V ≤ (ratCeilSqrt V) ^ 2 := le_ratCeilSqrt_sq V
  have hR_nn : 0 ≤ 2 * L * (Fintype.card A : ℚ) * ratCeilSqrt V := by
    have := ratCeilSqrt_pos V
    positivity
  have hsq2 : max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ^ 2 ≤
      (2 * L * (Fintype.card A : ℚ) * ratCeilSqrt V) ^ 2 := by
    calc max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ^ 2
        ≤ (2 * L * (Fintype.card A : ℚ)) ^ 2 * V := hsq
      _ ≤ (2 * L * (Fintype.card A : ℚ)) ^ 2 * (ratCeilSqrt V) ^ 2 :=
          mul_le_mul_of_nonneg_left hV_le (sq_nonneg _)
      _ = (2 * L * (Fintype.card A : ℚ) * ratCeilSqrt V) ^ 2 := by ring
  have hmax_nn : 0 ≤ max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) := le_max_left 0 _
  have hlin : max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ≤
      2 * L * (Fintype.card A : ℚ) * ratCeilSqrt V := by nlinarith
  have hsub : regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤
      2 * L * (Fintype.card A : ℚ) * ratCeilSqrt V := le_trans (le_max_right 0 _) hlin
  linarith

/-- **Asymptotic `ε`-Label-Efficient Bandit Omniprediction Corollary
(`banditMultiCal_eps_omnipredictor_rat`)**:
Given ANY finite hypothesis class `ℋ : H → ℕ → A`, ANY label-query floor `γ > 0`, ANY loss bound
`L > 0`, and ANY target accuracy `ε > 0`, there exist explicit grid size `m` and horizon `T₀ > 0`
such that for all `T ≥ T₀`, `banditMultiCalForecast` achieves average expected omniprediction
regret `≤ ε` simultaneously against EVERY `[0, L]`-bounded loss `ℓ` and EVERY hypothesis `ℋ h`! -/
theorem banditMultiCal_eps_omnipredictor_rat
    {H A : Type*} [Fintype H] [Fintype A] [DecidableEq A]
    (ℋ : H → ℕ → A) {γ L ε : ℚ} (hγ : 0 < γ) (hε : 0 < ε) :
    let ctx : H × A → ℕ → ℚ := fun ha t => hypIndicator (ℋ ha.1) ha.2 t
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (q y : ℕ → ℚ), (∀ t, γ ≤ q t ∧ q t ≤ 1) → (∀ t, 0 ≤ y t ∧ y t ≤ 1) →
        ∀ T ≥ T₀, ∀ (h : H) (ℓ : A → Bool → ℚ),
          (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
          ∀ (br : ℚ → A), (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
            (banditOmniExpLoss ctx m q y ℓ br T -
              ∑ t : Fin T, affLoss ℓ (ℋ h t.1) (y t.1)) / (T : ℚ) ≤ ε := by
  intro ctx
  have hctx : ∀ ha t, 0 ≤ ctx ha t ∧ ctx ha t ≤ 1 :=
    fun ha t => hypIndicator_bounds (ℋ ha.1) ha.2 t
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * L / ε)
  have hm_disc : 2 * L / (m + 1 : ℚ) ≤ ε / 2 := by
    have h1 : 4 * L < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let C : ℚ := (2 * L * (Fintype.card A : ℚ)) ^ 2 *
    (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ) / γ))
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (4 * C / ε ^ 2)
  refine ⟨m, T₀ + 1, Nat.succ_pos T₀, fun q y hq hy T hT h ℓ hL br hbr => ?_⟩
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsq := banditMultiCal_omniprediction_sq_bound_rat hctx m hγ hq hy T
    (ℋ h) (fun a => (h, a)) (fun _ _ => rfl) ℓ hL br hbr
  set regret := banditOmniExpLoss ctx m q y ℓ br T - ∑ t : Fin T, affLoss ℓ (ℋ h t.1) (y t.1)
  have hT_gt : 4 * C / ε ^ 2 < (T : ℚ) := by
    have hlt : (T₀ : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : T₀ < T)
    linarith
  have hC_le : C * (T : ℚ) ≤ ((ε / 2) * (T : ℚ)) ^ 2 := by
    have h1 : 4 * C < (T : ℚ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hT_gt
    nlinarith
  have hmax_sq : max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) ^ 2 ≤
      ((ε / 2) * (T : ℚ)) ^ 2 := by
    have hrew : (2 * L * (Fintype.card A : ℚ)) ^ 2 *
        (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ) / γ) * (T : ℚ)) = C * (T : ℚ) := by
      dsimp only [C]; ring
    linarith
  have hmax_nn : 0 ≤ max 0 (regret - (2 * L / (m + 1 : ℚ)) * (T : ℚ)) := le_max_left 0 _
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

end BanditMultiCalibration

end LabelEfficientOmniprediction

/-! ## §2 High-Probability `1 - δ` Adaptive-Adversary Contextual Bandit Regret Purely Over `ℚ` -/

section AdaptiveContextualBandit

variable {X : Type*} {k M : ℕ}

/-- Harmonic contextual `EXP3` policy weight vector interacting with a **fully adaptive
context-and-loss adversary** `(adaptCtx, adaptLoss)` whose round-`t` context AND loss vector both
depend arbitrarily on the complete past action history `hist : Fin t → Fin (k + 1)`! -/
def adaptCtxWeights (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ) :
    (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (M + 1) → ℚ
  | 0, _ => fun _ => 1
  | t + 1, hist =>
    let w := adaptCtxWeights η γ pol adaptCtx adaptLoss t (Fin.init hist)
    let x := adaptCtx t (Fin.init hist)
    let p := ctxActionDist pol x w γ
    let a := hist (Fin.last t)
    ctxEXP3Step η pol x p a (adaptLoss t (Fin.init hist) a) w

theorem adaptCtxWeights_succ (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist : Fin (t + 1) → Fin (k + 1)) :
    adaptCtxWeights η γ pol adaptCtx adaptLoss (t + 1) hist =
      ctxEXP3Step η pol (adaptCtx t (Fin.init hist))
        (ctxActionDist pol (adaptCtx t (Fin.init hist))
          (adaptCtxWeights η γ pol adaptCtx adaptLoss t (Fin.init hist)) γ)
        (hist (Fin.last t)) (adaptLoss t (Fin.init hist) (hist (Fin.last t)))
        (adaptCtxWeights η γ pol adaptCtx adaptLoss t (Fin.init hist)) :=
  rfl

/-- Adaptive-adversary contextual bandit play action distribution at round `t` given `hist`. -/
def adaptCtxActionDist (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) : Fin (k + 1) → ℚ :=
  ctxActionDist pol (adaptCtx t hist) (adaptCtxWeights η γ pol adaptCtx adaptLoss t hist) γ

/-- Exact finite-horizon trajectory probability distribution `adaptCtxPathProb` induced by
contextual harmonic `EXP3` interacting with adaptive context-and-loss adversary
`(adaptCtx, adaptLoss)`. -/
def adaptCtxPathProb (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ) :
    (T : ℕ) → (Fin T → Fin (k + 1)) → ℚ
  | 0, _ => 1
  | T + 1, hist =>
    adaptCtxPathProb η γ pol adaptCtx adaptLoss T (Fin.init hist) *
      adaptCtxActionDist η γ pol adaptCtx adaptLoss T (Fin.init hist) (hist (Fin.last T))

theorem adaptCtxPathProb_snoc (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist₀ : Fin T → Fin (k + 1)) (a : Fin (k + 1)) :
    adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) =
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
        adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a := by
  conv_lhs => unfold adaptCtxPathProb
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Realized importance-weighted policy loss estimator at round `t < T` along `hist`. -/
def adaptCtxEstLoss (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    {T : ℕ} (hist : Fin T → Fin (k + 1)) (t : ℕ) (ht : t < T) (π : Fin (M + 1)) : ℚ :=
  let pref := pathPrefix (Nat.le_of_lt ht) hist
  let a := hist ⟨t, ht⟩
  ctxPolicyEstLoss pol (adaptCtx t pref)
    (adaptCtxActionDist η γ pol adaptCtx adaptLoss t pref) a (adaptLoss t pref a) π

/-- Realized pathwise contextual bandit regret of trajectory `hist` against fixed benchmark policy
`πStar : Fin (M + 1)` under adaptive context-and-loss adversary `(adaptCtx, adaptLoss)`. -/
def adaptCtxRealizedRegret (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) (πStar : Fin (M + 1)) : ℚ :=
  (∑ t : Fin T, adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)) -
    ∑ t : Fin T,
      adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist)
        (pol πStar (adaptCtx t.1 (pathPrefix (Nat.le_of_lt t.2) hist)))

theorem adaptCtxWeights_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) (π : Fin (M + 1)) :
    0 < adaptCtxWeights η γ pol adaptCtx adaptLoss t hist π := by
  induction t generalizing π with
  | zero => exact zero_lt_one
  | succ t ih =>
    rw [adaptCtxWeights_succ]
    unfold ctxEXP3Step ctxPolicyEstLoss
    have hp : 0 < ctxActionDist pol (adaptCtx t (Fin.init hist))
        (adaptCtxWeights η γ pol adaptCtx adaptLoss t (Fin.init hist)) γ (hist (Fin.last t)) :=
      ctxActionDist_pos pol _ (ih (Fin.init hist)) hγ0 hγ1.le _
    have hiw : 0 ≤ iwLoss
        (ctxActionDist pol (adaptCtx t (Fin.init hist))
          (adaptCtxWeights η γ pol adaptCtx adaptLoss t (Fin.init hist)) γ)
        (hist (Fin.last t)) (adaptLoss t (Fin.init hist) (hist (Fin.last t)))
        (pol π (adaptCtx t (Fin.init hist))) :=
      iwLoss_nonneg hp (hℓ t (Fin.init hist) _).1 _
    exact div_pos (ih (Fin.init hist) π) (by nlinarith)

theorem adaptCtxActionDist_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) (a : Fin (k + 1)) :
    0 < adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist a :=
  ctxActionDist_pos pol (adaptCtx t hist)
    (adaptCtxWeights_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist) hγ0 hγ1.le a

theorem adaptCtxActionDist_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) :
    ∑ a : Fin (k + 1), adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist a = 1 :=
  (ctxActionDist_bounds pol (adaptCtx t hist)
    (adaptCtxWeights_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist) hγ0.le hγ1.le).2.2

theorem adaptCtxPathProb_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) :
    0 < adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist := by
  induction T with
  | zero => exact zero_lt_one
  | succ T ih =>
    unfold adaptCtxPathProb
    exact mul_pos (ih (Fin.init hist))
      (adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ T (Fin.init hist) _)

theorem adaptCtxPathProb_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1), adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist = 1 := by
  induction T with
  | zero => simp [adaptCtxPathProb]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) =
        adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ := fun hist₀ => by
      simp_rw [adaptCtxPathProb_snoc, ← Finset.mul_sum,
        adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ T hist₀, mul_one]
    simp_rw [hstep]
    exact ih

/-! ### §2.1 Adaptive Contextual Martingale-Difference `L²` Engine -/

theorem adaptCtx_martingale_mean_zero {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {D : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hmean : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1), adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ a * D t hist₀ a = 0)
    (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist * adaptMartSum D T hist = 0 := by
  induction T with
  | zero => simp [adaptMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptMartSum D (T + 1) (Fin.snoc hist₀ a) =
        adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ * adaptMartSum D T hist₀ :=
      fun hist₀ => by
        have hrew : ∀ a : Fin (k + 1),
            adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) *
              adaptMartSum D (T + 1) (Fin.snoc hist₀ a) =
            (adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ * adaptMartSum D T hist₀) *
                adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a +
              adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
                (adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a * D T hist₀ a) :=
          fun a => by rw [adaptCtxPathProb_snoc, adaptMartSum_snoc]; ring
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ T hist₀, hmean T hist₀]
        ring
    simp_rw [hstep]
    exact ih

theorem adaptCtx_martingale_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {D : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hmean : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1), adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ a * D t hist₀ a = 0)
    {σSq : ℚ}
    (hvar : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1),
        adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ a * (D t hist₀ a) ^ 2 ≤ σSq)
    (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist * (adaptMartSum D T hist) ^ 2 ≤
      σSq * (T : ℚ) := by
  induction T with
  | zero => simp [adaptMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            (adaptMartSum D (T + 1) (Fin.snoc hist₀ a)) ^ 2 =
        adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ * (adaptMartSum D T hist₀) ^ 2 +
          adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
            (∑ a : Fin (k + 1),
              adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a * (D T hist₀ a) ^ 2) := by
      intro hist₀
      have hrew : ∀ a : Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            (adaptMartSum D (T + 1) (Fin.snoc hist₀ a)) ^ 2 =
          (adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ * (adaptMartSum D T hist₀) ^ 2) *
              adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a +
            (2 * adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ * adaptMartSum D T hist₀) *
              (adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a * D T hist₀ a) +
            adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
              (adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a * (D T hist₀ a) ^ 2) :=
        fun a => by rw [adaptCtxPathProb_snoc, adaptMartSum_snoc]; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ T hist₀, hmean T hist₀]
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    have hterm2 :
        ∑ hist₀ : Fin T → Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
            (∑ a : Fin (k + 1),
              adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a *
                (D T hist₀ a) ^ 2) ≤ σSq := by
      calc ∑ hist₀ : Fin T → Fin (k + 1),
            adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
              (∑ a : Fin (k + 1),
                adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a * (D T hist₀ a) ^ 2)
          ≤ ∑ hist₀ : Fin T → Fin (k + 1),
              adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ * σSq :=
            Finset.sum_le_sum fun hist₀ _ =>
              mul_le_mul_of_nonneg_left (hvar T hist₀)
                (adaptCtxPathProb_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist₀).le
        _ = σSq := by
            rw [← Finset.sum_mul, adaptCtxPathProb_sum_one hη hγ0 hγ1 pol adaptCtx hℓ T, one_mul]
    push_cast
    linarith

/-! ### §2.2 The Four `|Π|`-Independent Concentration Bounds -/

/-- Round-`t` martingale difference for benchmark policy `πStar` estimation error. -/
def ctxEstErrDiff (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (πStar : Fin (M + 1)) (t : ℕ) (hist₀ : Fin t → Fin (k + 1)) (a : Fin (k + 1)) : ℚ :=
  ctxPolicyEstLoss pol (adaptCtx t hist₀)
      (adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀) a (adaptLoss t hist₀ a) πStar -
    adaptLoss t hist₀ (pol πStar (adaptCtx t hist₀))

/-- Cumulative benchmark-policy estimation error along trajectory `hist`. -/
def ctxEstErr (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (πStar : Fin (M + 1)) (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  adaptMartSum (ctxEstErrDiff η γ pol adaptCtx adaptLoss πStar) T hist

theorem ctxEstErr_eq_sum (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (πStar : Fin (M + 1)) (T : ℕ) (hist : Fin T → Fin (k + 1)) :
    ctxEstErr η γ pol adaptCtx adaptLoss πStar T hist =
      (∑ t : Fin T, adaptCtxEstLoss η γ pol adaptCtx adaptLoss hist t.1 t.2 πStar) -
        ∑ t : Fin T,
          adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist)
            (pol πStar (adaptCtx t.1 (pathPrefix (Nat.le_of_lt t.2) hist))) := by
  unfold ctxEstErr adaptMartSum ctxEstErrDiff adaptCtxEstLoss
  rw [Finset.sum_sub_distrib]

/-- **Exact Martingale Zero-Mean for Adaptive Contextual Comparator Error
(`adaptCtx_estErr_mean_zero`)**: `E[ctxEstErr T hist] = 0`! -/
theorem adaptCtx_estErr_mean_zero {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (πStar : Fin (M + 1)) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist *
        ctxEstErr η γ pol adaptCtx adaptLoss πStar T hist = 0 := by
  apply adaptCtx_martingale_mean_zero hη hγ0 hγ1 pol adaptCtx hℓ
  intro t hist₀
  unfold ctxEstErrDiff
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,
    ctxPolicyEstLoss_unbiased pol (adaptCtx t hist₀)
      (fun a => ne_of_gt (adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀ a))
      (adaptLoss t hist₀) πStar,
    ← Finset.sum_mul, adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ t hist₀,
    one_mul, sub_self]

/-- **`|Π|`-Independent Second Moment Bound for Adaptive Contextual Comparator Error
(`adaptCtx_estErr_second_moment_le`)**:
`E[(ctxEstErr T hist)^2] ≤ ((k + 1) / γ) * T` — completely INDEPENDENT of policy class size
`|Π| = M + 1`! -/
theorem adaptCtx_estErr_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (πStar : Fin (M + 1)) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist *
        (ctxEstErr η γ pol adaptCtx adaptLoss πStar T hist) ^ 2 ≤
      (((k + 1 : ℕ) : ℚ) / γ) * (T : ℚ) := by
  apply adaptCtx_martingale_second_moment_le hη hγ0 hγ1 pol adaptCtx hℓ
  · intro t hist₀
    unfold ctxEstErrDiff
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,
      ctxPolicyEstLoss_unbiased pol (adaptCtx t hist₀)
        (fun a => ne_of_gt (adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀ a))
        (adaptLoss t hist₀) πStar,
      ← Finset.sum_mul, adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ t hist₀,
      one_mul, sub_self]
  · intro t hist₀
    let p := adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀
    let aStar := pol πStar (adaptCtx t hist₀)
    have hp_pos : ∀ a, 0 < p a := adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀
    have hp1 : ∑ a : Fin (k + 1), p a = 1 :=
      adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ t hist₀
    have hμ : ∑ a : Fin (k + 1), p a * iwLoss p a (adaptLoss t hist₀ a) aStar =
        adaptLoss t hist₀ aStar :=
      iwLoss_unbiased (fun a => ne_of_gt (hp_pos a)) (adaptLoss t hist₀) aStar
    have hvar_le :
        ∑ a : Fin (k + 1),
            p a * (ctxEstErrDiff η γ pol adaptCtx adaptLoss πStar t hist₀ a) ^ 2 ≤
          ∑ a : Fin (k + 1), p a * (iwLoss p a (adaptLoss t hist₀ a) aStar) ^ 2 := by
      have h := rat_var_le_second_moment hp1 (fun a => iwLoss p a (adaptLoss t hist₀ a) aStar)
      dsimp only at h
      rw [hμ] at h
      exact h
    have hfloor : γ / ((k + 1 : ℕ) : ℚ) ≤ p aStar :=
      (ctxActionDist_bounds pol (adaptCtx t hist₀)
        (adaptCtxWeights_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀) hγ0.le hγ1.le).1 aStar
    have hinv : 1 / p aStar ≤ ((k + 1 : ℕ) : ℚ) / γ := by
      have hKpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [div_le_div_iff₀ (hp_pos aStar) hγ0]
      have h1 := (div_le_iff₀ hKpos).mp hfloor
      linarith
    exact le_trans hvar_le (le_trans (iwLoss_second_moment_le hp_pos (hℓ t hist₀) aStar) hinv)

theorem adaptCtx_estErr_chebyshev_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (πStar : Fin (M + 1)) (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) =>
          lam ≤ |ctxEstErr η γ pol adaptCtx adaptLoss πStar T hist|),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist ≤
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (γ * lam ^ 2) := by
  have h1 :=
    rat_chebyshev_ineq
      (fun hist => (adaptCtxPathProb_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist).le)
      (ctxEstErr η γ pol adaptCtx adaptLoss πStar T) hlam
  have h2 := adaptCtx_estErr_second_moment_le hη hγ0 hγ1 pol adaptCtx hℓ πStar T
  have h3 := le_trans h1 (div_le_div_of_nonneg_right h2 (sq_nonneg lam))
  have hrew : ((((k + 1 : ℕ) : ℚ) / γ) * (T : ℚ)) / lam ^ 2 =
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (γ * lam ^ 2) := by ring
  linarith

/-- Round-`t` martingale difference for realized vs expected learner loss. -/
def ctxPlayErrDiff (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist₀ : Fin t → Fin (k + 1)) (a : Fin (k + 1)) : ℚ :=
  adaptLoss t hist₀ a -
    ∑ b : Fin (k + 1),
      adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ b * adaptLoss t hist₀ b

/-- Cumulative realized-vs-expected learner loss deviation along `hist`. -/
def ctxPlayErr (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  adaptMartSum (ctxPlayErrDiff η γ pol adaptCtx adaptLoss) T hist

theorem adaptCtx_playErr_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist *
        (ctxPlayErr η γ pol adaptCtx adaptLoss T hist) ^ 2 ≤ (T : ℚ) := by
  have h := adaptCtx_martingale_second_moment_le (σSq := 1) hη hγ0 hγ1 pol adaptCtx hℓ
    (D := ctxPlayErrDiff η γ pol adaptCtx adaptLoss)
    (fun t hist₀ => by
      unfold ctxPlayErrDiff
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ t hist₀, one_mul, sub_self])
    (fun t hist₀ => by
      have hp1 := adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ t hist₀
      have hvar := rat_var_le_second_moment hp1 (adaptLoss t hist₀)
      calc ∑ a : Fin (k + 1),
            adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ a *
              (ctxPlayErrDiff η γ pol adaptCtx adaptLoss t hist₀ a) ^ 2
          ≤ ∑ a : Fin (k + 1),
              adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ a *
                (adaptLoss t hist₀ a) ^ 2 := hvar
        _ ≤ ∑ a : Fin (k + 1),
              adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ a * 1 := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left
                (by nlinarith [(hℓ t hist₀ a).1, (hℓ t hist₀ a).2])
                (adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀ a).le
        _ = 1 := by simp [hp1])
    T
  unfold ctxPlayErr
  linarith

theorem adaptCtx_playErr_chebyshev_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) =>
          lam ≤ |ctxPlayErr η γ pol adaptCtx adaptLoss T hist|),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist ≤ (T : ℚ) / lam ^ 2 :=
  le_trans
    (rat_chebyshev_ineq
      (fun hist => (adaptCtxPathProb_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist).le)
      (ctxPlayErr η γ pol adaptCtx adaptLoss T) hlam)
    (div_le_div_of_nonneg_right
      (adaptCtx_playErr_second_moment_le hη hγ0 hγ1 pol adaptCtx hℓ T) (sq_nonneg lam))

/-- Round-`t` martingale difference for policy-mass-weighted estimated loss:
`ctxQEstErrDiff_t(a) = (∑ b, Q_t(b) * ℓ_t(b)) - Q_t(a) * iwLoss(p_t, a, ℓ_t(a), a)`. -/
def ctxQEstErrDiff (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist₀ : Fin t → Fin (k + 1)) (a : Fin (k + 1)) : ℚ :=
  let Q := policyActionMass pol (adaptCtx t hist₀)
    (adaptCtxWeights η γ pol adaptCtx adaptLoss t hist₀)
  (∑ b : Fin (k + 1), Q b * adaptLoss t hist₀ b) -
    Q a * iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀) a (adaptLoss t hist₀ a) a

/-- Cumulative policy-mass-weighted estimated-loss deviation along `hist`. -/
def ctxQEstErr (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  adaptMartSum (ctxQEstErrDiff η γ pol adaptCtx adaptLoss) T hist

theorem adaptCtx_qEstErr_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist *
        (ctxQEstErr η γ pol adaptCtx adaptLoss T hist) ^ 2 ≤
      (1 / (1 - γ)) * (T : ℚ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hmean_eq : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1),
        adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀ a *
          (policyActionMass pol (adaptCtx t hist₀)
              (adaptCtxWeights η γ pol adaptCtx adaptLoss t hist₀) a *
            iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀) a
              (adaptLoss t hist₀ a) a) =
      ∑ b : Fin (k + 1),
        policyActionMass pol (adaptCtx t hist₀)
          (adaptCtxWeights η γ pol adaptCtx adaptLoss t hist₀) b * adaptLoss t hist₀ b := by
    intro t hist₀
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold iwLoss
    simp only [↓reduceIte]
    have hpne := ne_of_gt (adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀ a)
    field_simp [hpne]
  apply adaptCtx_martingale_second_moment_le hη hγ0 hγ1 pol adaptCtx hℓ
  · intro t hist₀
    unfold ctxQEstErrDiff
    dsimp only
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ t hist₀,
      one_mul, hmean_eq t hist₀, sub_self]
  · intro t hist₀
    let p := adaptCtxActionDist η γ pol adaptCtx adaptLoss t hist₀
    let Q := policyActionMass pol (adaptCtx t hist₀)
      (adaptCtxWeights η γ pol adaptCtx adaptLoss t hist₀)
    let Z : Fin (k + 1) → ℚ := fun a => Q a * iwLoss p a (adaptLoss t hist₀ a) a
    have hp_pos : ∀ a, 0 < p a := adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀
    have hp1 : ∑ a : Fin (k + 1), p a = 1 :=
      adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ t hist₀
    have hw_pos := adaptCtxWeights_pos hη hγ0 hγ1 pol adaptCtx hℓ t hist₀
    have hQ_nn : ∀ a, 0 ≤ Q a := policyActionMass_nonneg pol (adaptCtx t hist₀) hw_pos
    have hQ_sum : ∑ a : Fin (k + 1), Q a = 1 :=
      policyActionMass_sum_one pol (adaptCtx t hist₀) hw_pos
    have hsq_symm : ∀ a : Fin (k + 1),
        (ctxQEstErrDiff η γ pol adaptCtx adaptLoss t hist₀ a) ^ 2 =
          (Z a - ∑ b : Fin (k + 1), p b * Z b) ^ 2 := fun a => by
      unfold ctxQEstErrDiff
      dsimp only
      have hμ : ∑ b : Fin (k + 1), p b * Z b = ∑ b : Fin (k + 1), Q b * adaptLoss t hist₀ b :=
        hmean_eq t hist₀
      rw [hμ]
      ring
    simp_rw [hsq_symm]
    calc ∑ a : Fin (k + 1), p a * (Z a - ∑ b : Fin (k + 1), p b * Z b) ^ 2
        ≤ ∑ a : Fin (k + 1), p a * (Z a) ^ 2 := rat_var_le_second_moment hp1 Z
      _ ≤ ∑ a : Fin (k + 1), Q a * (1 / (1 - γ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          dsimp only [Z]
          unfold iwLoss
          simp only [↓reduceIte]
          have hpne := ne_of_gt (hp_pos a)
          have hqp : (1 - γ) * Q a ≤ p a :=
            (ctxActionDist_bounds pol (adaptCtx t hist₀) hw_pos hγ0.le hγ1.le).2.1 a
          have hq_div_p : Q a / p a ≤ 1 / (1 - γ) := by
            rw [div_le_div_iff₀ (hp_pos a) h1γ]
            linarith
          have hsimp : p a * (Q a * (adaptLoss t hist₀ a / p a)) ^ 2 =
              Q a * ((Q a / p a) * (adaptLoss t hist₀ a) ^ 2) := by
            field_simp [hpne]
          rw [hsimp]
          have hℓ2 : (adaptLoss t hist₀ a) ^ 2 ≤ 1 := by
            nlinarith [(hℓ t hist₀ a).1, (hℓ t hist₀ a).2]
          have hinner : (Q a / p a) * (adaptLoss t hist₀ a) ^ 2 ≤ 1 / (1 - γ) := by
            calc (Q a / p a) * (adaptLoss t hist₀ a) ^ 2
                ≤ (Q a / p a) * 1 :=
                  mul_le_mul_of_nonneg_left hℓ2 (div_nonneg (hQ_nn a) (hp_pos a).le)
              _ = Q a / p a := mul_one _
              _ ≤ 1 / (1 - γ) := hq_div_p
          exact mul_le_mul_of_nonneg_left hinner (hQ_nn a)
      _ = 1 / (1 - γ) := by
          rw [← Finset.sum_mul, hQ_sum, one_mul]

theorem adaptCtx_qEstErr_chebyshev_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) =>
          lam ≤ |ctxQEstErr η γ pol adaptCtx adaptLoss T hist|),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist ≤
      (T : ℚ) / ((1 - γ) * lam ^ 2) := by
  have h1 :=
    rat_chebyshev_ineq
      (fun hist => (adaptCtxPathProb_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist).le)
      (ctxQEstErr η γ pol adaptCtx adaptLoss T) hlam
  have h2 := adaptCtx_qEstErr_second_moment_le hη hγ0 hγ1 pol adaptCtx hℓ T
  have h3 := le_trans h1 (div_le_div_of_nonneg_right h2 (sq_nonneg lam))
  have h1γ : 0 < 1 - γ := by linarith
  have hrew : ((1 / (1 - γ)) * (T : ℚ)) / lam ^ 2 = (T : ℚ) / ((1 - γ) * lam ^ 2) := by
    field_simp [ne_of_gt h1γ, ne_of_gt hlam]
  linarith

/-- Cumulative pathwise contextual potential variance sum
`∑_{t < T} Q_t(a_t) * (iwLoss(p_t, a_t, ℓ_t(a_t), a_t))^2`. -/
def adaptCtxVarSum (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  ∑ t : Fin T,
    let pref := pathPrefix (Nat.le_of_lt t.2) hist
    policyActionMass pol (adaptCtx t.1 pref)
        (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1 pref) (hist t) *
      (iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1 pref)
        (hist t) (adaptLoss t.1 pref (hist t)) (hist t)) ^ 2

theorem adaptCtxVarSum_nonneg {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) :
    0 ≤ adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist := by
  unfold adaptCtxVarSum
  refine Finset.sum_nonneg fun t _ => ?_
  exact mul_nonneg
    (policyActionMass_nonneg pol _
      (adaptCtxWeights_pos hη hγ0 hγ1 pol adaptCtx hℓ t.1 _) (hist t))
    (sq_nonneg _)

/-- **Exact `K`-Variance Cancellation Independent of `|Π|` Against Adaptive Contexts & Losses
(`adaptCtx_varSum_expect_le`)**:
`E[adaptCtxVarSum T hist] ≤ ((k + 1) / (1 - γ)) * T` — completely INDEPENDENT of `|Π| = M + 1`! -/
theorem adaptCtx_varSum_expect_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist *
        adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist ≤
      (((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
  have h1γ : 0 < 1 - γ := by linarith
  induction T with
  | zero => simp [adaptCtxVarSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hsnoc : ∀ (hist₀ : Fin T → Fin (k + 1)) (a : Fin (k + 1)),
        adaptCtxVarSum η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) =
          adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist₀ +
            policyActionMass pol (adaptCtx T hist₀)
                (adaptCtxWeights η γ pol adaptCtx adaptLoss T hist₀) a *
              (iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀) a
                (adaptLoss T hist₀ a) a) ^ 2 := by
      intro hist₀ a
      unfold adaptCtxVarSum
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hpref := pathPrefix_snoc_of_le (Nat.le_of_lt t.2) hist₀ a
        dsimp only
        rw [hpref, Fin.snoc_castSucc]; rfl
      · have hpref : pathPrefix (Nat.le_of_lt (Fin.last T).2) (Fin.snoc hist₀ a) = hist₀ := by
          have h := pathPrefix_snoc_of_le (le_refl T) hist₀ a
          rwa [pathPrefix_refl] at h
        dsimp only
        rw [hpref, Fin.snoc_last]; rfl
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptCtxVarSum η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) ≤
        adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
            adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist₀ +
          adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
            (((k + 1 : ℕ) : ℚ) / (1 - γ)) := by
      intro hist₀
      have hrew : ∀ a : Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptCtxVarSum η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) =
          (adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
              adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist₀) *
              adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a +
            adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
              (adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a *
                (policyActionMass pol (adaptCtx T hist₀)
                    (adaptCtxWeights η γ pol adaptCtx adaptLoss T hist₀) a *
                  (iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀) a
                    (adaptLoss T hist₀ a) a) ^ 2)) :=
        fun a => by rw [adaptCtxPathProb_snoc, hsnoc]; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        adaptCtxActionDist_sum_one hη hγ0 hγ1 pol adaptCtx hℓ T hist₀, mul_one]
      have hK_step :
          ∑ a : Fin (k + 1),
            adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀ a *
              (policyActionMass pol (adaptCtx T hist₀)
                  (adaptCtxWeights η γ pol adaptCtx adaptLoss T hist₀) a *
                (iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀) a
                  (adaptLoss T hist₀ a) a) ^ 2) ≤
          ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
        let p := adaptCtxActionDist η γ pol adaptCtx adaptLoss T hist₀
        let Q := policyActionMass pol (adaptCtx T hist₀)
          (adaptCtxWeights η γ pol adaptCtx adaptLoss T hist₀)
        have hw_pos := adaptCtxWeights_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist₀
        calc ∑ a : Fin (k + 1),
              p a * (Q a * (iwLoss p a (adaptLoss T hist₀ a) a) ^ 2)
            ≤ ∑ _a : Fin (k + 1), (1 : ℚ) / (1 - γ) := by
              refine Finset.sum_le_sum fun a _ => ?_
              unfold iwLoss
              simp only [↓reduceIte]
              have hp_pos := adaptCtxActionDist_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist₀ a
              have hp_ne := ne_of_gt hp_pos
              have hqp : (1 - γ) * Q a ≤ p a :=
                (ctxActionDist_bounds pol (adaptCtx T hist₀) hw_pos hγ0.le hγ1.le).2.1 a
              have hQ_nn : 0 ≤ Q a := policyActionMass_nonneg pol (adaptCtx T hist₀) hw_pos a
              have hq_div_p : Q a / p a ≤ 1 / (1 - γ) := by
                rw [div_le_div_iff₀ hp_pos h1γ]; linarith
              have hsimp : p a * (Q a * (adaptLoss T hist₀ a / p a) ^ 2) =
                  (Q a / p a) * (adaptLoss T hist₀ a) ^ 2 := by
                field_simp [hp_ne]
              rw [hsimp]
              have hℓ2 : (adaptLoss T hist₀ a) ^ 2 ≤ 1 := by
                nlinarith [(hℓ T hist₀ a).1, (hℓ T hist₀ a).2]
              calc (Q a / p a) * (adaptLoss T hist₀ a) ^ 2
                  ≤ (Q a / p a) * 1 :=
                    mul_le_mul_of_nonneg_left hℓ2 (div_nonneg hQ_nn hp_pos.le)
                _ = Q a / p a := mul_one _
                _ ≤ 1 / (1 - γ) := hq_div_p
          _ = ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      linarith [mul_le_mul_of_nonneg_left hK_step
        (adaptCtxPathProb_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist₀).le]
    calc ∑ hist₀ : Fin T → Fin (k + 1), ∑ a : Fin (k + 1),
          adaptCtxPathProb η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptCtxVarSum η γ pol adaptCtx adaptLoss (T + 1) (Fin.snoc hist₀ a)
        ≤ ∑ hist₀ : Fin T → Fin (k + 1),
            (adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
                adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist₀ +
              adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
                (((k + 1 : ℕ) : ℚ) / (1 - γ))) :=
          Finset.sum_le_sum fun hist₀ _ => hstep hist₀
      _ = (∑ hist₀ : Fin T → Fin (k + 1),
            adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist₀ *
              adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist₀) +
          (((k + 1 : ℕ) : ℚ) / (1 - γ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            adaptCtxPathProb_sum_one hη hγ0 hγ1 pol adaptCtx hℓ T, one_mul]
      _ ≤ (((k + 1 : ℕ) : ℚ) / (1 - γ)) * ((T + 1 : ℕ) : ℚ) := by
          push_cast at ih ⊢; linarith

theorem adaptCtx_varSum_markov_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) =>
          lam ≤ adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist),
      adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist ≤
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / ((1 - γ) * lam) := by
  have h1 :=
    rat_markov_ineq
      (fun hist => (adaptCtxPathProb_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist).le)
      (adaptCtxVarSum_nonneg hη hγ0 hγ1 pol adaptCtx hℓ T) hlam
  have h2 := adaptCtx_varSum_expect_le hη hγ0 hγ1 pol adaptCtx hℓ T
  have h3 := le_trans h1 (div_le_div_of_nonneg_right h2 hlam.le)
  have h1γ : 0 < 1 - γ := by linarith
  have hrew : ((((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ)) / lam =
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / ((1 - γ) * lam) := by
    field_simp [ne_of_gt h1γ, ne_of_gt hlam]
  linarith

/-! ### §2.3 Pathwise Contextual Reduction & Flagship `1 - δ` Adaptive Regret Theorem -/

/-- **Pathwise Contextual Potential Bound Against Adaptive Contexts & Losses
(`adaptCtx_pathwise_regret_bound`)**:
Along any fixed trajectory `hist : Fin T → Fin (k + 1)`, freezing the adaptive adversary's realized
contexts and losses into oblivious sequences `(x_hist, ℓ_hist)` identifies `adaptCtxWeights` with
`ctxEXP3Weights`, directly invoking `ContextualBanditLI.ctxEXP3_pathwise_regret_bound`! -/
theorem adaptCtx_pathwise_regret_bound {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : M + 1 ≤ 2 ^ κ) (T : ℕ)
    (hist : Fin T → Fin (k + 1)) (πStar : Fin (M + 1)) :
    (∑ t : Fin T,
        policyActionMass pol (adaptCtx t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
            (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) *
          iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1
              (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) (adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)) (hist t)) -
      (∑ t : Fin T, adaptCtxEstLoss η γ pol adaptCtx adaptLoss hist t.1 t.2 πStar) ≤
      ((κ : ℚ) + 1) / η + η * adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist := by
  let x_hist : ℕ → X := fun t =>
    if ht : t < T then adaptCtx t (pathPrefix (Nat.le_of_lt ht) hist)
    else adaptCtx 0 Fin.elim0
  let ℓ_hist : ℕ → Fin (k + 1) → ℚ := fun t a =>
    if ht : t < T then adaptLoss t (pathPrefix (Nat.le_of_lt ht) hist) a else 0
  have hℓ_hist : ∀ t a, 0 ≤ ℓ_hist t a ∧ ℓ_hist t a ≤ 1 := fun t a => by
    dsimp only [ℓ_hist]
    split_ifs with ht
    · exact hℓ t (pathPrefix (Nat.le_of_lt ht) hist) a
    · exact ⟨le_rfl, zero_le_one⟩
  have hweights_eq : ∀ (r : ℕ) (hr : r ≤ T),
      adaptCtxWeights η γ pol adaptCtx adaptLoss r (pathPrefix hr hist) =
        ctxEXP3Weights η γ pol x_hist ℓ_hist r (pathPrefix hr hist) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hlt : r < T := Nat.lt_of_succ_le hr
      have hle : r ≤ T := Nat.le_of_lt hlt
      have hinit : Fin.init (pathPrefix hr hist) = pathPrefix hle hist := by funext i; rfl
      have hlast : pathPrefix hr hist (Fin.last r) = hist ⟨r, hlt⟩ := rfl
      rw [adaptCtxWeights_succ, ctxEXP3Weights_succ, hinit, hlast, ih hle]
      dsimp only [x_hist, ℓ_hist]
      simp only [hlt, ↓reduceDIte]
  have hdist_eq : ∀ (t : Fin T),
      adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) =
        ctxEXP3ActionDist η γ pol x_hist ℓ_hist t.1 (pathPrefix (Nat.le_of_lt t.2) hist) :=
    fun t => by
      unfold adaptCtxActionDist ctxEXP3ActionDist
      rw [hweights_eq t.1 (Nat.le_of_lt t.2)]
      dsimp only [x_hist]
      simp only [t.2, ↓reduceDIte]
  have hest_eq : ∀ (t : Fin T) (π : Fin (M + 1)),
      adaptCtxEstLoss η γ pol adaptCtx adaptLoss hist t.1 t.2 π =
        ctxEXP3EstLoss η γ pol x_hist ℓ_hist hist t.1 t.2 π := fun t π => by
    unfold adaptCtxEstLoss ctxEXP3EstLoss
    dsimp only
    rw [hdist_eq t]
    dsimp only [x_hist, ℓ_hist]
    simp only [t.2, ↓reduceDIte]
  have hbase := ctxEXP3_pathwise_regret_bound hη hγ0 hγ1 pol x_hist hℓ_hist hcard T hist πStar
  unfold adaptCtxVarSum
  have h1 :
      (∑ t : Fin T,
        policyActionMass pol (adaptCtx t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
            (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) *
          iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1
              (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) (adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)) (hist t)) =
      (∑ t : Fin T,
        policyActionMass pol (x_hist t.1)
            (ctxEXP3Weights η γ pol x_hist ℓ_hist t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) *
          iwLoss (ctxEXP3ActionDist η γ pol x_hist ℓ_hist t.1
              (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) (ℓ_hist t.1 (hist t)) (hist t)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hweights_eq t.1 (Nat.le_of_lt t.2), hdist_eq t]
    dsimp only [x_hist, ℓ_hist]
    simp only [t.2, ↓reduceDIte]
  have h2 :
      (∑ t : Fin T, adaptCtxEstLoss η γ pol adaptCtx adaptLoss hist t.1 t.2 πStar) =
      (∑ t : Fin T, ctxEXP3EstLoss η γ pol x_hist ℓ_hist hist t.1 t.2 πStar) :=
    Finset.sum_congr rfl fun t _ => hest_eq t πStar
  have h3 :
      (∑ t : Fin T,
        let pref := pathPrefix (Nat.le_of_lt t.2) hist
        policyActionMass pol (adaptCtx t.1 pref)
            (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1 pref) (hist t) *
          (iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1 pref)
            (hist t) (adaptLoss t.1 pref (hist t)) (hist t)) ^ 2) =
      (∑ t : Fin T,
        policyActionMass pol (x_hist t.1)
            (ctxEXP3Weights η γ pol x_hist ℓ_hist t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) *
          (iwLoss (ctxEXP3ActionDist η γ pol x_hist ℓ_hist t.1
              (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) (ℓ_hist t.1 (hist t)) (hist t)) ^ 2) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only
    rw [hweights_eq t.1 (Nat.le_of_lt t.2), hdist_eq t]
    dsimp only [x_hist, ℓ_hist]
    simp only [t.2, ↓reduceDIte]
  rw [h1, h2, h3]
  exact hbase

/-- **Deterministic Pathwise Decomposition of Adaptive Contextual Realized Regret**:
For EVERY trajectory `hist` and EVERY benchmark policy `πStar`:
`adaptCtxRealizedRegret ≤ γ * T + (κ + 1) / η + η * adaptCtxVarSum + ctxEstErr + ctxPlayErr +
  ctxQEstErr`! -/
theorem adaptCtx_realized_regret_decomp {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : M + 1 ≤ 2 ^ κ) (T : ℕ)
    (hist : Fin T → Fin (k + 1)) (πStar : Fin (M + 1)) :
    adaptCtxRealizedRegret pol adaptCtx adaptLoss T hist πStar ≤
      γ * (T : ℚ) + ((κ : ℚ) + 1) / η +
        η * adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist +
        ctxEstErr η γ pol adaptCtx adaptLoss πStar T hist +
        ctxPlayErr η γ pol adaptCtx adaptLoss T hist +
        ctxQEstErr η γ pol adaptCtx adaptLoss T hist := by
  have hpath := adaptCtx_pathwise_regret_bound hη hγ0 hγ1 pol adaptCtx hℓ hcard T hist πStar
  have hexplore :
      (∑ t : Fin T,
          ∑ a : Fin (k + 1),
            adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1
                (pathPrefix (Nat.le_of_lt t.2) hist) a *
              adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a) -
        (∑ t : Fin T,
          ∑ a : Fin (k + 1),
            policyActionMass pol (adaptCtx t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
                (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1
                  (pathPrefix (Nat.le_of_lt t.2) hist)) a *
              adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a) ≤
      γ * (T : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    have hγT : γ * (T : ℚ) = ∑ _t : Fin T, γ := by simp [mul_comm]
    rw [hγT]
    refine Finset.sum_le_sum fun t _ => ?_
    let pref := pathPrefix (Nat.le_of_lt t.2) hist
    have hw := adaptCtxWeights_pos hη hγ0 hγ1 pol adaptCtx hℓ t.1 pref
    have hQ_ell_nn : 0 ≤ ∑ a : Fin (k + 1),
        policyActionMass pol (adaptCtx t.1 pref)
            (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1 pref) a *
          adaptLoss t.1 pref a :=
      Finset.sum_nonneg fun a _ =>
        mul_nonneg (policyActionMass_nonneg pol (adaptCtx t.1 pref) hw a) (hℓ t.1 pref a).1
    have hKpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hsplit :
        ∑ a : Fin (k + 1),
          adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1 pref a * adaptLoss t.1 pref a =
        (1 - γ) * (∑ a : Fin (k + 1),
            policyActionMass pol (adaptCtx t.1 pref)
                (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1 pref) a *
              adaptLoss t.1 pref a) +
          (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), adaptLoss t.1 pref a := by
      unfold adaptCtxActionDist ctxActionDist
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_le : ∑ a : Fin (k + 1), adaptLoss t.1 pref a ≤ ((k + 1 : ℕ) : ℚ) := by
      calc ∑ a : Fin (k + 1), adaptLoss t.1 pref a
          ≤ ∑ _a : Fin (k + 1), (1 : ℚ) := Finset.sum_le_sum fun a _ => (hℓ t.1 pref a).2
        _ = ((k + 1 : ℕ) : ℚ) := by simp
    have hterm2 : (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), adaptLoss t.1 pref a ≤ γ := by
      calc (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), adaptLoss t.1 pref a
          ≤ (γ / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg hγ0.le hKpos.le)
        _ = γ := div_mul_cancel₀ γ (ne_of_gt hKpos)
    nlinarith
  have hest := ctxEstErr_eq_sum η γ pol adaptCtx adaptLoss πStar T hist
  have hplay :
      ctxPlayErr η γ pol adaptCtx adaptLoss T hist =
        (∑ t : Fin T, adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)) -
          ∑ t : Fin T,
            ∑ a : Fin (k + 1),
              adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1
                  (pathPrefix (Nat.le_of_lt t.2) hist) a *
                adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a := by
    unfold ctxPlayErr adaptMartSum ctxPlayErrDiff
    rw [Finset.sum_sub_distrib]
  have hqest :
      ctxQEstErr η γ pol adaptCtx adaptLoss T hist =
        (∑ t : Fin T,
          ∑ a : Fin (k + 1),
            policyActionMass pol (adaptCtx t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
                (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1
                  (pathPrefix (Nat.le_of_lt t.2) hist)) a *
              adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a) -
        ∑ t : Fin T,
          policyActionMass pol (adaptCtx t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
              (adaptCtxWeights η γ pol adaptCtx adaptLoss t.1
                (pathPrefix (Nat.le_of_lt t.2) hist)) (hist t) *
            iwLoss (adaptCtxActionDist η γ pol adaptCtx adaptLoss t.1
                (pathPrefix (Nat.le_of_lt t.2) hist))
              (hist t) (adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)) (hist t) := by
    unfold ctxQEstErr adaptMartSum ctxQEstErrDiff
    dsimp only
    rw [Finset.sum_sub_distrib]
  unfold adaptCtxRealizedRegret
  linarith

/-- Parametric high-probability adaptive-adversary contextual bandit regret bound. -/
theorem contextual_adapt_high_prob_regret_general_rat
    {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : M + 1 ≤ 2 ^ κ) (T : ℕ) (πStar : Fin (M + 1))
    {lam₁ lam₂ lam₃ lam₄ : ℚ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) (hlam₄ : 0 < lam₄) :
    let bound : ℚ := γ * (T : ℚ) + ((κ : ℚ) + 1) / η + η * lam₄ + lam₁ + lam₂ + lam₃
    1 - ((((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (γ * lam₁ ^ 2) +
          (T : ℚ) / lam₂ ^ 2 +
          (T : ℚ) / ((1 - γ) * lam₃ ^ 2) +
          (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / ((1 - γ) * lam₄)) ≤
      ∑ hist ∈ Finset.univ.filter
          (fun hist : Fin T → Fin (k + 1) =>
            adaptCtxRealizedRegret pol adaptCtx adaptLoss T hist πStar ≤ bound),
        adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist := by
  intro bound
  let P := adaptCtxPathProb η γ pol adaptCtx adaptLoss T
  have hP_nn : ∀ hist, 0 ≤ P hist :=
    fun hist => (adaptCtxPathProb_pos hη hγ0 hγ1 pol adaptCtx hℓ T hist).le
  have hP1 : ∑ hist : Fin T → Fin (k + 1), P hist = 1 :=
    adaptCtxPathProb_sum_one hη hγ0 hγ1 pol adaptCtx hℓ T
  let B₁ : (Fin T → Fin (k + 1)) → Prop :=
    fun hist => lam₁ ≤ |ctxEstErr η γ pol adaptCtx adaptLoss πStar T hist|
  let B₂ : (Fin T → Fin (k + 1)) → Prop :=
    fun hist => lam₂ ≤ |ctxPlayErr η γ pol adaptCtx adaptLoss T hist|
  let B₃ : (Fin T → Fin (k + 1)) → Prop :=
    fun hist => lam₃ ≤ |ctxQEstErr η γ pol adaptCtx adaptLoss T hist|
  let B₄ : (Fin T → Fin (k + 1)) → Prop :=
    fun hist => lam₄ ≤ adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist
  let G : (Fin T → Fin (k + 1)) → Prop :=
    fun hist => adaptCtxRealizedRegret pol adaptCtx adaptLoss T hist πStar ≤ bound
  have hsub :
      Finset.univ.filter (fun hist => ¬ G hist) ⊆
        Finset.univ.filter (fun hist => (B₁ hist ∨ B₂ hist) ∨ (B₃ hist ∨ B₄ hist)) := by
    intro hist hhist
    have hnotG : ¬ G hist := (Finset.mem_filter.mp hhist).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ hist, ?_⟩
    by_contra hnotB
    push Not at hnotB
    rcases hnotB with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have h1' : ctxEstErr η γ pol adaptCtx adaptLoss πStar T hist < lam₁ :=
      lt_of_le_of_lt (le_abs_self _) (not_le.mp h1)
    have h2' : ctxPlayErr η γ pol adaptCtx adaptLoss T hist < lam₂ :=
      lt_of_le_of_lt (le_abs_self _) (not_le.mp h2)
    have h3' : ctxQEstErr η γ pol adaptCtx adaptLoss T hist < lam₃ :=
      lt_of_le_of_lt (le_abs_self _) (not_le.mp h3)
    have h4' : adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist < lam₄ := not_le.mp h4
    have hη4 : η * adaptCtxVarSum η γ pol adaptCtx adaptLoss T hist ≤ η * lam₄ :=
      mul_le_mul_of_nonneg_left h4'.le hη.le
    have hdecomp := adaptCtx_realized_regret_decomp hη hγ0 hγ1 pol adaptCtx hℓ hcard T hist πStar
    exact hnotG (by dsimp only [G, bound]; linarith)
  have hfail_le :
      ∑ hist ∈ Finset.univ.filter (fun hist => ¬ G hist), P hist ≤
        (∑ hist ∈ Finset.univ.filter B₁, P hist) +
        (∑ hist ∈ Finset.univ.filter B₂, P hist) +
        (∑ hist ∈ Finset.univ.filter B₃, P hist) +
        (∑ hist ∈ Finset.univ.filter B₄, P hist) := by
    have h1 : ∑ hist ∈ Finset.univ.filter (fun hist => ¬ G hist), P hist ≤
        ∑ hist ∈ Finset.univ.filter (fun hist => (B₁ hist ∨ B₂ hist) ∨ (B₃ hist ∨ B₄ hist)),
          P hist :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun hist _ _ => hP_nn hist
    have h2 := rat_union_bound hP_nn (fun hist => B₁ hist ∨ B₂ hist) (fun hist => B₃ hist ∨ B₄ hist)
    have h3 := rat_union_bound hP_nn B₁ B₂
    have h4 := rat_union_bound hP_nn B₃ B₄
    linarith
  have hb1 := adaptCtx_estErr_chebyshev_rat hη hγ0 hγ1 pol adaptCtx hℓ πStar T hlam₁
  have hb2 := adaptCtx_playErr_chebyshev_rat hη hγ0 hγ1 pol adaptCtx hℓ T hlam₂
  have hb3 := adaptCtx_qEstErr_chebyshev_rat hη hγ0 hγ1 pol adaptCtx hℓ T hlam₃
  have hb4 := adaptCtx_varSum_markov_rat hη hγ0 hγ1 pol adaptCtx hℓ T hlam₄
  have hcomp := rat_complement_prob hP1 G
  linarith

/-- **FLAGSHIP `1 - δ` HIGH-PROBABILITY ADAPTIVE-ADVERSARY CONTEXTUAL BANDIT REGRET THEOREM
(`contextual_adapt_high_prob_regret_rat`)**:
Against **ANY genuinely adaptive context-and-loss adversary** `(adaptCtx, adaptLoss)`, for **ANY**
finite policy class `pol : Fin (M + 1) → X → Fin (k + 1)` with `M + 1 ≤ 2 ^ κ`, **ANY** failure
probability `δ > 0`, **ANY** `η > 0`, **ANY** exploration floor `γ ∈ (0, 1)`, **ANY** horizon `T`,
and **ANY** benchmark policy `πStar : Fin (M + 1)`, with probability **at least `1 - δ`** purely
over `ℚ` (ZERO `ℝ`, ZERO `exp`, ZERO `Real.sqrt`!, and every concentration term completely
independent of `|Π| = M + 1`!):
`adaptCtxRealizedRegret pol adaptCtx adaptLoss T hist πStar ≤`
`  γ * T + (κ + 1) / η + η * ((4 * (k + 1) * T + 1) / ((1 - γ) * δ))`
`  + ratCeilSqrt (4 * (k + 1) * T / (γ * δ))`
`  + ratCeilSqrt (4 * T / δ)`
`  + ratCeilSqrt (4 * T / ((1 - γ) * δ))`! -/
theorem contextual_adapt_high_prob_regret_rat
    {η γ δ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    (pol : Fin (M + 1) → X → Fin (k + 1))
    (adaptCtx : (t : ℕ) → (Fin t → Fin (k + 1)) → X)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : M + 1 ≤ 2 ^ κ) (T : ℕ) (πStar : Fin (M + 1)) :
    let lam₁ : ℚ := ratCeilSqrt (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) / (γ * δ))
    let lam₂ : ℚ := ratCeilSqrt (4 * (T : ℚ) / δ)
    let lam₃ : ℚ := ratCeilSqrt (4 * (T : ℚ) / ((1 - γ) * δ))
    let lam₄ : ℚ := (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) + 1) / ((1 - γ) * δ)
    let bound : ℚ := γ * (T : ℚ) + ((κ : ℚ) + 1) / η + η * lam₄ + lam₁ + lam₂ + lam₃
    1 - δ ≤
      ∑ hist ∈ Finset.univ.filter
          (fun hist : Fin T → Fin (k + 1) =>
            adaptCtxRealizedRegret pol adaptCtx adaptLoss T hist πStar ≤ bound),
        adaptCtxPathProb η γ pol adaptCtx adaptLoss T hist := by
  intro lam₁ lam₂ lam₃ lam₄ bound
  have h1γ : 0 < 1 - γ := by linarith
  have hlam₁ : 0 < lam₁ := ratCeilSqrt_pos _
  have hlam₂ : 0 < lam₂ := ratCeilSqrt_pos _
  have hlam₃ : 0 < lam₃ := ratCeilSqrt_pos _
  have hlam₄ : 0 < lam₄ := div_pos (by positivity) (mul_pos h1γ hδ)
  have hgen := contextual_adapt_high_prob_regret_general_rat hη hγ0 hγ1 pol adaptCtx hℓ hcard
    T πStar hlam₁ hlam₂ hlam₃ hlam₄
  have ht₁ : (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (γ * lam₁ ^ 2) ≤ δ / 4 := by
    have hsq : 4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) / (γ * δ) ≤ lam₁ ^ 2 := le_ratCeilSqrt_sq _
    have hmul := (div_le_iff₀ (mul_pos hγ0 hδ)).mp hsq
    rw [div_le_div_iff₀ (mul_pos hγ0 (sq_pos_of_pos hlam₁)) (by norm_num)]
    linarith
  have ht₂ : (T : ℚ) / lam₂ ^ 2 ≤ δ / 4 := by
    have hsq : 4 * (T : ℚ) / δ ≤ lam₂ ^ 2 := le_ratCeilSqrt_sq _
    have hmul := (div_le_iff₀ hδ).mp hsq
    rw [div_le_div_iff₀ (sq_pos_of_pos hlam₂) (by norm_num)]
    linarith
  have ht₃ : (T : ℚ) / ((1 - γ) * lam₃ ^ 2) ≤ δ / 4 := by
    have hsq : 4 * (T : ℚ) / ((1 - γ) * δ) ≤ lam₃ ^ 2 := le_ratCeilSqrt_sq _
    have hmul := (div_le_iff₀ (mul_pos h1γ hδ)).mp hsq
    rw [div_le_div_iff₀ (mul_pos h1γ (sq_pos_of_pos hlam₃)) (by norm_num)]
    linarith
  have ht₄ : (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / ((1 - γ) * lam₄) ≤ δ / 4 := by
    rw [div_le_div_iff₀ (mul_pos h1γ hlam₄) (by norm_num)]
    have hcancel : (1 - γ) * lam₄ * δ = (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) + 1) := by
      dsimp only [lam₄]
      field_simp [ne_of_gt h1γ, ne_of_gt hδ]
    linarith
  linarith

end AdaptiveContextualBandit

/-! ## §3 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- Concrete 0-1 classification loss on `Bool`: `0` on match, `1` on mismatch. -/
def benchZeroOneLoss (a y : Bool) : ℚ :=
  if a = y then 0 else 1

/-- Bayes best-response rule for 0-1 loss: predict `true` iff `p ≥ 1 / 2`. -/
def benchZeroOneBR (p : ℚ) : Bool :=
  decide (1 / 2 ≤ p)

/-- Alternating parity hypothesis `h t = (t % 2 = 1)`. -/
def benchParityHyp (t : ℕ) : Bool :=
  decide (t % 2 = 1)

/-- **Kernel-Verified Label-Efficient Bandit Omniprediction Benchmark
(`bench_bandit_omniprediction`)**:
Concrete `m = 1` (3-grid-point tent partition of unity `{0, 1/2, 1}`), query rate `γ = 1 / 4`,
horizon `T = 4`, 0-1 classification loss (`L = 1`), and parity hypothesis `benchParityHyp`,
verifying directly in Lean's kernel:
1. Exact tent partition values at `p = 1 / 4` (`1/2, 1/2, 0`) and `∑ tentWeight = 1`,
2. Exact Bayes optimality of `benchZeroOneBR` across all 3 grid points `{0, 1/2, 1}`,
3. `banditMultiCal_expected_err_bound_rat`: `(E_z[...])^2 ≤ (2 + 2 * 3 / (1/4)) * 4 = 104`,
4. Explicit label-efficient omniprediction bound `expectedRegret ≤ 48`! -/
theorem bench_bandit_omniprediction :
    let γ : ℚ := 1 / 4
    let q : ℕ → ℚ := fun _ => γ
    let y : ℕ → ℚ := fun t => if t % 2 = 0 then 1 / 4 else 3 / 4
    let ctx : Bool → ℕ → ℚ := fun a t => hypIndicator benchParityHyp a t
    tentWeight 1 0 (1 / 4) = 1 / 2 ∧
    tentWeight 1 1 (1 / 4) = 1 / 2 ∧
    tentWeight 1 2 (1 / 4) = 0 ∧
    (∑ k : Fin 3, tentWeight 1 k (1 / 4) = 1) ∧
    (∀ k : Fin 3, IsBayesAct benchZeroOneLoss (gridPt 1 k) (benchZeroOneBR (gridPt 1 k))) ∧
    ((∑ z : Fin 4 → Bool, queryPathProb q 4 z *
        ∑ t : Fin 4,
          let p := banditMultiCalForecast ctx 1 q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
          ctx true t.1 * tentWeight 1 1 p * (y t.1 - p)) ^ 2 ≤ 104) ∧
    (banditOmniExpLoss ctx 1 q y benchZeroOneLoss benchZeroOneBR 4 -
        ∑ t : Fin 4, affLoss benchZeroOneLoss (benchParityHyp t.1) (y t.1) ≤ 48) := by
  intro γ q y ctx
  have ht0 : tentWeight 1 0 (1 / 4) = 1 / 2 := by
    unfold tentWeight gridPt; norm_num
  have ht1 : tentWeight 1 1 (1 / 4) = 1 / 2 := by
    unfold tentWeight gridPt; norm_num
  have ht2 : tentWeight 1 2 (1 / 4) = 0 := by
    unfold tentWeight gridPt; norm_num
  have htsum : ∑ k : Fin 3, tentWeight 1 k (1 / 4) = 1 :=
    tentWeight_sum_one 1 (by norm_num) (by norm_num)
  have hbr : ∀ k : Fin 3, IsBayesAct benchZeroOneLoss (gridPt 1 k) (benchZeroOneBR (gridPt 1 k)) :=
    fun k a => by
      fin_cases k <;> cases a <;>
        norm_num [affLoss, benchZeroOneLoss, benchZeroOneBR, gridPt]
  have hctx : ∀ i t, 0 ≤ ctx i t ∧ ctx i t ≤ 1 := fun i t => hypIndicator_bounds benchParityHyp i t
  have hq : ∀ t, γ ≤ q t ∧ q t ≤ 1 := fun _ => by dsimp [q, γ]; norm_num
  have hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1 := fun t => by
    dsimp [y]; split_ifs <;> norm_num
  have herr :
      (∑ z : Fin 4 → Bool, queryPathProb q 4 z *
          ∑ t : Fin 4,
            let p := banditMultiCalForecast ctx 1 q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
            ctx true t.1 * tentWeight 1 1 p * (y t.1 - p)) ^ 2 ≤ 104 := by
    have h := banditMultiCal_expected_err_bound_rat hctx 1 (γ := γ) (by norm_num) hq hy 4 true 1
    have hnum : (2 + (Fintype.card Bool : ℚ) * ((1 + 2 : ℕ) : ℚ) / γ) * (4 : ℚ) = 104 := by
      dsimp [γ]; norm_num
    linarith
  have hL : ∀ a b, 0 ≤ benchZeroOneLoss a b ∧ benchZeroOneLoss a b ≤ 1 := fun a b => by
    cases a <;> cases b <;> norm_num [benchZeroOneLoss]
  have homni :
      banditOmniExpLoss ctx 1 q y benchZeroOneLoss benchZeroOneBR 4 -
        ∑ t : Fin 4, affLoss benchZeroOneLoss (benchParityHyp t.1) (y t.1) ≤ 48 := by
    have h := banditMultiCal_is_online_omnipredictor_rat hctx 1 (γ := γ) (by norm_num) hq hy 4
      benchParityHyp id (fun _ _ => rfl) benchZeroOneLoss (L := 1) hL benchZeroOneBR hbr
    have hsqrt :
        ratCeilSqrt (((1 + 2 : ℕ) : ℚ) * (2 + (Fintype.card Bool : ℚ) / γ) * ((4 : ℕ) : ℚ)) =
          11 := by
      have heq :
          (((1 + 2 : ℕ) : ℚ) * (2 + (Fintype.card Bool : ℚ) / γ) * ((4 : ℕ) : ℚ)) = 120 := by
        dsimp [γ]; norm_num
      rw [heq]
      unfold ratCeilSqrt
      have hceil : ⌈(120 : ℚ)⌉₊ = 120 := by norm_num
      have hsq120 : Nat.sqrt 120 = 10 := by
        have hlt : Nat.sqrt 120 < 11 := Nat.sqrt_lt.mpr (by norm_num)
        have hge : 10 ≤ Nat.sqrt 120 := Nat.le_sqrt.mpr (by norm_num)
        omega
      rw [hceil, hsq120]
      norm_num
    rw [hsqrt] at h
    have hnum : (2 * (1 : ℚ) / ((1 : ℕ) + 1 : ℚ)) * ((4 : ℕ) : ℚ) +
        2 * (1 : ℚ) * (Fintype.card Bool : ℚ) * 11 = 48 := by
      norm_num
    linarith
  exact ⟨ht0, ht1, ht2, htsum, hbr, herr, homni⟩

/-- Concrete 2-round **genuinely adaptive context adversary** on `Bool`:
* Round `0`: context `true`.
* Round `1`: context depends on the round-0 played action `hist 0` (`decide (hist 0 = 0)`). -/
def benchAdaptCtx : (t : ℕ) → (Fin t → Fin 2) → Bool
  | 0, _ => true
  | 1, hist => decide (hist 0 = 0)
  | _ + 2, _ => false

/-- Concrete 2-round **genuinely adaptive loss adversary** on `Fin 2`:
* Round `0`: arm `0` has loss `1 / 2`, arm `1` has loss `1`.
* Round `1`: punishes whichever arm was played in round `0` with loss `1` and rewards the other
  with `0`. -/
def benchAdaptCtxLoss : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℚ
  | 0, _, a => if a = 0 then 1 / 2 else 1
  | 1, hist, a => if a = hist 0 then 1 else 0
  | _ + 2, _, _ => 0

theorem benchAdaptCtxLoss_bounds (t : ℕ) (hist : Fin t → Fin 2) (a : Fin 2) :
    0 ≤ benchAdaptCtxLoss t hist a ∧ benchAdaptCtxLoss t hist a ≤ 1 := by
  cases t with
  | zero => fin_cases a <;> norm_num [benchAdaptCtxLoss]
  | succ t =>
    cases t with
    | zero => dsimp [benchAdaptCtxLoss]; split_ifs <;> norm_num
    | succ _ => simp [benchAdaptCtxLoss]

/-- **Kernel-Verified Adaptive Contextual Bandit Martingale Benchmark
(`bench_contextual_adapt_martingale`)**:
Verifies in Lean's kernel for the 2-round genuinely adaptive context-and-loss adversary
`(benchAdaptCtx, benchAdaptCtxLoss)` over `Bool` contexts, `Fin 2` actions, and all `Fin 4`
boolean policies (`benchPolicies`, with `η = 1 / 2`, `γ = 1 / 4`, comparator policy `π* = 2`):
1. Genuine context adaptivity: `benchAdaptCtx 1 (fun _ => 0) ≠ benchAdaptCtx 1 (fun _ => 1)`,
2. Genuine loss adaptivity: `benchAdaptCtxLoss 1 (fun _ => 0) 0 ≠`
   `benchAdaptCtxLoss 1 (fun _ => 1) 0`,
3. Exact trajectory probability normalization `∑ hist, adaptCtxPathProb ... 2 hist = 1`,
4. Exact martingale zero mean `E[ctxEstErr] = 0`,
5. `|Π|`-independent comparator `L²` bound `E[ctxEstErr^2] ≤ (2 / γ) * 2 = 16`,
6. `|Π|`-independent variance cancellation `E[adaptCtxVarSum] ≤ (2 / (1 - γ)) * 2 = 16 / 3`, AND
7. Concrete Chebyshev tail bound `P(|ctxEstErr| ≥ 8) ≤ 1 / 4`! -/
theorem bench_contextual_adapt_martingale :
    let γ : ℚ := 1 / 4
    let η : ℚ := 1 / 2
    benchAdaptCtx 1 (fun _ => 0) ≠ benchAdaptCtx 1 (fun _ => 1) ∧
    benchAdaptCtxLoss 1 (fun _ => 0) 0 ≠ benchAdaptCtxLoss 1 (fun _ => 1) 0 ∧
    (∑ hist : Fin 2 → Fin 2,
      adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist = 1) ∧
    (∑ hist : Fin 2 → Fin 2,
      adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist *
        ctxEstErr η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 2 hist = 0) ∧
    (∑ hist : Fin 2 → Fin 2,
      adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist *
        (ctxEstErr η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 2 hist) ^ 2 ≤
      (2 / γ) * 2) ∧
    (∑ hist : Fin 2 → Fin 2,
      adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist *
        adaptCtxVarSum η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist ≤
      (2 / (1 - γ)) * 2) ∧
    (∑ hist ∈ Finset.univ.filter
        (fun hist : Fin 2 → Fin 2 =>
          (8 : ℚ) ≤ |ctxEstErr η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 2 hist|),
      adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist ≤ 1 / 4) := by
  intro γ η
  have hadaptCtx : benchAdaptCtx 1 (fun _ => 0) ≠ benchAdaptCtx 1 (fun _ => 1) := by
    decide
  have hadaptLoss : benchAdaptCtxLoss 1 (fun _ => 0) 0 ≠ benchAdaptCtxLoss 1 (fun _ => 1) 0 := by
    have h01 : ((0 : Fin 2) ≠ (1 : Fin 2)) := by decide
    simp [benchAdaptCtxLoss, h01]
  have hsum1 := adaptCtxPathProb_sum_one (k := 1) (M := 3) (η := η) (γ := γ)
    (by norm_num) (by norm_num) (by norm_num)
    benchPolicies benchAdaptCtx benchAdaptCtxLoss_bounds 2
  have hmean := adaptCtx_estErr_mean_zero (k := 1) (M := 3) (η := η) (γ := γ)
    (by norm_num) (by norm_num) (by norm_num)
    benchPolicies benchAdaptCtx benchAdaptCtxLoss_bounds 2 2
  have hvar :
      ∑ hist : Fin 2 → Fin 2,
        adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist *
          (ctxEstErr η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 2 hist) ^ 2 ≤
        (2 / γ) * 2 := by
    have h := adaptCtx_estErr_second_moment_le (k := 1) (M := 3) (η := η) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num)
      benchPolicies benchAdaptCtx benchAdaptCtxLoss_bounds 2 2
    simpa using h
  have hvarSum :
      ∑ hist : Fin 2 → Fin 2,
        adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist *
          adaptCtxVarSum η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist ≤
        (2 / (1 - γ)) * 2 := by
    have h := adaptCtx_varSum_expect_le (k := 1) (M := 3) (η := η) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num)
      benchPolicies benchAdaptCtx benchAdaptCtxLoss_bounds 2
    simpa using h
  have hcheb :
      ∑ hist ∈ Finset.univ.filter
          (fun hist : Fin 2 → Fin 2 =>
            (8 : ℚ) ≤ |ctxEstErr η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 2 hist|),
        adaptCtxPathProb η γ benchPolicies benchAdaptCtx benchAdaptCtxLoss 2 hist ≤ 1 / 4 := by
    have h := adaptCtx_estErr_chebyshev_rat (k := 1) (M := 3) (η := η) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num)
      benchPolicies benchAdaptCtx benchAdaptCtxLoss_bounds 2 2 (lam := 8) (by norm_num)
    have hnum : (((1 + 1 : ℕ) : ℚ) * (2 : ℚ)) / (γ * (8 : ℚ) ^ 2) = 1 / 4 := by
      dsimp [γ]; norm_num
    linarith
  exact ⟨hadaptCtx, hadaptLoss, hsum1, hmean, hvar, hvarSum, hcheb⟩

end Benchmarks

end Rati.LogicalInduction.BanditOmniprediction
