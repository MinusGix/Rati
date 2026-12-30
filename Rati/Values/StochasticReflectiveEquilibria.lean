/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.ReflectiveExtrapolation
import Rati.LogicalInduction.ReflectiveOracle

/-!
# Stochastic Binary-Feedback Cone Recovery, Nonlinear Cone-Valued Vector Performative Dynamics &
# Reflective-Oracle Equilibria with Incomplete and Agent-Relative Value Cones

Extends `Rati.Values.ReflectiveExtrapolation` along three deeper Track-A axes — 100% `ℝ`-free
over arbitrary linearly ordered fields `R` and exact rationals `ℚ`:

## Core Results

1. **§1 Interval/Cone Distance Geometry & Stochastic `1 - δ` High-Probability Online Binary-Feedback
   Cone `L1` Recovery (`R` / `ℚ`):**
   * `distToInterval lo hi x := max 0 (max (lo - x) (x - hi))`: general ordered-field distance to
     an unresolved value interval/cone `[lo, hi]`, with exact `0`-characterization, diagonal
     reduction `distToInterval v v x = |x - v|`, and `1`-Lipschitz / triangle inequalities.
   * **`tent_l1_cal_implies_cone_l1_recovery`**: master algebraic bridge converting tent-kernel `L1`
     calibration into finite-time `L1` distance to ANY unresolved value cone `[v_lo, v_hi]` under
     ANY non-sycophantic coupling `α < 1` (covering BOTH suggestible `0 ≤ α < 1` AND contrarian
     `α < 0`!) and arbitrary discontinuous shocks `≤ δ_s` — without requiring a sharp `v_true`!
   * **`online_det_cone_l1_recovery`**: deterministic multi-group online `L1` cone recovery for
     `perfMultiCalForecast`, strictly generalizing sharp-truth recovery.
   * **`online_stoch_high_prob_cone_l1_recovery`**: flagship `ℚ`-exact stochastic `1 - δ`
     high-probability theorem (directly invoking `perfStochGoodTraj_prob_ge`,
     `perfStochGoodTraj_group_l1_bounds`, and `performative_stoch_omniprediction_high_prob_rat`) —
     from **pure noisy binary Bernoulli feedback `b_t ∈ Bool`** (zero union-bound blowup in `m` or
     `|ι|`!), `perfStochForecast` simultaneously achieves finite-time `L1` convergence into EVERY
     subgroup's unresolved value cone `[v_lo i, v_hi i]` AND omniprediction regret bounds across
     all `[0, L]`-bounded losses!
   * **`online_stoch_sharp_l1_recovery_cor`**: sharp-truth specialization (`v_lo = v_hi = v_true`)
     from pure binary feedback.

2. **§2 Nonlinear & Cone-Valued Multi-Claim Vector Performative Dynamics, Constructive Existence &
   Finite-Time Picard Rates (`R` / `ℚ`):**
   * **`multiClaim_cone_leontief_drift_bound`** & **`multiClaim_cone_causal_insulation`**:
     generalizes Leontief multi-claim drift from sharp vectors to **unresolved multi-issue value
     cones `[v_lo i, v_hi i]`** under arbitrary nonlinear/switching spillover maps `Y`: every
     `ε`-equilibrium stays within `∑ j, resolventCoeff Λ hΛ i j * (ε j + δ j)` of issue `i`'s cone,
     and causally insulated issues land **identically inside `[v_lo i, v_hi i]`**!
   * **`multiClaim_performative_eq_exists_rat`** &
     **`multiClaim_cone_exists_and_lands_near_cone_rat`**: constructive `ℚ`-exact existence of
     multi-claim vector `ε`-performative equilibria in `[0, 1]^I` for ANY `L`-Lipschitz map `Y`
     (directly invoking `ReflectiveOracle.approx_reflective_oracle_rat` via Sperner — zero
     contraction needed for existence!), composed with the Leontief cone-distance guarantee.
   * **`contractive_vector_performative_uniqueness_and_picard`**: for globally `Λ`-contractive
     nonlinear vector performative maps over ANY ordered field `R`, proves exact Leontief
     separation between any two `ε₁`/`ε₂`-equilibria (uniqueness at `0`) AND explicit `ℝ`-free
     geometric `lam ^ T` finite-time Picard iteration bounds!

3. **§3 Reflective-Oracle Equilibria with Incomplete & Agent-Relative Value Cones (`ℚ` / `R`):**
   * **`interdep_approx_nash_exists_rat`**: constructive `ℚ`-exact `ε`-Nash equilibrium existence
     for ANY finite `I`-agent game with strictly row-contractive empathy/spite interdependence
     matrix `W` (directly invoking `ReflectiveOracle.approx_nash_nplayer_rat` + `interdepSolve`).
   * **`cautiousCone_approx_nash_exists_rat`**: constructive `ℚ`-exact mixed cautious `ε`-Nash
     equilibrium existence for ANY `NPlayerConeGame n ℚ`.
   * **`oracleProg_multiAgent_reflective_eq_exists_rat`**: constructive `ℚ`-exact `ε`-reflective
     oracle existence for ANY finite system of mutually self-referential `OracleProg` agents
     (directly invoking `OracleProg.eval_lip` + `approx_reflective_oracle_rat`).
   * **`reflective_fairbot_pd_four_regime_phase_diagram`**: exact four-regime phase diagram uniting
     `AgentRelativeCones` and `ReflectiveOracle` (`reflFairBotArena_coop_fixed`) on symmetric
     Prisoner's Dilemma with empathy/spite `w`: contractive spite (`-1 < w < 0`, shrinks mutual
     cooperation & amplifies betrayal above `T = 3`), weak empathy (`0 ≤ w < 1/3`, defection still
     dominant in raw play so FairBot reflective oracle strictly unlocks `(C, C)`), strong empathy
     (`1/3 < w < 1`, dissolves PD so `(C, C)` is strictly dominant even without an oracle), and
     over-altruism resonance (`1 < w`, inverts `(C, C)` strictly below `(D, D)`!).
-/

namespace Rati.Values

open scoped BigOperators
open Rati.Learning Rati.Math Rati.Bargaining Rati.Irrationality
open Rati.LogicalInduction Rati.LogicalInduction.Imprecise
open Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
open Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.ContextualBanditLI
open Rati.LogicalInduction.BanditOmniprediction
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction

/-! ## §1. Interval/Cone Distance Geometry & Stochastic `1 - δ` Online Binary Cone Recovery -/

section IntervalDistanceGeometry

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Distance from a scalar judgment `x` to an unresolved value interval/cone `[lo, hi]`:
`0` inside `[lo, hi]`, `lo - x` below `lo`, and `x - hi` above `hi`. -/
def distToInterval (lo hi x : R) : R :=
  max 0 (max (lo - x) (x - hi))

omit [IsStrictOrderedRing R] in
theorem distToInterval_nonneg (lo hi x : R) : 0 ≤ distToInterval lo hi x :=
  le_max_left 0 _

theorem distToInterval_eq_zero_iff {lo hi x : R} :
    distToInterval lo hi x = 0 ↔ lo ≤ x ∧ x ≤ hi := by
  unfold distToInterval
  constructor
  · intro h
    have hle : max (lo - x) (x - hi) ≤ 0 := by
      have := le_max_right (0 : R) (max (lo - x) (x - hi))
      linarith
    have h1 := le_trans (le_max_left (lo - x) (x - hi)) hle
    have h2 := le_trans (le_max_right (lo - x) (x - hi)) hle
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact max_eq_left (max_le (by linarith) (by linarith))

theorem distToInterval_self (v x : R) : distToInterval v v x = |x - v| := by
  unfold distToInterval
  have hmax : max (v - x) (x - v) = |x - v| := by
    rw [max_comm, abs_eq_max_neg, neg_sub]
  rw [hmax, max_eq_right (abs_nonneg (x - v))]

/-- `distToInterval lo hi` is `1`-Lipschitz: `|d(x) - d(y)| ≤ |x - y|`. -/
theorem distToInterval_lip (lo hi x y : R) :
    |distToInterval lo hi x - distToInterval lo hi y| ≤ |x - y| := by
  have hmono : ∀ a b : R, distToInterval lo hi a ≤ distToInterval lo hi b + |a - b| := by
    intro a b
    unfold distToInterval
    have h1 : lo - a ≤ max (lo - b) (b - hi) + |a - b| := by
      have := le_max_left (lo - b) (b - hi)
      have := neg_abs_le (a - b)
      linarith
    have h2 : a - hi ≤ max (lo - b) (b - hi) + |a - b| := by
      have := le_max_right (lo - b) (b - hi)
      have := le_abs_self (a - b)
      linarith
    have hm : max (lo - a) (a - hi) ≤ max (lo - b) (b - hi) + |a - b| := max_le h1 h2
    refine max_le ?_ ?_
    · linarith [le_max_left (0 : R) (max (lo - b) (b - hi)), abs_nonneg (a - b)]
    · linarith [le_max_right (0 : R) (max (lo - b) (b - hi)), hm]
  rw [abs_le]
  constructor
  · have h := hmono y x
    rw [abs_sub_comm] at h
    linarith
  · linarith [hmono x y]

theorem distToInterval_triangle_sub (lo hi x y : R) :
    distToInterval lo hi x ≤ |x - y| + distToInterval lo hi y := by
  linarith [(abs_le.mp (distToInterval_lip lo hi x y)).2]

end IntervalDistanceGeometry

section StochasticOnlineConeRecovery

/-- **Master Pathwise Cone-`L1` Recovery Lemma from Tent-Kernel Calibration (`ℚ`-exact)**:
Given ANY finite-horizon nonnegative group weights `w_g : Fin T → ℚ`, unit forecasts
`p : Fin T → ℚ` (`0 ≤ p t ≤ 1`), and outcomes `y : Fin T → ℚ` anchored to an unresolved value
cone `[v_lo, v_hi]` (`v_lo ≤ v_hi`) with ANY non-sycophantic coupling `α < 1` (covering BOTH
suggestible `0 ≤ α < 1` AND contrarian `α < 0`!) and arbitrary shocks `≤ δ_s`:
`∀ t, (1 - α) * v_lo + α * p t - δ_s ≤ y t ∧ y t ≤ (1 - α) * v_hi + α * p t + δ_s`,
the weighted `L1` distance to the cone `[v_lo, v_hi]` is bounded directly by the tent-kernel `L1`
calibration error:
`(1 - α) * ∑ t, w_g t * distToInterval v_lo v_hi (p t) ≤`
`  (∑ k, |∑ t, w_g t * tentWeight m k (p t) * (y t - p t)|)`
`  + (2 * (1 - α) / (m + 1) + δ_s) * ∑ t, w_g t`! -/
theorem tent_l1_cal_implies_cone_l1_recovery (m T : ℕ)
    (w_g p y : Fin T → ℚ)
    (hw_nn : ∀ t, 0 ≤ w_g t)
    (hp_unit : ∀ t, 0 ≤ p t ∧ p t ≤ 1)
    {v_lo v_hi α δ_s : ℚ} (hv : v_lo ≤ v_hi) (hα : α < 1) (hδ_s : 0 ≤ δ_s)
    (hcone : ∀ t : Fin T,
      (1 - α) * v_lo + α * p t - δ_s ≤ y t ∧ y t ≤ (1 - α) * v_hi + α * p t + δ_s) :
    let W_sum : ℚ := ∑ t : Fin T, w_g t
    (1 - α) * (∑ t : Fin T, w_g t * distToInterval v_lo v_hi (p t)) ≤
      (∑ k : Fin (m + 2), |∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)|) +
        (2 * (1 - α) / (m + 1 : ℚ) + δ_s) * W_sum := by
  intro W_sum
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  -- Step 1: Per-bin bound on `(1 - α) * dist(gridPt m k) * ∑ t, w_g t * tentWeight m k (p t)`
  have hbin : ∀ k : Fin (m + 2),
      (1 - α) * (∑ t : Fin T, w_g t * tentWeight m k (p t) *
          distToInterval v_lo v_hi (gridPt m k)) ≤
        |∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)| +
        ((1 - α) / (m + 1 : ℚ) + δ_s) * (∑ t : Fin T, w_g t * tentWeight m k (p t)) := by
    intro k
    let g_k := gridPt m k
    have hsum_nn : 0 ≤ ∑ t : Fin T, w_g t * tentWeight m k (p t) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hw_nn t) (tentWeight_nonneg m k (p t))
    have herr_grid :
        ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|) ≤
        ((1 - α) / (m + 1 : ℚ)) * (∑ t : Fin T, w_g t * tentWeight m k (p t)) := by
      calc ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|)
          ≤ ∑ t : Fin T, ((1 - α) / (m + 1 : ℚ)) * (w_g t * tentWeight m k (p t)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hw := tentWeight_mul_abs_sub_gridPt_le m k (p t)
            have hmul := mul_le_mul_of_nonneg_left hw (mul_nonneg (hw_nn t) h1α.le)
            linarith [show w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|) =
                w_g t * (1 - α) * (tentWeight m k (p t) * |p t - g_k|) by ring,
              show w_g t * (1 - α) * (tentWeight m k (p t) / (m + 1 : ℚ)) =
                ((1 - α) / (m + 1 : ℚ)) * (w_g t * tentWeight m k (p t)) by ring]
        _ = ((1 - α) / (m + 1 : ℚ)) * (∑ t : Fin T, w_g t * tentWeight m k (p t)) :=
            (Finset.mul_sum ..).symm
    by_cases hhi : v_hi < g_k
    · -- Bin strictly above `v_hi`: `dist(g_k) = g_k - v_hi > 0`, and `y t - p t` pushes downward
      have hd : distToInterval v_lo v_hi g_k = g_k - v_hi := by
        unfold distToInterval
        have h1 : v_lo - g_k ≤ g_k - v_hi := by linarith
        rw [max_eq_right h1, max_eq_right (by linarith)]
      have hpt : ∀ t : Fin T,
          w_g t * tentWeight m k (p t) * ((1 - α) * (g_k - v_hi)) ≤
          -(w_g t * tentWeight m k (p t) * (y t - p t)) +
          w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|) +
          δ_s * (w_g t * tentWeight m k (p t)) := fun t => by
        have hwt_nn : 0 ≤ w_g t * tentWeight m k (p t) :=
          mul_nonneg (hw_nn t) (tentWeight_nonneg m k (p t))
        have hup := (hcone t).2
        have hpg : g_k - p t ≤ |p t - g_k| := by
          have := neg_abs_le (p t - g_k); linarith
        have hineq : (1 - α) * (g_k - v_hi) ≤ -(y t - p t) + (1 - α) * |p t - g_k| + δ_s := by
          have h1 : (1 - α) * (g_k - p t) ≤ (1 - α) * |p t - g_k| :=
            mul_le_mul_of_nonneg_left hpg h1α.le
          linarith
        have hmul := mul_le_mul_of_nonneg_left hineq hwt_nn
        linarith
      have hsum_le :
          ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * (g_k - v_hi)) ≤
          -(∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)) +
          (∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|)) +
          δ_s * (∑ t : Fin T, w_g t * tentWeight m k (p t)) := by
        calc ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * (g_k - v_hi))
            ≤ ∑ t : Fin T,
                (-(w_g t * tentWeight m k (p t) * (y t - p t)) +
                 w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|) +
                 δ_s * (w_g t * tentWeight m k (p t))) := Finset.sum_le_sum fun t _ => hpt t
          _ = (∑ t : Fin T, -(w_g t * tentWeight m k (p t) * (y t - p t))) +
              (∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|)) +
              ∑ t : Fin T, δ_s * (w_g t * tentWeight m k (p t)) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = _ := by rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hlhs_eq :
          (1 - α) * (∑ t : Fin T, w_g t * tentWeight m k (p t) *
            distToInterval v_lo v_hi g_k) =
          ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * (g_k - v_hi)) := by
        rw [hd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have habs : -(∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)) ≤
          |∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)| :=
        neg_le_abs _
      have hring : ((1 - α) / (m + 1 : ℚ)) * (∑ t : Fin T, w_g t * tentWeight m k (p t)) +
          δ_s * (∑ t : Fin T, w_g t * tentWeight m k (p t)) =
          ((1 - α) / (m + 1 : ℚ) + δ_s) * (∑ t : Fin T, w_g t * tentWeight m k (p t)) := by ring
      change (1 - α) * (∑ t : Fin T, w_g t * tentWeight m k (p t) *
          distToInterval v_lo v_hi g_k) ≤ _
      linarith [hlhs_eq, hsum_le, habs, herr_grid, hring]
    · by_cases hlo : g_k < v_lo
      · -- Bin strictly below `v_lo`: `dist(g_k) = v_lo - g_k > 0`, and `y t - p t` pushes upward
        have hd : distToInterval v_lo v_hi g_k = v_lo - g_k := by
          unfold distToInterval
          have h1 : g_k - v_hi ≤ v_lo - g_k := by linarith
          rw [max_eq_left h1, max_eq_right (by linarith)]
        have hpt : ∀ t : Fin T,
            w_g t * tentWeight m k (p t) * ((1 - α) * (v_lo - g_k)) ≤
            (w_g t * tentWeight m k (p t) * (y t - p t)) +
            w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|) +
            δ_s * (w_g t * tentWeight m k (p t)) := fun t => by
          have hwt_nn : 0 ≤ w_g t * tentWeight m k (p t) :=
            mul_nonneg (hw_nn t) (tentWeight_nonneg m k (p t))
          have hdn := (hcone t).1
          have hpg : p t - g_k ≤ |p t - g_k| := le_abs_self _
          have hineq : (1 - α) * (v_lo - g_k) ≤ (y t - p t) + (1 - α) * |p t - g_k| + δ_s := by
            have h1 : (1 - α) * (p t - g_k) ≤ (1 - α) * |p t - g_k| :=
              mul_le_mul_of_nonneg_left hpg h1α.le
            linarith
          have hmul := mul_le_mul_of_nonneg_left hineq hwt_nn
          linarith
        have hsum_le :
            ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * (v_lo - g_k)) ≤
            (∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)) +
            (∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|)) +
            δ_s * (∑ t : Fin T, w_g t * tentWeight m k (p t)) := by
          calc ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * (v_lo - g_k))
              ≤ ∑ t : Fin T,
                  ((w_g t * tentWeight m k (p t) * (y t - p t)) +
                   w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|) +
                   δ_s * (w_g t * tentWeight m k (p t))) := Finset.sum_le_sum fun t _ => hpt t
            _ = (∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)) +
                (∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * |p t - g_k|)) +
                ∑ t : Fin T, δ_s * (w_g t * tentWeight m k (p t)) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            _ = _ := by rw [← Finset.mul_sum]
        have hlhs_eq :
            (1 - α) * (∑ t : Fin T, w_g t * tentWeight m k (p t) *
              distToInterval v_lo v_hi g_k) =
            ∑ t : Fin T, w_g t * tentWeight m k (p t) * ((1 - α) * (v_lo - g_k)) := by
          rw [hd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        have habs : (∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)) ≤
            |∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)| :=
          le_abs_self _
        have hring : ((1 - α) / (m + 1 : ℚ)) * (∑ t : Fin T, w_g t * tentWeight m k (p t)) +
            δ_s * (∑ t : Fin T, w_g t * tentWeight m k (p t)) =
            ((1 - α) / (m + 1 : ℚ) + δ_s) * (∑ t : Fin T, w_g t * tentWeight m k (p t)) := by ring
        change (1 - α) * (∑ t : Fin T, w_g t * tentWeight m k (p t) *
            distToInterval v_lo v_hi g_k) ≤ _
        linarith [hlhs_eq, hsum_le, habs, herr_grid, hring]
      · -- Bin inside `[v_lo, v_hi]`: `dist(g_k) = 0`, LHS = 0 ≤ RHS trivially!
        have hd : distToInterval v_lo v_hi g_k = 0 :=
          distToInterval_eq_zero_iff.mpr ⟨not_lt.mp hlo, not_lt.mp hhi⟩
        change (1 - α) * (∑ t : Fin T, w_g t * tentWeight m k (p t) *
            distToInterval v_lo v_hi g_k) ≤ _
        simp only [hd, mul_zero, Finset.sum_const_zero]
        have hcoef : 0 ≤ (1 - α) / (m + 1 : ℚ) + δ_s := add_nonneg (by positivity) hδ_s
        exact add_nonneg (abs_nonneg _) (mul_nonneg hcoef hsum_nn)
  -- Step 2: Partition of unity relates `distToInterval (p t)` to bin centers `gridPt m k`
  have hpart_t : ∀ t : Fin T,
      w_g t * distToInterval v_lo v_hi (p t) ≤
        w_g t / (m + 1 : ℚ) +
        ∑ k : Fin (m + 2),
          w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k) := fun t => by
    have hsum1 : ∑ k : Fin (m + 2), tentWeight m k (p t) = 1 :=
      tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2
    have hrew : w_g t * distToInterval v_lo v_hi (p t) =
        ∑ k : Fin (m + 2), w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (p t) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
    rw [hrew]
    have hle :
        ∑ k : Fin (m + 2), w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (p t) ≤
        ∑ k : Fin (m + 2),
          (w_g t * (tentWeight m k (p t) / (m + 1 : ℚ)) +
           w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have htri := distToInterval_triangle_sub v_lo v_hi (p t) (gridPt m k)
      have hw := tentWeight_mul_abs_sub_gridPt_le m k (p t)
      have h1 := mul_le_mul_of_nonneg_left htri (mul_nonneg (hw_nn t) (tentWeight_nonneg m k (p t)))
      have h2 := mul_le_mul_of_nonneg_left hw (hw_nn t)
      linarith
    rw [Finset.sum_add_distrib] at hle
    have hsum_div : ∑ k : Fin (m + 2), w_g t * (tentWeight m k (p t) / (m + 1 : ℚ)) =
        w_g t / (m + 1 : ℚ) := by
      have hrew2 : ∀ k : Fin (m + 2),
          w_g t * (tentWeight m k (p t) / (m + 1 : ℚ)) =
          (w_g t / (m + 1 : ℚ)) * tentWeight m k (p t) := fun k => by ring
      simp_rw [hrew2]
      rw [← Finset.mul_sum, hsum1, mul_one]
    linarith
  -- Step 3: Sum over `t` and swap `∑ t, ∑ k`
  have hsum_wt :
      ∑ k : Fin (m + 2), ∑ t : Fin T, w_g t * tentWeight m k (p t) = W_sum := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2, mul_one]
  have h1 :
      ∑ t : Fin T, w_g t * distToInterval v_lo v_hi (p t) ≤
      W_sum / (m + 1 : ℚ) +
      ∑ k : Fin (m + 2), ∑ t : Fin T,
        w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k) := by
    calc ∑ t : Fin T, w_g t * distToInterval v_lo v_hi (p t)
        ≤ ∑ t : Fin T,
            (w_g t / (m + 1 : ℚ) +
             ∑ k : Fin (m + 2),
               w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k)) :=
          Finset.sum_le_sum fun t _ => hpart_t t
      _ = (∑ t : Fin T, w_g t / (m + 1 : ℚ)) +
          ∑ t : Fin T, ∑ k : Fin (m + 2),
            w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k) :=
          Finset.sum_add_distrib
      _ = W_sum / (m + 1 : ℚ) +
          ∑ k : Fin (m + 2), ∑ t : Fin T,
            w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k) := by
          rw [← Finset.sum_div, Finset.sum_comm]
  have h2 := mul_le_mul_of_nonneg_left h1 h1α.le
  rw [mul_add] at h2
  have h2_rhs :
      (1 - α) * (∑ k : Fin (m + 2), ∑ t : Fin T,
          w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k)) =
      ∑ k : Fin (m + 2), (1 - α) * (∑ t : Fin T,
          w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k)) :=
    Finset.mul_sum ..
  rw [h2_rhs] at h2
  have h3 :
      ∑ k : Fin (m + 2), (1 - α) * (∑ t : Fin T,
          w_g t * tentWeight m k (p t) * distToInterval v_lo v_hi (gridPt m k)) ≤
      (∑ k : Fin (m + 2), |∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)|) +
      ((1 - α) / (m + 1 : ℚ) + δ_s) * W_sum := by
    calc ∑ k : Fin (m + 2), _
        ≤ ∑ k : Fin (m + 2),
            (|∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)| +
             ((1 - α) / (m + 1 : ℚ) + δ_s) * (∑ t : Fin T, w_g t * tentWeight m k (p t))) :=
          Finset.sum_le_sum fun k _ => hbin k
      _ = (∑ k : Fin (m + 2), |∑ t : Fin T, w_g t * tentWeight m k (p t) * (y t - p t)|) +
          ((1 - α) / (m + 1 : ℚ) + δ_s) *
            (∑ k : Fin (m + 2), ∑ t : Fin T, w_g t * tentWeight m k (p t)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hsum_wt]
  have hring :
      (1 - α) * (W_sum / (m + 1 : ℚ)) + ((1 - α) / (m + 1 : ℚ) + δ_s) * W_sum =
      (2 * (1 - α) / (m + 1 : ℚ) + δ_s) * W_sum := by ring
  linarith [h2, h3, hring]

/-- **Deterministic Online Multi-Group `L1` Cone Recovery (`ℚ`-exact)**:
Even when the human's true unsteered values form an **unresolved interval cone `[v_lo, v_hi]`**
(allowing arbitrary discontinuous switching inside `[v_lo, v_hi]` across rounds),
`perfMultiCalForecast` converges in explicit finite-time `L1` into `[v_lo, v_hi]` for EVERY
non-sycophantic `α < 1` (both suggestible `0 ≤ α < 1` and contrarian `α < 0`)! -/
theorem online_det_cone_l1_recovery {ι : Type*} [Fintype ι]
    {g : ι → ℕ → ℚ} (hg : ∀ j t, 0 ≤ g j t ∧ g j t ≤ 1) (m : ℕ)
    {Y : ℕ → ℚ → ℚ} (hY : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) (T : ℕ)
    (i : ι) {v_lo v_hi α δ_s : ℚ} (hv : v_lo ≤ v_hi) (hα : α < 1) (hδ_s : 0 ≤ δ_s)
    (hcone : ∀ t : Fin T, ∀ p, 0 ≤ p → p ≤ 1 →
      (1 - α) * v_lo + α * p - δ_s ≤ Y t.1 p ∧ Y t.1 p ≤ (1 - α) * v_hi + α * p + δ_s) :
    let p := perfMultiCalForecast g m Y
    let R := ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ))
    let G_sum : ℚ := ∑ t : Fin T, g i t.1
    ∑ t : Fin T, g i t.1 * distToInterval v_lo v_hi (p t.1) ≤
      (R + δ_s * G_sum) / (1 - α) + (2 / (m + 1 : ℚ)) * G_sum := by
  intro p R G_sum
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hcal := (performative_defensive_multicalibration_rat hg m hY T).2.2 i
  have hmaster := tent_l1_cal_implies_cone_l1_recovery m T
    (fun t => g i t.1) (fun t => p t.1) (fun t => Y t.1 (p t.1))
    (fun t => (hg i t.1).1) (fun t => perfMultiCalForecast_in_unit g m Y t.1)
    hv hα hδ_s (fun t => hcone t (p t.1)
      (perfMultiCalForecast_in_unit g m Y t.1).1 (perfMultiCalForecast_in_unit g m Y t.1).2)
  have hcomb :
      (1 - α) * (∑ t : Fin T, g i t.1 * distToInterval v_lo v_hi (p t.1)) ≤
        R + (2 * (1 - α) / (m + 1 : ℚ) + δ_s) * G_sum := by
    dsimp only [R, G_sum] at hcal hmaster ⊢
    linarith
  rw [show (R + δ_s * G_sum) / (1 - α) + (2 / (m + 1 : ℚ)) * G_sum =
      (R + (2 * (1 - α) / (m + 1 : ℚ) + δ_s) * G_sum) / (1 - α) by
        field_simp [h1α.ne']; ring]
  rw [le_div_iff₀ h1α, mul_comm]
  exact hcomb

/-- **FLAGSHIP STOCHASTIC `1 - δ` HIGH-PROBABILITY BINARY-FEEDBACK CONE `L1` RECOVERY &
OMNIPREDICTION (`ℚ`-exact, ZERO Union-Bound Blowup!)**:
Directly invokes `perfStochGoodTraj_prob_ge`, `perfStochGoodTraj_group_l1_bounds`, and
`performative_stoch_omniprediction_high_prob_rat`:
When the AI observes ONLY **noisy binary Bernoulli endorsements `b_t ∈ Bool`** drawn from an
arbitrary history-and-forecast-dependent performative kernel `Y t h_t (p_t(h_t)) ∈ [0, 1]` (zero
Lipschitz assumption!), with probability **at least `1 - δ`** over trajectories `h : Fin T → Bool`:
1. Simultaneously for **EVERY** subgroup `i : ι` whose latent reflection `Y t h_t` is anchored
   around an **unresolved value cone `[v_lo i, v_hi i]`** with ANY non-sycophantic coupling
   `α i < 1` (suggestible `0 ≤ α i < 1` OR contrarian `α i < 0`) and shocks `≤ δ_s i`, the
   weighted `L1` distance to `[v_lo i, v_hi i]` satisfies:
   `∑ t, g i t h_t * distToInterval (v_lo i) (v_hi i) (p_t(h_t)) ≤`
   `  (R_stoch + δ_s i * G_sum) / (1 - α i) + (2 / (m + 1)) * G_sum`, AND
2. Simultaneously for **EVERY** action set `A`, **EVERY** `[0, L]`-bounded loss `ℓ`, **EVERY**
   grid Bayes rule `br`, **EVERY** subgroup `i`, and **EVERY** comparator `a : A`, BOTH realized
   binary regret AND latent performative-mean regret are
   `≤ (2 * L / (m + 1)) * T + 2 * L * R_stoch`,
where `R_stoch = ratCeilSqrt ((m + 2) * ((4 * (1 + |ι|) * T) / δ))`! -/
theorem online_stoch_high_prob_cone_l1_recovery.{u, v}
    {ι : Type u} [Fintype ι]
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {δ : ℚ} (hδ : 0 < δ) (T : ℕ) :
    let R_stoch : ℚ :=
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)) / δ))
    (1 - δ ≤ ∑ h ∈ perfStochGoodTraj g m Y δ T, perfPathProb g m Y T h) ∧
    (∀ h ∈ perfStochGoodTraj g m Y δ T,
      (∀ (i : ι) (v_lo v_hi α δ_s : ℚ), v_lo ≤ v_hi → α < 1 → 0 ≤ δ_s →
        (∀ t : Fin T, ∀ p, 0 ≤ p → p ≤ 1 →
          let pref := pathPrefix (Nat.le_of_lt t.2) h
          (1 - α) * v_lo + α * p - δ_s ≤ Y t.1 pref p ∧
          Y t.1 pref p ≤ (1 - α) * v_hi + α * p + δ_s) →
        let G_sum : ℚ := ∑ t : Fin T, g i t.1 (pathPrefix (Nat.le_of_lt t.2) h)
        (∑ t : Fin T,
            let pref := pathPrefix (Nat.le_of_lt t.2) h
            let p := perfStochForecast g m t.1 pref
            g i t.1 pref * distToInterval v_lo v_hi p) ≤
          (R_stoch + δ_s * G_sum) / (1 - α) + (2 / (m + 1 : ℚ)) * G_sum) ∧
      (∀ {A : Type v} (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
        ∀ (br : ℚ → A), (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
        ∀ (i : ι) (a : A),
          ((∑ t : Fin T,
              let pref := pathPrefix (Nat.le_of_lt t.2) h
              let p := perfStochForecast g m t.1 pref
              g i t.1 pref * (tentBayesLoss m ℓ br p (boolToRat (h t)) -
                affLoss ℓ a (boolToRat (h t)))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R_stoch) ∧
          ((∑ t : Fin T,
              let pref := pathPrefix (Nat.le_of_lt t.2) h
              let p := perfStochForecast g m t.1 pref
              g i t.1 pref * (tentBayesLoss m ℓ br p (Y t.1 pref p) -
                affLoss ℓ a (Y t.1 pref p))) ≤
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R_stoch))) := by
  intro R_stoch
  have homni := performative_stoch_omniprediction_high_prob_rat.{u, v} hg m hY hδ T
  refine ⟨homni.1, fun h hh => ⟨fun i v_lo v_hi α δ_s hv hα hδ_s hcone => ?_, homni.2 h hh⟩⟩
  intro G_sum
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hcal := (perfStochGoodTraj_group_l1_bounds hh i).2
  have hmaster := tent_l1_cal_implies_cone_l1_recovery m T
    (fun t => g i t.1 (pathPrefix (Nat.le_of_lt t.2) h))
    (fun t => perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h))
    (fun t => Y t.1 (pathPrefix (Nat.le_of_lt t.2) h)
      (perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h)))
    (fun t => (hg i t.1 _).1)
    (fun t => perfStochForecast_in_unit g m t.1 _)
    hv hα hδ_s
    (fun t => hcone t _
      (perfStochForecast_in_unit g m t.1 _).1 (perfStochForecast_in_unit g m t.1 _).2)
  unfold perfStochMeanErr at hcal
  have hcomb :
      (1 - α) * (∑ t : Fin T,
          g i t.1 (pathPrefix (Nat.le_of_lt t.2) h) *
            distToInterval v_lo v_hi
              (perfStochForecast g m t.1 (pathPrefix (Nat.le_of_lt t.2) h))) ≤
        R_stoch + (2 * (1 - α) / (m + 1 : ℚ) + δ_s) * G_sum := by
    dsimp only [R_stoch, G_sum] at hcal hmaster ⊢
    linarith
  rw [show (R_stoch + δ_s * G_sum) / (1 - α) + (2 / (m + 1 : ℚ)) * G_sum =
      (R_stoch + (2 * (1 - α) / (m + 1 : ℚ) + δ_s) * G_sum) / (1 - α) by
        field_simp [h1α.ne']; ring]
  rw [le_div_iff₀ h1α, mul_comm]
  exact hcomb

/-- **Sharp-Truth Corollary (`v_lo = v_hi = v_true`) of Stochastic Binary-Feedback Recovery**:
With probability `≥ 1 - δ` over pure binary Bernoulli feedback paths, `perfStochForecast` recovers
sharp unsteered values `v_true` in finite-time `L1` (`|p_t - v_true|`) for every subgroup `i`! -/
theorem online_stoch_sharp_l1_recovery_cor
    {ι : Type*} [Fintype ι]
    {g : ι → (t : ℕ) → (Fin t → Bool) → ℚ} (hg : ∀ i t h, 0 ≤ g i t h ∧ g i t h ≤ 1)
    (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {δ : ℚ} (hδ : 0 < δ) (T : ℕ) :
    let R_stoch : ℚ :=
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * ((4 * (1 + (Fintype.card ι : ℚ)) * (T : ℚ)) / δ))
    (1 - δ ≤ ∑ h ∈ perfStochGoodTraj g m Y δ T, perfPathProb g m Y T h) ∧
    (∀ h ∈ perfStochGoodTraj g m Y δ T,
      ∀ (i : ι) (v_true α δ_s : ℚ), α < 1 → 0 ≤ δ_s →
        (∀ t : Fin T, ∀ p, 0 ≤ p → p ≤ 1 →
          |Y t.1 (pathPrefix (Nat.le_of_lt t.2) h) p - ((1 - α) * v_true + α * p)| ≤ δ_s) →
        let G_sum : ℚ := ∑ t : Fin T, g i t.1 (pathPrefix (Nat.le_of_lt t.2) h)
        (∑ t : Fin T,
            let pref := pathPrefix (Nat.le_of_lt t.2) h
            let p := perfStochForecast g m t.1 pref
            g i t.1 pref * |p - v_true|) ≤
          (R_stoch + δ_s * G_sum) / (1 - α) + (2 / (m + 1 : ℚ)) * G_sum) := by
  have hbase := online_stoch_high_prob_cone_l1_recovery.{_, 0} hg m hY hδ T
  refine ⟨hbase.1, fun h hh i v_true α δ_s hα hδ_s hshock => ?_⟩
  have hres := (hbase.2 h hh).1 i v_true v_true α δ_s le_rfl hα hδ_s fun t p hp0 hp1 => by
    have hs := abs_le.mp (hshock t p hp0 hp1)
    exact ⟨by linarith, by linarith⟩
  simpa only [distToInterval_self] using hres

end StochasticOnlineConeRecovery

/-! ## §2. Nonlinear & Cone-Valued Multi-Claim Vector Performative Dynamics -/

section NonlinearConeVectorPerformative

variable {I R : Type*} [Fintype I]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Cone-Valued Multi-Claim Leontief Performative Drift Bound (`ℝ`-free)**:
Generalizes `multiClaim_leontief_drift_bound` from sharp unsteered targets `v_true : I → R` to
**unresolved multi-issue value cones `[v_lo i, v_hi i]`** under arbitrary nonlinear/switching
performative maps `Y : (I → R) → (I → R)`:
if `distToInterval (v_lo i) (v_hi i) (Y pStar i) ≤`
`∑ j, Λ i j * distToInterval (v_lo j) (v_hi j) (pStar j) + δ i`
for a nonnegative strictly row-contractive spillover matrix `Λ`, then EVERY vector `ε`-equilibrium
`pStar` stays within exact Leontief cone distance:
`distToInterval (v_lo i) (v_hi i) (pStar i) ≤ ∑ j, resolventCoeff Λ hΛ i j * (ε j + δ j)`! -/
theorem multiClaim_cone_leontief_drift_bound [DecidableEq I]
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {Y : (I → R) → (I → R)} {v_lo v_hi δ ε pStar : I → R}
    (hanch : ∀ i : I,
      distToInterval (v_lo i) (v_hi i) (Y pStar i) ≤
        ∑ j : I, Λ i j * distToInterval (v_lo j) (v_hi j) (pStar j) + δ i)
    (heq : IsVectorEpsPerfEquilibrium Y ε pStar) (i : I) :
    distToInterval (v_lo i) (v_hi i) (pStar i) ≤
      ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * (ε j + δ j) := by
  have hΛ := isStrictRowContractive_of_nonneg hnn hsub
  let e : I → R := fun k => distToInterval (v_lo k) (v_hi k) (pStar k)
  let u : I → R := interdepSolve Λ hΛ (fun k => ε k + δ k)
  let slack : I → R := fun k => (ε k + δ k) - (e k - ∑ j : I, Λ k j * e j)
  have hslack_nn : ∀ k : I, 0 ≤ slack k := fun k => by
    have htri := distToInterval_triangle_sub (v_lo k) (v_hi k) (pStar k) (Y pStar k)
    rw [abs_sub_comm] at htri
    have hek := heq k
    have hak := hanch k
    dsimp only [slack, e]
    linarith
  have hdiff_eq : ∀ k : I, (u k - e k) = slack k + ∑ j : I, Λ k j * (u j - e j) := fun k => by
    have hu := interdepSolve_eq hΛ (fun m => ε m + δ m) k
    dsimp only [u, slack]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hdiff_nn := interdep_nonneg_of_nonneg hnn hsub hslack_nn hdiff_eq i
  have hsum : u i = ∑ j : I, resolventCoeff Λ hΛ i j * (ε j + δ j) :=
    interdepSolve_eq_sum_resolvent hΛ (fun m => ε m + δ m) i
  dsimp only [e] at hdiff_nn
  linarith

/-- **Cone-Valued Causal Insulation Theorem (`multiClaim_cone_causal_insulation`)**:
If every issue `j` reachable from issue `i` along positive spillover links `CarePath Λ i j` has
`ε j = 0 ∧ δ j = 0`, then `pStar i` lands **IDENTICALLY INSIDE** its true unresolved value cone
`v_lo i ≤ pStar i ∧ pStar i ≤ v_hi i`, completely insulated from arbitrarily large bias on
causally disconnected issues! -/
theorem multiClaim_cone_causal_insulation
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {Y : (I → R) → (I → R)} {v_lo v_hi δ ε pStar : I → R}
    (hanch : ∀ k : I,
      distToInterval (v_lo k) (v_hi k) (Y pStar k) ≤
        ∑ j : I, Λ k j * distToInterval (v_lo j) (v_hi j) (pStar j) + δ k)
    (heq : IsVectorEpsPerfEquilibrium Y ε pStar) (i : I)
    (hins : ∀ j : I, CarePath Λ i j → ε j = 0 ∧ δ j = 0) :
    v_lo i ≤ pStar i ∧ pStar i ≤ v_hi i := by
  classical
  have hle := multiClaim_cone_leontief_drift_bound hnn hsub hanch heq i
  have hzero :
      ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * (ε j + δ j) =
        0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hp : CarePath Λ i j
    · obtain ⟨h1, h2⟩ := hins j hp
      rw [h1, h2, add_zero, mul_zero]
    · rw [(resolventCoeff_eq_zero_iff_not_carePath hnn hsub i j).mpr hp, zero_mul]
  rw [hzero] at hle
  exact distToInterval_eq_zero_iff.mp (le_antisymm hle (distToInterval_nonneg _ _ _))

/-- **Constructive `ℚ`-Exact Multi-Claim Vector Performative Equilibrium Existence**:
Directly invokes `ReflectiveOracle.approx_reflective_oracle_rat` (Sperner over `ℚ`, ZERO `ℝ`!):
for EVERY finite issue set `I`, EVERY `L`-Lipschitz `[0, 1]^I → [0, 1]^I` vector performative map
`Y` (**NO contraction required for existence!**), and EVERY `ε > 0`, there constructively exists a
rational `ε`-performative equilibrium `pStar ∈ [0, 1]^I`! -/
theorem multiClaim_performative_eq_exists_rat {Q : Type*} [Finite Q]
    (Y : (Q → ℚ) → Q → ℚ)
    (hY_map : ∀ p, ReflectiveOracle.IsOracle p → ReflectiveOracle.IsOracle (Y p))
    (L : ℚ) (hL : 0 ≤ L)
    (hY_lip : ∀ p₁ p₂, ReflectiveOracle.IsOracle p₁ → ReflectiveOracle.IsOracle p₂ →
      ∀ δ : ℚ, (∀ q, |p₁ q - p₂ q| ≤ δ) → ∀ q, |Y p₁ q - Y p₂ q| ≤ L * δ)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ pStar : Q → ℚ,
      ReflectiveOracle.IsOracle pStar ∧
      IsVectorEpsPerfEquilibrium Y (fun _ => ε) pStar := by
  obtain ⟨pStar, hO, hfix⟩ :=
    ReflectiveOracle.approx_reflective_oracle_rat Y hY_map L hL hY_lip ε hε
  refine ⟨pStar, hO, fun q => ?_⟩
  rw [abs_sub_comm]
  exact hfix q

/-- **End-to-End Constructive Multi-Claim Cone Performative Equilibrium**:
Composes `multiClaim_performative_eq_exists_rat` with `multiClaim_cone_leontief_drift_bound`:
any `L`-Lipschitz `[0, 1]^I → [0, 1]^I` performative map `Y` anchored to unresolved cones
`[v_lo i, v_hi i]` via strictly row-contractive `Λ` constructively admits a rational `ε`-equilibrium
`pStar ∈ [0, 1]^I` landing within exact Leontief cone distance
`∑ j, resolventCoeff Λ hΛ i j * (ε + δ j)` of every issue's value cone! -/
theorem multiClaim_cone_exists_and_lands_near_cone_rat {Q : Type*} [Fintype Q] [DecidableEq Q]
    {Λ : Q → Q → ℚ} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : Q, Λ i j < 1)
    (Y : (Q → ℚ) → Q → ℚ)
    (hY_map : ∀ p, ReflectiveOracle.IsOracle p → ReflectiveOracle.IsOracle (Y p))
    (L : ℚ) (hL : 0 ≤ L)
    (hY_lip : ∀ p₁ p₂, ReflectiveOracle.IsOracle p₁ → ReflectiveOracle.IsOracle p₂ →
      ∀ η : ℚ, (∀ q, |p₁ q - p₂ q| ≤ η) → ∀ q, |Y p₁ q - Y p₂ q| ≤ L * η)
    {v_lo v_hi δ : Q → ℚ}
    (hanch : ∀ p, ReflectiveOracle.IsOracle p → ∀ i : Q,
      distToInterval (v_lo i) (v_hi i) (Y p i) ≤
        ∑ j : Q, Λ i j * distToInterval (v_lo j) (v_hi j) (p j) + δ i)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ pStar : Q → ℚ,
      ReflectiveOracle.IsOracle pStar ∧
      IsVectorEpsPerfEquilibrium Y (fun _ => ε) pStar ∧
      ∀ i : Q, distToInterval (v_lo i) (v_hi i) (pStar i) ≤
        ∑ j : Q, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * (ε + δ j) := by
  obtain ⟨pStar, hO, heq⟩ := multiClaim_performative_eq_exists_rat Y hY_map L hL hY_lip hε
  exact ⟨pStar, hO, heq,
    fun i => multiClaim_cone_leontief_drift_bound hnn hsub (hanch pStar hO) heq i⟩

/-- **Globally Contractive Nonlinear Vector Performative Uniqueness & `ℝ`-Free `T`-Step Picard
Rate**:
For ANY nonlinear vector performative map `Y : (I → R) → (I → R)` satisfying matrix contraction
`|Y p i - Y q i| ≤ ∑ j, Λ i j * |p j - q j|` with `0 ≤ Λ i j` and `∑ j, Λ i j ≤ lam < 1`:
1. **Componentwise Leontief Stability / Uniqueness:** any two `ε₁`/`ε₂`-equilibria `p₁, p₂`
   satisfy `|p₁ i - p₂ i| ≤ ∑ j, resolventCoeff Λ hΛ i j * (ε₁ j + ε₂ j)` (forcing `p₁ = p₂` at
   `ε₁ = ε₂ = 0`!),
2. **Explicit `T`-Step Geometric Picard Contraction (`ℝ`-free!):** for ANY initial guess `p₀` and
   any exact fixed point `pStar` (`Y pStar = pStar`), iterating `Y^[T] p₀` shrinks error at rate
   `lam ^ T`: `|Y^[T] p₀ i - pStar i| ≤ lam ^ T * M₀`, AND the computable step residual shrinks as
   `|Y^[T + 1] p₀ i - Y^[T] p₀ i| ≤ lam ^ T * M_step`! -/
theorem contractive_vector_performative_uniqueness_and_picard [DecidableEq I]
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) {lam : R} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hrow : ∀ i, ∑ j : I, Λ i j ≤ lam)
    {Y : (I → R) → (I → R)}
    (hcont : ∀ p q i, |Y p i - Y q i| ≤ ∑ j : I, Λ i j * |p j - q j|) :
    let hsub : ∀ i, ∑ j : I, Λ i j < 1 := fun i => lt_of_le_of_lt (hrow i) hlam1
    (∀ (p₁ p₂ ε₁ ε₂ : I → R),
      IsVectorEpsPerfEquilibrium Y ε₁ p₁ →
      IsVectorEpsPerfEquilibrium Y ε₂ p₂ →
      ∀ i : I, |p₁ i - p₂ i| ≤
        ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * (ε₁ j + ε₂ j)) ∧
    (∀ (p₀ q₀ : I → R) (M : R), (∀ j, |p₀ j - q₀ j| ≤ M) →
      ∀ (T : ℕ) (i : I), |(Y^[T] p₀) i - (Y^[T] q₀) i| ≤ lam ^ T * M) := by
  intro hsub
  have hΛ := isStrictRowContractive_of_nonneg hnn hsub
  constructor
  · intro p₁ p₂ ε₁ ε₂ h1 h2 i
    let e : I → R := fun k => |p₁ k - p₂ k|
    let u : I → R := interdepSolve Λ hΛ (fun k => ε₁ k + ε₂ k)
    let slack : I → R := fun k => (ε₁ k + ε₂ k) - (e k - ∑ j : I, Λ k j * e j)
    have hslack_nn : ∀ k : I, 0 ≤ slack k := fun k => by
      have htri : |p₁ k - p₂ k| ≤ |Y p₁ k - p₁ k| + |Y p₁ k - Y p₂ k| + |Y p₂ k - p₂ k| := by
        have hrew : p₁ k - p₂ k =
            -(Y p₁ k - p₁ k) + (Y p₁ k - Y p₂ k) + (Y p₂ k - p₂ k) := by ring
        rw [hrew]
        have ha := abs_add_le (-(Y p₁ k - p₁ k) + (Y p₁ k - Y p₂ k)) (Y p₂ k - p₂ k)
        have hb := abs_add_le (-(Y p₁ k - p₁ k)) (Y p₁ k - Y p₂ k)
        rw [abs_neg] at hb
        linarith
      have hc := hcont p₁ p₂ k
      dsimp only [slack, e]
      linarith [h1 k, h2 k]
    have hdiff_eq : ∀ k : I, (u k - e k) = slack k + ∑ j : I, Λ k j * (u j - e j) := fun k => by
      have hu := interdepSolve_eq hΛ (fun m => ε₁ m + ε₂ m) k
      dsimp only [u, slack]
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hdiff_nn := interdep_nonneg_of_nonneg hnn hsub hslack_nn hdiff_eq i
    have hsum : u i = ∑ j : I, resolventCoeff Λ hΛ i j * (ε₁ j + ε₂ j) :=
      interdepSolve_eq_sum_resolvent hΛ (fun m => ε₁ m + ε₂ m) i
    dsimp only [e] at hdiff_nn
    linarith
  · intro p₀ q₀ M hM T
    induction T with
    | zero =>
      intro i
      simpa using hM i
    | succ T ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM i)
      calc |Y (Y^[T] p₀) i - Y (Y^[T] q₀) i|
          ≤ ∑ j : I, Λ i j * |(Y^[T] p₀) j - (Y^[T] q₀) j| := hcont _ _ i
        _ ≤ ∑ j : I, Λ i j * (lam ^ T * M) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hnn i j)
        _ = (∑ j : I, Λ i j) * (lam ^ T * M) := (Finset.sum_mul ..).symm
        _ ≤ lam * (lam ^ T * M) :=
            mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg (pow_nonneg hlam0 T) hM_nn)
        _ = lam ^ T * lam * M := by ring

end NonlinearConeVectorPerformative

/-! ## §3. Reflective-Oracle Equilibria with Incomplete & Agent-Relative Value Cones -/

section ReflectiveOracleCones

/-- **Constructive `ℚ`-Exact `I`-Agent Interdependent-Care `ε`-Nash Equilibrium**:
For EVERY finite agent set `I`, finite nonempty action spaces `Act i`, intrinsic payoff profiles
`V : I → ((j : I) → Act j) → ℚ`, strictly row-contractive empathy/spite matrix `W : I → I → ℚ`,
and EVERY `ε > 0`, there constructively exists a rational `ε`-Nash equilibrium `σ` of the resolved
De Re interdependent equilibrium game `U i a = interdepSolve W hW (fun j => V j a) i` — directly
uniting `AgentRelativeCones.interdepSolve` with `ReflectiveOracle.approx_nash_nplayer_rat`! -/
theorem interdep_approx_nash_exists_rat
    {I : Type*} [Fintype I] [DecidableEq I]
    {Act : I → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)] [∀ i, Nonempty (Act i)]
    {W : I → I → ℚ} (hW : IsStrictRowContractive W)
    (V : I → ((j : I) → Act j) → ℚ) {ε : ℚ} (hε : 0 < ε) :
    let G_interdep : ReflectiveOracle.NPlayerGame I Act :=
      { u := fun i a => interdepSolve W hW (fun j => V j a) i }
    ∃ σ : (i : I) → Act i → ℚ, ReflectiveOracle.IsEpsNashN G_interdep ε σ :=
  ReflectiveOracle.approx_nash_nplayer_rat
    { u := fun i a => interdepSolve W hW (fun j => V j a) i } hε

/-- **Constructive `ℚ`-Exact Mixed Cautious `ε`-Nash Equilibrium for `NPlayerConeGame`**:
For EVERY `n`-player incomplete-cone game `G : NPlayerConeGame n ℚ` and EVERY `ε > 0`, there
constructively exists a rational mixed cautious `ε`-Nash equilibrium `σ` of `G.cautiousGame`! -/
theorem cautiousCone_approx_nash_exists_rat {n : ℕ}
    (G : NPlayerConeGame n ℚ) [∀ i, DecidableEq (G.A i)] {ε : ℚ} (hε : 0 < ε) :
    let G_caut : ReflectiveOracle.NPlayerGame (Fin n) G.A :=
      { u := fun i x => G.cautiousGame.U x i }
    ∃ σ : (i : Fin n) → G.A i → ℚ, ReflectiveOracle.IsEpsNashN G_caut ε σ :=
  ReflectiveOracle.approx_nash_nplayer_rat (Act := G.A)
    { u := fun i x => G.cautiousGame.U x i } hε

/-- **Constructive `ℚ`-Exact Multi-Agent Self-Referential `OracleProg` Reflective Equilibrium**:
For EVERY finite family of mutually self-referential oracle programs `prog : I → OracleProg I`
(agents running source-code decision procedures querying each other's action probabilities!) and
EVERY `ε > 0`, there constructively exists a rational `ε`-reflective oracle `O : I → ℚ` matching
every agent's self-referential execution within `ε`: `∀ i, |O i - (prog i).eval O| ≤ ε`! -/
theorem oracleProg_multiAgent_reflective_eq_exists_rat
    {I : Type*} [Finite I] (prog : I → ReflectiveOracle.OracleProg I)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ O : I → ℚ,
      ReflectiveOracle.IsEpsReflectiveOracle (fun O' i => (prog i).eval O') ε O := by
  have : Fintype I := Fintype.ofFinite I
  let L : ℚ := ((Finset.univ.sup fun i : I => (prog i).queryDepth : ℕ) : ℚ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  refine ReflectiveOracle.approx_reflective_oracle_rat (fun O' i => (prog i).eval O')
    (fun O' hO' i => ReflectiveOracle.OracleProg.eval_mem_unit hO' (prog i)) L hL ?_ ε hε
  intro O₁ O₂ hO₁ hO₂ δ hδ i
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ i)
  have hlip := ReflectiveOracle.OracleProg.eval_lip hO₁ hO₂ hδ_nn hδ (prog i)
  have hle : ((prog i).queryDepth : ℚ) ≤ L := by
    dsimp only [L]
    exact_mod_cast Finset.le_sup (f := fun j : I => (prog j).queryDepth) (Finset.mem_univ i)
  exact le_trans hlip (mul_le_mul_of_nonneg_right hle hδ_nn)

/-- Intrinsic 2-player symmetric Prisoner's Dilemma payoff (`R = 2, T = 3, P = 0, S = -1`),
encoding `true = Cooperate`, `false = Defect`. -/
def symPDPayoff {R : Type*} [Field R] (a b : Bool) : R :=
  match a, b with
  | true, true => 2
  | false, true => 3
  | true, false => -1
  | false, false => 0

/-- **Four-Regime Phase Diagram Uniting `AgentRelativeCones` & `ReflectiveOracle` on Symmetric
Prisoner's Dilemma (`ℚ`-exact)**:
For symmetric empathy/spite weight `w : ℚ` (`w ≠ 1`, `w ≠ -1`), let `U_w(a, b)` be Player `0`'s
unique interdependent equilibrium payoff `(symPDPayoff a b + w * symPDPayoff b a) / (1 - w^2)`.
Then `w` partitions into **four exact strategic regimes**:
1. **Contractive Spite (`-1 < w < 0`):** mutual cooperation shrinks strictly below raw `2`
   (`0 < U_w(C, C) < 2`) while unilateral betrayal strictly exceeds raw `T = 3` (`3 < U_w(D, C)`).
2. **Weak Empathy (`0 ≤ w < 1 / 3`):** Defection remains strictly dominant in raw play
   (`U_w(C, C) < U_w(D, C)` and `U_w(C, D) < U_w(D, D)`), while `U_w(D, D) < U_w(C, C)`, so the
   FairBot reflective oracle `O = (1, 1)` (`ReflectiveOracle.reflFairBotArena_coop_fixed`) strictly
   unlocks mutual cooperation `(C, C)` over mutual defection `(D, D)`!
3. **Strong Contractive Empathy (`1 / 3 < w < 1`):** empathy dissolves the Prisoner's Dilemma —
   Cooperation becomes **strictly dominant** (`U_w(D, C) < U_w(C, C)` and `U_w(D, D) < U_w(C, D)`)
   even without any reflective oracle!
4. **Over-Altruism Resonance Inversion (`1 < w`):** past the singularity `w = 1`, mutual
   over-altruism **inverts the game**: `U_w(C, C) < 0 = U_w(D, D)` — mutual defection strictly
   beats mutual cooperation for both players! -/
theorem reflective_fairbot_pd_four_regime_phase_diagram :
    let U : ℚ → Bool → Bool → ℚ := fun w a b =>
      (symPDPayoff a b + w * symPDPayoff b a) / (1 - w ^ 2)
    -- Fixed-point verification against `interdep_two_exact_classification`
    (∀ w a b, w ≠ 1 → w ≠ -1 →
      U w a b = symPDPayoff a b + w * U w b a) ∧
    -- FairBot reflective oracle exact cooperation witness from `ReflectiveOracle`
    (∀ i : Bool, (ReflectiveOracle.reflFairBotArena i).eval (fun _ => 1) = 1) ∧
    -- Regime 1: Contractive Spite (`-1 < w < 0`)
    (∀ w : ℚ, -1 < w → w < 0 →
      0 < U w true true ∧ U w true true < 2 ∧ 3 < U w false true) ∧
    -- Regime 2: Weak Empathy (`0 ≤ w < 1 / 3`) — raw PD, unlocked by FairBot reflective oracle
    (∀ w : ℚ, 0 ≤ w → w < 1 / 3 →
      U w true true < U w false true ∧
      U w true false < U w false false ∧
      U w false false < U w true true) ∧
    -- Regime 3: Strong Contractive Empathy (`1 / 3 < w < 1`) — Cooperation strictly dominant
    (∀ w : ℚ, 1 / 3 < w → w < 1 →
      U w false true < U w true true ∧ U w false false < U w true false) ∧
    -- Regime 4: Over-Altruism Resonance Inversion (`1 < w`) — `(D, D)` strictly beats `(C, C)`
    (∀ w : ℚ, 1 < w →
      U w true true < 0 ∧ U w false false = 0 ∧ U w true true < U w false false) := by
  intro U
  have hden_ne : ∀ w : ℚ, w ≠ 1 → w ≠ -1 → 1 - w ^ 2 ≠ 0 := fun w h1 hm1 heq => by
    have hfac : (1 - w) * (1 + w) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact h1 (by linarith)
    · exact hm1 (by linarith)
  have hCC : ∀ w : ℚ, w ≠ 1 → w ≠ -1 → U w true true = 2 / (1 - w) := fun w h1 hm1 => by
    have hne : 1 - w ≠ 0 := sub_ne_zero.mpr h1.symm
    have hne2 : 1 - w ^ 2 ≠ 0 := hden_ne w h1 hm1
    dsimp only [U, symPDPayoff]
    field_simp [hne, hne2]
    ring
  have hDD : ∀ w : ℚ, U w false false = 0 := fun w => by
    simp [U, symPDPayoff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w a b h1 hm1
    have hne := hden_ne w h1 hm1
    dsimp only [U]
    field_simp [hne]
    ring
  · intro i
    have hfix := abs_le.mp (ReflectiveOracle.reflFairBotArena_coop_fixed.2 i)
    linarith
  · -- Regime 1: `-1 < w < 0`
    intro w hm1 h0
    have h1 : w ≠ 1 := by linarith
    have hm1' : w ≠ -1 := by linarith
    have hden_pos : 0 < 1 - w ^ 2 := by nlinarith
    have h1w : 1 < 1 - w := by linarith
    rw [hCC w h1 hm1']
    refine ⟨div_pos (by norm_num) (by linarith), ?_, ?_⟩
    · rw [div_lt_iff₀ (by linarith)]; linarith
    · dsimp only [U, symPDPayoff]
      rw [lt_div_iff₀ hden_pos]
      nlinarith
  · -- Regime 2: `0 ≤ w < 1 / 3`
    intro w h0 h3
    have h1 : w ≠ 1 := by linarith
    have hm1 : w ≠ -1 := by linarith
    have hden_pos : 0 < 1 - w ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [U, symPDPayoff]
      rw [div_lt_div_iff_of_pos_right hden_pos]
      linarith
    · rw [hDD w]
      dsimp only [U, symPDPayoff]
      rw [div_lt_iff₀ hden_pos]
      linarith
    · rw [hDD w, hCC w h1 hm1]
      exact div_pos (by norm_num) (by linarith)
  · -- Regime 3: `1 / 3 < w < 1`
    intro w h3 h1
    have hden_pos : 0 < 1 - w ^ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · dsimp only [U, symPDPayoff]
      rw [div_lt_div_iff_of_pos_right hden_pos]
      linarith
    · rw [hDD w]
      dsimp only [U, symPDPayoff]
      rw [lt_div_iff₀ hden_pos]
      linarith
  · -- Regime 4: `1 < w`
    intro w h1
    have h1' : w ≠ 1 := by linarith
    have hm1 : w ≠ -1 := by linarith
    have hneg : 1 - w < 0 := by linarith
    have hcc_neg : U w true true < 0 := by
      rw [hCC w h1' hm1]
      exact div_neg_of_pos_of_neg (by norm_num) hneg
    rw [hDD w]
    exact ⟨hcc_neg, rfl, hcc_neg⟩

end ReflectiveOracleCones

end Rati.Values

