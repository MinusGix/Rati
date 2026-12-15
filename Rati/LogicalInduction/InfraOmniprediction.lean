/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Rati.Math.FinExtrema
import Rati.LogicalInduction.DefensiveLI
import Rati.LogicalInduction.Omniprediction
import Rati.LogicalInduction.ContextualBanditLI
import Rati.LogicalInduction.BanditOmniprediction

/-!
# Infra-Bayesian / Bid-Ask Omniprediction: Universal Safe Maximin Omniprediction Over `ℚ`

Classical omniprediction (`Omniprediction.lean`, `BanditOmniprediction.lean`) requires sharp
probability forecasts `p_t ∈ [0, 1]` and optimizes expected loss against a single point estimate.
Under Knightian uncertainty or distribution shift, sharp point forecasts lack catastrophe
protection (`TrainableInfra.strictly_proper_interval_scoring_impossible`), whereas pure
Infrabayesian pessimism (`InfraLIDT`, `InfraRLRegret`) protects against catastrophe using Bid-Ask
intervals `[b_t, a_t]`.

This module **unifies Gopalan–Kalai–Reingold omniprediction with Infrabayesian Bid-Ask envelopes**
purely over `ℚ` (ZERO `ℝ`, ZERO `exp`, ZERO `log`, ZERO `Real.sqrt`!) via **One-Sided Bid-Ask
Multicalibration**:

## Architecture & Main Results

1. **§1 Interval / Bid-Ask Worst-Case Loss & Conservative Minimax Decision Rule**:
   * `intervalUpperLoss ℓ act b a := max (affLoss ℓ act b) (affLoss ℓ act a)` (exact worst-case
     expected loss over the credal interval `[b, a]`, proven by `affLoss_le_intervalUpperLoss`).
   * `intervalUpperLoss_lip`: exact `L`-Lipschitz stability of `intervalUpperLoss` in `(b, a)`.
   * `affLoss_sub_intervalUpperLoss_eq` & `intervalUpperLoss_sub_affLoss_le`: exact sign-splitting
     identities showing that realized loss exceeds predicted worst-case loss ONLY via ask-side
     underestimation `(y - a)` (when slope `Δ ≥ 0`) or bid-side overestimation `(b - y)` (when
     slope `Δ < 0`)!
   * `IsInfraMinimaxAct`, `exists_infraMinimaxAct`, and `infraMinimaxVal`.

2. **§2 One-Sided Bid-Ask Multicalibration & Universal Safety + Optimality Unlock**:
   * 2D tent partition `bidAskTent m k_b k_a b a := tentWeight m k_b b * tentWeight m k_a a`
     with `bidAskTent_sum_one` and `bidAskTent_sq_sum_le_one`.
   * One-sided calibration errors `bidOverErr`, `askUnderErr`, and aggregate `bidAskCalL1`.
   * **`infraOmni_universal_safety_floor_rat`** (**Flagship Theorem 1 — Universal Safety Floor**):
     For EVERY downstream `L`-Lipschitz loss `ℓ`, EVERY grid minimax rule `br`, and EVERY group
     `i : ι` **SIMULTANEOUSLY** (ZERO `|A|` factor!):
     `∑ g_i(t) * infraOmniLoss ≤ ∑ g_i(t) * infraMinimaxVal + (2 * L / (m + 1)) * T + L * calL1`!
   * **`infraOmni_universal_optimality_unlock_rat`** (**Flagship Theorem 2 — Spread-Adaptive
     Optimality Unlock**):
     Simultaneously for EVERY downstream `L`-Lipschitz loss `ℓ`, EVERY group `i : ι`, and EVERY
     comparator action `aStar : A`:
     `∑ g_i(t) * (infraOmniLoss - affLoss ℓ aStar y_t) ≤ L * ∑ g_i(t) * (a_t - b_t) +`
     `(2 * L / (m + 1)) * T + 2 * L * bidAskCalL1(i)`!
     - On uncertain subgroups with wide spread `a_t - b_t`, universal catastrophe avoidance holds
       across all losses simultaneously;
     - On well-understood subgroups where `a_t - b_t → 0`, full omniprediction optimality unlocks
       automatically!

3. **§3 Computable `ℚ`-Exact Online Bid-Ask Omnipredictor**:
   * `bidOf w p := max 0 (p - w / 2)`, `askOf w p := min 1 (p + w / 2)`, and `bidAskDefOmni`
     driven by `DefensiveLI.defensiveForecast`.
   * **`bidAskDefOmni_pot_bound_rat`**: sharp `m`-independent squared potential `≤ (2 + |ι|) * T`
     via `bidAskTent_sq_sum_le_one`.
   * **`computable_infra_omniprediction_rat`** (**Flagship Theorem 3 — End-to-End Computable
     Infra-Omniprediction**): simultaneous universal safety floor AND spread-adaptive optimality
     unlock for ALL downstream losses `ℓ`, groups `i`, and comparators `aStar` purely over `ℚ`,
     plus explicit finite-`T` vanishing average slack (`computable_infra_eps_omnipredictor_rat`).

4. **§4 Kernel-Verified Concrete Rational Benchmark**:
   * **`bench_infra_omniprediction_safe_and_unlock`**: asymmetric catastrophe-vs.-reward loss
     (`Safe` = `1/4` always; `Risky` = `0` if `true`, catastrophic `1` if `false`), verifying
     catastrophe avoidance on a Knightian interval `[1/4, 3/4]`, optimality unlock on a narrow
     belief `[7/8, 7/8]`, and end-to-end instantiation of `computable_infra_omniprediction_rat`.
-/

namespace Rati.LogicalInduction.InfraOmniprediction

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
  Rati.LogicalInduction.ContextualBanditLI Rati.LogicalInduction.BanditOmniprediction

/-! ## §1 Interval / Bid-Ask Worst-Case Loss & Conservative Minimax Decision Rule -/

section IntervalLoss

/-- Worst-case (upper / minimax) expected loss of action `act` over the credal interval `[b, a]`:
since `affLoss ℓ act p` is affine in `p`, its supremum over `p ∈ [b, a]` is attained at `{b, a}`. -/
def intervalUpperLoss {A : Type*} (ℓ : A → Bool → ℚ) (act : A) (b a : ℚ) : ℚ :=
  max (affLoss ℓ act b) (affLoss ℓ act a)

/-- Optimistic (lower) expected loss of action `act` over the credal interval `[b, a]`. -/
def intervalLowerLoss {A : Type*} (ℓ : A → Bool → ℚ) (act : A) (b a : ℚ) : ℚ :=
  min (affLoss ℓ act b) (affLoss ℓ act a)

/-- For every `p ∈ [b, a]`, `affLoss ℓ act p` lies in `[intervalLowerLoss, intervalUpperLoss]`. -/
theorem affLoss_mem_intervalLoss {A : Type*} (ℓ : A → Bool → ℚ) (act : A) {b p a : ℚ}
    (hbp : b ≤ p) (hpa : p ≤ a) :
    intervalLowerLoss ℓ act b a ≤ affLoss ℓ act p ∧
    affLoss ℓ act p ≤ intervalUpperLoss ℓ act b a := by
  unfold intervalLowerLoss intervalUpperLoss
  have h1 : affLoss ℓ act p - affLoss ℓ act b = (p - b) * (ℓ act true - ℓ act false) :=
    affLoss_sub ℓ act p b
  have h2 : affLoss ℓ act a - affLoss ℓ act p = (a - p) * (ℓ act true - ℓ act false) :=
    affLoss_sub ℓ act a p
  rcases le_total (ℓ act false) (ℓ act true) with hΔ | hΔ
  · have hlo : affLoss ℓ act b ≤ affLoss ℓ act p := by nlinarith
    have hhi : affLoss ℓ act p ≤ affLoss ℓ act a := by nlinarith
    exact ⟨le_trans (min_le_left _ _) hlo, le_trans hhi (le_max_right _ _)⟩
  · have hhi : affLoss ℓ act p ≤ affLoss ℓ act b := by nlinarith
    have hlo : affLoss ℓ act a ≤ affLoss ℓ act p := by nlinarith
    exact ⟨le_trans (min_le_right _ _) hlo, le_trans hhi (le_max_left _ _)⟩

/-- Exact endpoint characterization of `intervalUpperLoss` when `b ≤ a`. -/
theorem intervalUpperLoss_eq_ite {A : Type*} (ℓ : A → Bool → ℚ) (act : A) {b a : ℚ}
    (hba : b ≤ a) :
    intervalUpperLoss ℓ act b a =
      if 0 ≤ ℓ act true - ℓ act false then affLoss ℓ act a else affLoss ℓ act b := by
  unfold intervalUpperLoss
  have hsub : affLoss ℓ act a - affLoss ℓ act b = (a - b) * (ℓ act true - ℓ act false) :=
    affLoss_sub ℓ act a b
  split_ifs with hΔ
  · exact max_eq_right (by nlinarith)
  · exact max_eq_left (by nlinarith)

/-- Exact sign-splitting identity for realized loss minus predicted Knightian worst-case loss:
realized loss exceeds `intervalUpperLoss` ONLY via ask underestimation `(y - a)` (when slope `≥ 0`)
or bid overestimation `(b - y)` (when slope `< 0`)! -/
theorem affLoss_sub_intervalUpperLoss_eq {A : Type*} (ℓ : A → Bool → ℚ) (act : A) {b a : ℚ}
    (hba : b ≤ a) (y : ℚ) :
    affLoss ℓ act y - intervalUpperLoss ℓ act b a =
      if 0 ≤ ℓ act true - ℓ act false then
        (ℓ act true - ℓ act false) * (y - a)
      else
        (ℓ act false - ℓ act true) * (b - y) := by
  rw [intervalUpperLoss_eq_ite ℓ act hba]
  split_ifs
  · have h := affLoss_sub ℓ act y a; linarith
  · have h := affLoss_sub ℓ act y b; linarith

/-- Exact sign-splitting upper bound for predicted worst-case loss minus realized loss:
bounded by `L * (a - b)` plus pure one-sided bid/ask calibration residual! -/
theorem intervalUpperLoss_sub_affLoss_le {A : Type*} (ℓ : A → Bool → ℚ) (act : A) {L : ℚ}
    (hL : |ℓ act true - ℓ act false| ≤ L) {b a : ℚ} (hba : b ≤ a) (y : ℚ) :
    intervalUpperLoss ℓ act b a - affLoss ℓ act y ≤
      L * (a - b) +
      if 0 ≤ ℓ act true - ℓ act false then
        (ℓ act true - ℓ act false) * (b - y)
      else
        (ℓ act false - ℓ act true) * (y - a) := by
  rw [intervalUpperLoss_eq_ite ℓ act hba]
  have habs := abs_le.mp hL
  split_ifs with hΔ
  · have h := affLoss_sub ℓ act a y
    have hsplit : (a - y) * (ℓ act true - ℓ act false) =
        (ℓ act true - ℓ act false) * (a - b) + (ℓ act true - ℓ act false) * (b - y) := by ring
    have hmul : (ℓ act true - ℓ act false) * (a - b) ≤ L * (a - b) :=
      mul_le_mul_of_nonneg_right habs.2 (sub_nonneg.mpr hba)
    linarith
  · have h := affLoss_sub ℓ act b y
    have hsplit : (b - y) * (ℓ act true - ℓ act false) =
        (ℓ act false - ℓ act true) * (a - b) + (ℓ act false - ℓ act true) * (y - a) := by ring
    have hmul : (ℓ act false - ℓ act true) * (a - b) ≤ L * (a - b) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hba)
    linarith

/-- `intervalUpperLoss` is `L`-Lipschitz in `(b, a)` under the `L∞` endpoint distance. -/
theorem intervalUpperLoss_sub_le {A : Type*} (ℓ : A → Bool → ℚ) (act : A) {L : ℚ}
    (hL : |ℓ act true - ℓ act false| ≤ L) {b₁ a₁ b₂ a₂ ε : ℚ}
    (hb : |b₁ - b₂| ≤ ε) (ha : |a₁ - a₂| ≤ ε) :
    intervalUpperLoss ℓ act b₁ a₁ - intervalUpperLoss ℓ act b₂ a₂ ≤ L * ε := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) hL
  have haff : ∀ x y : ℚ, |x - y| ≤ ε →
      affLoss ℓ act x - affLoss ℓ act y ≤ L * ε := fun x y hxy => by
    have hsub := affLoss_sub ℓ act x y
    have habs_mul : |affLoss ℓ act x - affLoss ℓ act y| ≤ L * ε := by
      rw [hsub, abs_mul]
      calc |x - y| * |ℓ act true - ℓ act false|
          ≤ ε * L := mul_le_mul hxy hL (abs_nonneg _) (le_trans (abs_nonneg _) hxy)
        _ = L * ε := by ring
    exact (abs_le.mp habs_mul).2
  unfold intervalUpperLoss
  have h1 : affLoss ℓ act b₁ ≤ max (affLoss ℓ act b₂) (affLoss ℓ act a₂) + L * ε := by
    have := haff b₁ b₂ hb
    have := le_max_left (affLoss ℓ act b₂) (affLoss ℓ act a₂)
    linarith
  have h2 : affLoss ℓ act a₁ ≤ max (affLoss ℓ act b₂) (affLoss ℓ act a₂) + L * ε := by
    have := haff a₁ a₂ ha
    have := le_max_right (affLoss ℓ act b₂) (affLoss ℓ act a₂)
    linarith
  linarith [max_le h1 h2]

/-- Conservative Knightian minimax-optimal action at Bid-Ask interval `[b, a]` for loss `ℓ`. -/
def IsInfraMinimaxAct {A : Type*} (ℓ : A → Bool → ℚ) (b a : ℚ) (aStar : A) : Prop :=
  ∀ act : A, intervalUpperLoss ℓ aStar b a ≤ intervalUpperLoss ℓ act b a

theorem exists_infraMinimaxAct {A : Type*} [Finite A] [Nonempty A]
    (ℓ : A → Bool → ℚ) (b a : ℚ) :
    ∃ aStar : A, IsInfraMinimaxAct ℓ b a aStar := by
  let _ := Fintype.ofFinite A
  obtain ⟨aStar, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun act : A => intervalUpperLoss ℓ act b a)
      Finset.univ_nonempty
  exact ⟨aStar, fun act => hmin act (Finset.mem_univ act)⟩

/-- Knightian minimax safety benchmark value `min_{act : A} intervalUpperLoss ℓ act b a`. -/
def infraMinimaxVal {A : Type*} [Fintype A] [Nonempty A] (ℓ : A → Bool → ℚ) (b a : ℚ) : ℚ :=
  finMin (fun act : A => intervalUpperLoss ℓ act b a)

theorem infraMinimaxVal_le {A : Type*} [Fintype A] [Nonempty A]
    (ℓ : A → Bool → ℚ) (b a : ℚ) (act : A) :
    infraMinimaxVal ℓ b a ≤ intervalUpperLoss ℓ act b a :=
  finMin_le (fun u : A => intervalUpperLoss ℓ u b a) act

end IntervalLoss

/-! ## §2 One-Sided Bid-Ask Multicalibration & Universal Safety + Optimality Unlock -/

section BidAskMulticalibration

/-- 2D product tent partition weight `tentWeight m k_b b * tentWeight m k_a a` on `[0, 1]²`. -/
def bidAskTent (m : ℕ) (k_b k_a : Fin (m + 2)) (b a : ℚ) : ℚ :=
  tentWeight m k_b b * tentWeight m k_a a

theorem bidAskTent_nonneg (m : ℕ) (k_b k_a : Fin (m + 2)) (b a : ℚ) :
    0 ≤ bidAskTent m k_b k_a b a :=
  mul_nonneg (tentWeight_nonneg m k_b b) (tentWeight_nonneg m k_a a)

theorem bidAskTent_le_one (m : ℕ) (k_b k_a : Fin (m + 2)) (b a : ℚ) :
    bidAskTent m k_b k_a b a ≤ 1 := by
  unfold bidAskTent
  calc tentWeight m k_b b * tentWeight m k_a a
      ≤ 1 * 1 := mul_le_mul (tentWeight_le_one m k_b b) (tentWeight_le_one m k_a a)
        (tentWeight_nonneg m k_a a) (by norm_num)
    _ = 1 := one_mul 1

theorem bidAskTent_sum_one (m : ℕ) {b a : ℚ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), bidAskTent m k_b k_a b a = 1 := by
  unfold bidAskTent
  simp_rw [← Finset.mul_sum, tentWeight_sum_one m ha0 ha1, mul_one]
  exact tentWeight_sum_one m hb0 hb1

theorem bidAskTent_sq_sum_le_one (m : ℕ) {b a : ℚ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), (bidAskTent m k_b k_a b a) ^ 2 ≤ 1 := by
  unfold bidAskTent
  have hfact :
      (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), (tentWeight m k_b b * tentWeight m k_a a) ^ 2) =
      (∑ k_b : Fin (m + 2), (tentWeight m k_b b) ^ 2) *
      (∑ k_a : Fin (m + 2), (tentWeight m k_a a) ^ 2) := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact]
  have hb_nn : 0 ≤ ∑ k_b : Fin (m + 2), (tentWeight m k_b b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha_nn : 0 ≤ ∑ k_a : Fin (m + 2), (tentWeight m k_a a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_le : ∑ k_b : Fin (m + 2), (tentWeight m k_b b) ^ 2 ≤ 1 :=
    tentWeight_sq_sum_le_one m hb0 hb1
  have ha_le : ∑ k_a : Fin (m + 2), (tentWeight m k_a a) ^ 2 ≤ 1 :=
    tentWeight_sq_sum_le_one m ha0 ha1
  nlinarith

/-- One-sided bid overestimation error on group `i` and 2D bin `(k_b, k_a)`:
positive when bid `b_t` systematically overestimates truth `y_t`. -/
def bidOverErr {ι : Type*} (m : ℕ) (g : ι → ℕ → ℚ) (b a y : ℕ → ℚ) (T : ℕ)
    (i : ι) (k_b k_a : Fin (m + 2)) : ℚ :=
  ∑ t : Fin T, g i t * bidAskTent m k_b k_a (b t) (a t) * (b t - y t)

/-- One-sided ask underestimation error on group `i` and 2D bin `(k_b, k_a)`:
positive when ask `a_t` systematically underestimates truth `y_t`. -/
def askUnderErr {ι : Type*} (m : ℕ) (g : ι → ℕ → ℚ) (b a y : ℕ → ℚ) (T : ℕ)
    (i : ι) (k_b k_a : Fin (m + 2)) : ℚ :=
  ∑ t : Fin T, g i t * bidAskTent m k_b k_a (b t) (a t) * (y t - a t)

/-- Aggregate one-sided Bid-Ask multicalibration error for group `i` across all 2D grid bins. -/
def bidAskCalL1 {ι : Type*} (m : ℕ) (g : ι → ℕ → ℚ) (b a y : ℕ → ℚ) (T : ℕ) (i : ι) : ℚ :=
  ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
    max (max (bidOverErr m g b a y T i k_b k_a) (askUnderErr m g b a y T i k_b k_a)) 0

theorem bidAskCalL1_nonneg {ι : Type*} (m : ℕ) (g : ι → ℕ → ℚ) (b a y : ℕ → ℚ) (T : ℕ) (i : ι) :
    0 ≤ bidAskCalL1 m g b a y T i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Expected realized loss of a grid-based conservative minimax decision rule
`br : Fin (m + 2) → Fin (m + 2) → A` randomized by the 2D tent partition `bidAskTent`. -/
def infraOmniLoss {A : Type*} (ℓ : A → Bool → ℚ) (m : ℕ) (br : Fin (m + 2) → Fin (m + 2) → A)
    (b a y : ℚ) : ℚ :=
  ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
    bidAskTent m k_b k_a b a * affLoss ℓ (br k_b k_a) y

/-- Single-round discretization inequality for `infraOmniLoss`: on any round with `b ≤ a`,
for EVERY `act' : A`, the tent-weighted upper loss of `br k_b k_a` is at most
`intervalUpperLoss ℓ act' b a + 2 * L / (m + 1)`. -/
theorem bidAskTent_upperLoss_le {A : Type*} (ℓ : A → Bool → ℚ) {L : ℚ}
    (hL : ∀ act : A, |ℓ act true - ℓ act false| ≤ L)
    (br : Fin (m + 2) → Fin (m + 2) → A)
    (hbr : ∀ k_b k_a, IsInfraMinimaxAct ℓ (gridPt m k_b) (gridPt m k_a) (br k_b k_a))
    {b a : ℚ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) (act' : A) :
    ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
      bidAskTent m k_b k_a b a * intervalUpperLoss ℓ (br k_b k_a) b a ≤
      intervalUpperLoss ℓ act' b a + 2 * L / (m + 1 : ℚ) := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL act')
  have hmpos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hterm : ∀ k_b k_a : Fin (m + 2),
      bidAskTent m k_b k_a b a * intervalUpperLoss ℓ (br k_b k_a) b a ≤
        bidAskTent m k_b k_a b a * (intervalUpperLoss ℓ act' b a + 2 * L / (m + 1 : ℚ)) :=
    fun k_b k_a => by
      by_cases hpos : 0 < bidAskTent m k_b k_a b a
      · have hpos_b : 0 < tentWeight m k_b b := by
          by_contra hnb
          have h0 : tentWeight m k_b b = 0 :=
            le_antisymm (not_lt.mp hnb) (tentWeight_nonneg m k_b b)
          unfold bidAskTent at hpos; rw [h0, zero_mul] at hpos; linarith
        have hpos_a : 0 < tentWeight m k_a a := by
          by_contra hna
          have h0 : tentWeight m k_a a = 0 :=
            le_antisymm (not_lt.mp hna) (tentWeight_nonneg m k_a a)
          unfold bidAskTent at hpos; rw [h0, mul_zero] at hpos; linarith
        have hdb : |b - gridPt m k_b| ≤ 1 / (m + 1 : ℚ) :=
          abs_sub_gridPt_le_of_tentWeight_pos hpos_b
        have hda : |a - gridPt m k_a| ≤ 1 / (m + 1 : ℚ) :=
          abs_sub_gridPt_le_of_tentWeight_pos hpos_a
        have h1 : intervalUpperLoss ℓ (br k_b k_a) b a -
            intervalUpperLoss ℓ (br k_b k_a) (gridPt m k_b) (gridPt m k_a) ≤
            L * (1 / (m + 1 : ℚ)) :=
          intervalUpperLoss_sub_le ℓ (br k_b k_a) (hL _) hdb hda
        have h2 : intervalUpperLoss ℓ (br k_b k_a) (gridPt m k_b) (gridPt m k_a) ≤
            intervalUpperLoss ℓ act' (gridPt m k_b) (gridPt m k_a) :=
          hbr k_b k_a act'
        have hdb' : |gridPt m k_b - b| ≤ 1 / (m + 1 : ℚ) := by rwa [abs_sub_comm]
        have hda' : |gridPt m k_a - a| ≤ 1 / (m + 1 : ℚ) := by rwa [abs_sub_comm]
        have h3 : intervalUpperLoss ℓ act' (gridPt m k_b) (gridPt m k_a) -
            intervalUpperLoss ℓ act' b a ≤ L * (1 / (m + 1 : ℚ)) :=
          intervalUpperLoss_sub_le ℓ act' (hL _) hdb' hda'
        have hcomb : intervalUpperLoss ℓ (br k_b k_a) b a ≤
            intervalUpperLoss ℓ act' b a + 2 * L / (m + 1 : ℚ) := by
          have : L * (1 / (m + 1 : ℚ)) + L * (1 / (m + 1 : ℚ)) = 2 * L / (m + 1 : ℚ) := by ring
          linarith
        exact mul_le_mul_of_nonneg_left hcomb (le_of_lt hpos)
      · have h0 : bidAskTent m k_b k_a b a = 0 :=
          le_antisymm (not_lt.mp hpos) (bidAskTent_nonneg m k_b k_a b a)
        rw [h0, zero_mul, zero_mul]
  calc ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
        bidAskTent m k_b k_a b a * intervalUpperLoss ℓ (br k_b k_a) b a
      ≤ ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
          bidAskTent m k_b k_a b a * (intervalUpperLoss ℓ act' b a + 2 * L / (m + 1 : ℚ)) :=
        Finset.sum_le_sum fun k_b _ => Finset.sum_le_sum fun k_a _ => hterm k_b k_a
    _ = (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), bidAskTent m k_b k_a b a) *
          (intervalUpperLoss ℓ act' b a + 2 * L / (m + 1 : ℚ)) := by
        simp_rw [← Finset.sum_mul]
    _ = intervalUpperLoss ℓ act' b a + 2 * L / (m + 1 : ℚ) := by
        rw [bidAskTent_sum_one m hb0 (le_trans hba ha1) (le_trans hb0 hba) ha1, one_mul]

/-- **FLAGSHIP THEOREM 1 — UNIVERSAL KNIGHTIAN SAFETY FLOOR
(`infraOmni_universal_safety_floor_rat`)**:
For EVERY Bid-Ask predictor `(b, a)` (`0 ≤ b_t ≤ a_t ≤ 1`), EVERY finite action space `A`, EVERY
`L`-Lipschitz loss `ℓ : A → Bool → ℚ`, EVERY grid minimax rule `br`, and EVERY group `i : ι`
**SIMULTANEOUSLY** (ZERO `|A|` factor!):
realized loss is bounded above by the exact Knightian minimax safety floor
`∑ g_i(t) * infraMinimaxVal ℓ (b t) (a t)` plus `(2 * L / (m + 1)) * T + L * bidAskCalL1(i)`!
In particular, for EVERY fixed safe action `a_safe`, realized loss NEVER exceeds
`∑ g_i(t) * intervalUpperLoss ℓ a_safe (b t) (a t) + (2 * L / (m + 1)) * T + L * bidAskCalL1(i)`! -/
theorem infraOmni_universal_safety_floor_rat {ι A : Type*} [Fintype A] [Nonempty A]
    (m : ℕ) (g : ι → ℕ → ℚ) (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    (b a y : ℕ → ℚ) (hba : ∀ t, 0 ≤ b t ∧ b t ≤ a t ∧ a t ≤ 1)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ act : A, |ℓ act true - ℓ act false| ≤ L)
    (br : Fin (m + 2) → Fin (m + 2) → A)
    (hbr : ∀ k_b k_a, IsInfraMinimaxAct ℓ (gridPt m k_b) (gridPt m k_a) (br k_b k_a))
    (T : ℕ) (i : ι) :
    (∑ t : Fin T, g i t * infraOmniLoss ℓ m br (b t) (a t) (y t)) ≤
      (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) +
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      L * bidAskCalL1 m g b a y T i := by
  obtain ⟨act₀⟩ := ‹Nonempty A›
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL act₀)
  -- Split `infraOmniLoss` into predicted worst-case upper loss + one-sided calibration residual:
  have hdecomp :
      (∑ t : Fin T, g i t * infraOmniLoss ℓ m br (b t) (a t) (y t)) =
      (∑ t : Fin T, g i t *
        (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
          bidAskTent m k_b k_a (b t) (a t) * intervalUpperLoss ℓ (br k_b k_a) (b t) (a t))) +
      (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
        if 0 ≤ ℓ (br k_b k_a) true - ℓ (br k_b k_a) false then
          (ℓ (br k_b k_a) true - ℓ (br k_b k_a) false) * askUnderErr m g b a y T i k_b k_a
        else
          (ℓ (br k_b k_a) false - ℓ (br k_b k_a) true) * bidOverErr m g b a y T i k_b k_a) := by
    have hres_clean :
        (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
          if 0 ≤ ℓ (br k_b k_a) true - ℓ (br k_b k_a) false then
            (ℓ (br k_b k_a) true - ℓ (br k_b k_a) false) * askUnderErr m g b a y T i k_b k_a
          else
            (ℓ (br k_b k_a) false - ℓ (br k_b k_a) true) * bidOverErr m g b a y T i k_b k_a) =
        ∑ t : Fin T, g i t *
          (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
            bidAskTent m k_b k_a (b t) (a t) *
              (affLoss ℓ (br k_b k_a) (y t) - intervalUpperLoss ℓ (br k_b k_a) (b t) (a t))) := by
      have hinner : ∀ k_b k_a : Fin (m + 2),
          (if 0 ≤ ℓ (br k_b k_a) true - ℓ (br k_b k_a) false then
            (ℓ (br k_b k_a) true - ℓ (br k_b k_a) false) * askUnderErr m g b a y T i k_b k_a
          else
            (ℓ (br k_b k_a) false - ℓ (br k_b k_a) true) * bidOverErr m g b a y T i k_b k_a) =
          ∑ t : Fin T, g i t * bidAskTent m k_b k_a (b t) (a t) *
            (affLoss ℓ (br k_b k_a) (y t) - intervalUpperLoss ℓ (br k_b k_a) (b t) (a t)) :=
        fun k_b k_a => by
          unfold askUnderErr bidOverErr
          split_ifs with hΔ
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [affLoss_sub_intervalUpperLoss_eq ℓ (br k_b k_a) (hba t).2.1 (y t)]
            simp only [hΔ, ↓reduceIte]
            ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [affLoss_sub_intervalUpperLoss_eq ℓ (br k_b k_a) (hba t).2.1 (y t)]
            simp only [ite_eq_right_iff.mpr (fun h => absurd h hΔ)]
            ring
      simp_rw [hinner]
      calc ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), ∑ t : Fin T,
              g i t * bidAskTent m k_b k_a (b t) (a t) *
                (affLoss ℓ (br k_b k_a) (y t) - intervalUpperLoss ℓ (br k_b k_a) (b t) (a t))
          = ∑ k_b : Fin (m + 2), ∑ t : Fin T, ∑ k_a : Fin (m + 2),
              g i t * bidAskTent m k_b k_a (b t) (a t) *
                (affLoss ℓ (br k_b k_a) (y t) - intervalUpperLoss ℓ (br k_b k_a) (b t) (a t)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ t : Fin T, ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
              g i t * bidAskTent m k_b k_a (b t) (a t) *
                (affLoss ℓ (br k_b k_a) (y t) - intervalUpperLoss ℓ (br k_b k_a) (b t) (a t)) :=
            Finset.sum_comm
        _ = ∑ t : Fin T, g i t *
              (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
                bidAskTent m k_b k_a (b t) (a t) *
                  (affLoss ℓ (br k_b k_a) (y t) - intervalUpperLoss ℓ (br k_b k_a) (b t) (a t))) :=
            Finset.sum_congr rfl fun t _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k_b _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k_a _ => by ring
    rw [hres_clean, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_add]
    congr 1
    unfold infraOmniLoss
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k_b _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k_a _ => by ring
  -- Part A: bound the predicted worst-case upper loss by `infraMinimaxVal + 2L/(m+1)`!
  have hpartA :
      (∑ t : Fin T, g i t *
        (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
          bidAskTent m k_b k_a (b t) (a t) * intervalUpperLoss ℓ (br k_b k_a) (b t) (a t))) ≤
      (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) +
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) := by
    have hstep : ∀ t : Fin T,
        g i t * (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
          bidAskTent m k_b k_a (b t) (a t) * intervalUpperLoss ℓ (br k_b k_a) (b t) (a t)) ≤
        g i t * infraMinimaxVal ℓ (b t) (a t) + 2 * L / (m + 1 : ℚ) := fun t => by
      obtain ⟨aMin, haMin⟩ := finMin_exists (fun act : A => intervalUpperLoss ℓ act (b t) (a t))
      have hdisc := bidAskTent_upperLoss_le ℓ hL br hbr
        (hba t).1 (hba t).2.1 (hba t).2.2 aMin
      unfold infraMinimaxVal
      rw [haMin]
      have hgi0 : 0 ≤ g i t := (hg i t).1
      have hgi1 : g i t ≤ 1 := (hg i t).2
      have h2L : 0 ≤ 2 * L / (m + 1 : ℚ) := div_nonneg (by linarith) (by positivity)
      calc g i t * (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
              bidAskTent m k_b k_a (b t) (a t) * intervalUpperLoss ℓ (br k_b k_a) (b t) (a t))
          ≤ g i t * (intervalUpperLoss ℓ aMin (b t) (a t) + 2 * L / (m + 1 : ℚ)) :=
            mul_le_mul_of_nonneg_left hdisc hgi0
        _ = g i t * intervalUpperLoss ℓ aMin (b t) (a t) + g i t * (2 * L / (m + 1 : ℚ)) := by
            ring
        _ ≤ g i t * intervalUpperLoss ℓ aMin (b t) (a t) + 2 * L / (m + 1 : ℚ) := by
            nlinarith
    calc ∑ t : Fin T, g i t * (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
            bidAskTent m k_b k_a (b t) (a t) * intervalUpperLoss ℓ (br k_b k_a) (b t) (a t))
        ≤ ∑ t : Fin T, (g i t * infraMinimaxVal ℓ (b t) (a t) + 2 * L / (m + 1 : ℚ)) :=
          Finset.sum_le_sum fun t _ => hstep t
      _ = (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) +
            (2 * L / (m + 1 : ℚ)) * (T : ℚ) := by
          rw [Finset.sum_add_distrib]
          simp [mul_comm]
  -- Part B: bound the calibration residual by `L * bidAskCalL1`!
  have hpartB :
      (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
        if 0 ≤ ℓ (br k_b k_a) true - ℓ (br k_b k_a) false then
          (ℓ (br k_b k_a) true - ℓ (br k_b k_a) false) * askUnderErr m g b a y T i k_b k_a
        else
          (ℓ (br k_b k_a) false - ℓ (br k_b k_a) true) * bidOverErr m g b a y T i k_b k_a) ≤
      L * bidAskCalL1 m g b a y T i := by
    unfold bidAskCalL1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k_b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k_a _ => ?_
    have habs := abs_le.mp (hL (br k_b k_a))
    set M := max (max (bidOverErr m g b a y T i k_b k_a) (askUnderErr m g b a y T i k_b k_a)) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hMb : bidOverErr m g b a y T i k_b k_a ≤ M :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hMa : askUnderErr m g b a y T i k_b k_a ≤ M :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    split_ifs with hΔ
    · have h1 : (ℓ (br k_b k_a) true - ℓ (br k_b k_a) false) * askUnderErr m g b a y T i k_b k_a ≤
          (ℓ (br k_b k_a) true - ℓ (br k_b k_a) false) * M :=
        mul_le_mul_of_nonneg_left hMa hΔ
      have h2 : (ℓ (br k_b k_a) true - ℓ (br k_b k_a) false) * M ≤ L * M :=
        mul_le_mul_of_nonneg_right habs.2 hM0
      linarith
    · have hneg : 0 ≤ ℓ (br k_b k_a) false - ℓ (br k_b k_a) true := by linarith
      have h1 : (ℓ (br k_b k_a) false - ℓ (br k_b k_a) true) * bidOverErr m g b a y T i k_b k_a ≤
          (ℓ (br k_b k_a) false - ℓ (br k_b k_a) true) * M :=
        mul_le_mul_of_nonneg_left hMb hneg
      have h2 : (ℓ (br k_b k_a) false - ℓ (br k_b k_a) true) * M ≤ L * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM0
      linarith
  linarith

/-- **FLAGSHIP THEOREM 2 — UNIVERSAL SPREAD-ADAPTIVE OPTIMALITY UNLOCK
(`infraOmni_universal_optimality_unlock_rat`)**:
Simultaneously for EVERY downstream `L`-Lipschitz loss `ℓ`, EVERY grid minimax rule `br`,
EVERY group `i : ι`, and EVERY fixed comparator action `aStar : A`:
`∑ g_i(t) * (infraOmniLoss - affLoss ℓ aStar (y t)) ≤ L * ∑ g_i(t) * (a t - b t) +`
`(2 * L / (m + 1)) * T + 2 * L * bidAskCalL1(i)`!
On any subgroup `i` where the Bid-Ask spread shrinks (`∑ g_i(t) * (a t - b t) = o(T)`), full
omniprediction optimality automatically unlocks while uncertain subgroups retain full Knightian
catastrophe protection! -/
theorem infraOmni_universal_optimality_unlock_rat {ι A : Type*} [Finite A] [Nonempty A]
    (m : ℕ) (g : ι → ℕ → ℚ) (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    (b a y : ℕ → ℚ) (hba : ∀ t, 0 ≤ b t ∧ b t ≤ a t ∧ a t ≤ 1)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ act : A, |ℓ act true - ℓ act false| ≤ L)
    (br : Fin (m + 2) → Fin (m + 2) → A)
    (hbr : ∀ k_b k_a, IsInfraMinimaxAct ℓ (gridPt m k_b) (gridPt m k_a) (br k_b k_a))
    (T : ℕ) (i : ι) (aStar : A) :
    (∑ t : Fin T, g i t * (infraOmniLoss ℓ m br (b t) (a t) (y t) - affLoss ℓ aStar (y t))) ≤
      L * (∑ t : Fin T, g i t * (a t - b t)) +
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      2 * L * bidAskCalL1 m g b a y T i := by
  let _ := Fintype.ofFinite A
  have hsafe := infraOmni_universal_safety_floor_rat m g hg b a y hba ℓ hL br hbr T i
  -- Bound `∑ g_i(t) * (infraMinimaxVal - affLoss ℓ aStar (y t))`:
  have hcomp :
      (∑ t : Fin T, g i t * (infraMinimaxVal ℓ (b t) (a t) - affLoss ℓ aStar (y t))) ≤
      L * (∑ t : Fin T, g i t * (a t - b t)) + L * bidAskCalL1 m g b a y T i := by
    have hstep : ∀ t : Fin T,
        g i t * (infraMinimaxVal ℓ (b t) (a t) - affLoss ℓ aStar (y t)) ≤
        g i t * (L * (a t - b t)) +
          g i t * (if 0 ≤ ℓ aStar true - ℓ aStar false then
            (ℓ aStar true - ℓ aStar false) * (b t - y t)
          else
            (ℓ aStar false - ℓ aStar true) * (y t - a t)) := fun t => by
      have hmin : infraMinimaxVal ℓ (b t) (a t) ≤ intervalUpperLoss ℓ aStar (b t) (a t) :=
        infraMinimaxVal_le ℓ (b t) (a t) aStar
      have hup := intervalUpperLoss_sub_affLoss_le ℓ aStar (hL aStar) (hba t).2.1 (y t)
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        infraMinimaxVal ℓ (b t) (a t) - affLoss ℓ aStar (y t) ≤
          L * (a t - b t) +
          if 0 ≤ ℓ aStar true - ℓ aStar false then
            (ℓ aStar true - ℓ aStar false) * (b t - y t)
          else
            (ℓ aStar false - ℓ aStar true) * (y t - a t)) (hg i t).1
      linarith
    have hsum1 :
        (∑ t : Fin T, g i t * (infraMinimaxVal ℓ (b t) (a t) - affLoss ℓ aStar (y t))) ≤
        L * (∑ t : Fin T, g i t * (a t - b t)) +
        ∑ t : Fin T, g i t * (if 0 ≤ ℓ aStar true - ℓ aStar false then
          (ℓ aStar true - ℓ aStar false) * (b t - y t)
        else
          (ℓ aStar false - ℓ aStar true) * (y t - a t)) := by
      calc ∑ t : Fin T, g i t * (infraMinimaxVal ℓ (b t) (a t) - affLoss ℓ aStar (y t))
          ≤ ∑ t : Fin T, (g i t * (L * (a t - b t)) +
              g i t * (if 0 ≤ ℓ aStar true - ℓ aStar false then
                (ℓ aStar true - ℓ aStar false) * (b t - y t)
              else
                (ℓ aStar false - ℓ aStar true) * (y t - a t))) :=
            Finset.sum_le_sum fun t _ => hstep t
        _ = (∑ t : Fin T, g i t * (L * (a t - b t))) +
            ∑ t : Fin T, g i t * (if 0 ≤ ℓ aStar true - ℓ aStar false then
              (ℓ aStar true - ℓ aStar false) * (b t - y t)
            else
              (ℓ aStar false - ℓ aStar true) * (y t - a t)) := Finset.sum_add_distrib
        _ = L * (∑ t : Fin T, g i t * (a t - b t)) + _ := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    -- Expand the second term via `bidAskTent_sum_one` into `bidOverErr` / `askUnderErr`:
    have hsum2 :
        (∑ t : Fin T, g i t * (if 0 ≤ ℓ aStar true - ℓ aStar false then
          (ℓ aStar true - ℓ aStar false) * (b t - y t)
        else
          (ℓ aStar false - ℓ aStar true) * (y t - a t))) ≤
        L * bidAskCalL1 m g b a y T i := by
      have habs := abs_le.mp (hL aStar)
      have hexp : ∀ z : ℕ → ℚ,
          (∑ t : Fin T, g i t * z t) =
          ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
            ∑ t : Fin T, g i t * bidAskTent m k_b k_a (b t) (a t) * z t := fun z => by
        have h1 : (∑ t : Fin T, g i t * z t) =
            ∑ t : Fin T, ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
              g i t * bidAskTent m k_b k_a (b t) (a t) * z t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hone := bidAskTent_sum_one m (hba t).1 (le_trans (hba t).2.1 (hba t).2.2)
            (le_trans (hba t).1 (hba t).2.1) (hba t).2.2
          have hf : (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
              g i t * bidAskTent m k_b k_a (b t) (a t) * z t) =
              (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), bidAskTent m k_b k_a (b t) (a t)) *
              (g i t * z t) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k_b _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k_a _ => by ring
          rw [hf, hone, one_mul]
        rw [h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      split_ifs with hΔ
      · have heq : (∑ t : Fin T, g i t * ((ℓ aStar true - ℓ aStar false) * (b t - y t))) =
            (ℓ aStar true - ℓ aStar false) *
              ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), bidOverErr m g b a y T i k_b k_a := by
          unfold bidOverErr
          rw [← hexp (fun t => b t - y t), Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [heq]
        unfold bidAskCalL1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k_b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k_a _ => ?_
        set M := max (max (bidOverErr m g b a y T i k_b k_a) (askUnderErr m g b a y T i k_b k_a)) 0
        have hM0 : 0 ≤ M := le_max_right _ _
        have hMb : bidOverErr m g b a y T i k_b k_a ≤ M :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        calc (ℓ aStar true - ℓ aStar false) * bidOverErr m g b a y T i k_b k_a
            ≤ (ℓ aStar true - ℓ aStar false) * M := mul_le_mul_of_nonneg_left hMb hΔ
          _ ≤ L * M := mul_le_mul_of_nonneg_right habs.2 hM0
      · have hneg : 0 ≤ ℓ aStar false - ℓ aStar true := by linarith
        have heq : (∑ t : Fin T, g i t * ((ℓ aStar false - ℓ aStar true) * (y t - a t))) =
            (ℓ aStar false - ℓ aStar true) *
              ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), askUnderErr m g b a y T i k_b k_a := by
          unfold askUnderErr
          rw [← hexp (fun t => y t - a t), Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [heq]
        unfold bidAskCalL1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k_b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k_a _ => ?_
        set M := max (max (bidOverErr m g b a y T i k_b k_a) (askUnderErr m g b a y T i k_b k_a)) 0
        have hM0 : 0 ≤ M := le_max_right _ _
        have hMa : askUnderErr m g b a y T i k_b k_a ≤ M :=
          le_trans (le_max_right _ _) (le_max_left _ _)
        calc (ℓ aStar false - ℓ aStar true) * askUnderErr m g b a y T i k_b k_a
            ≤ (ℓ aStar false - ℓ aStar true) * M := mul_le_mul_of_nonneg_left hMa hneg
          _ ≤ L * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    linarith
  have hsub_eq :
      (∑ t : Fin T, g i t * (infraOmniLoss ℓ m br (b t) (a t) (y t) - affLoss ℓ aStar (y t))) =
      (∑ t : Fin T, g i t * infraOmniLoss ℓ m br (b t) (a t) (y t)) -
        (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) +
        (∑ t : Fin T, g i t * (infraMinimaxVal ℓ (b t) (a t) - affLoss ℓ aStar (y t))) := by
    have h1 : (∑ t : Fin T, g i t * (infraMinimaxVal ℓ (b t) (a t) - affLoss ℓ aStar (y t))) =
        (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) -
        (∑ t : Fin T, g i t * affLoss ℓ aStar (y t)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    have h2 : (∑ t : Fin T, g i t *
          (infraOmniLoss ℓ m br (b t) (a t) (y t) - affLoss ℓ aStar (y t))) =
        (∑ t : Fin T, g i t * infraOmniLoss ℓ m br (b t) (a t) (y t)) -
        (∑ t : Fin T, g i t * affLoss ℓ aStar (y t)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    linarith
  linarith

end BidAskMulticalibration

/-! ## §3 Computable `ℚ`-Exact Online Bid-Ask Omnipredictor -/

section ComputableBidAskOmni

/-- Symmetric clamped bid around center `p` with target spread `w`: `max 0 (p - w / 2)`. -/
def bidOf (w p : ℚ) : ℚ := max 0 (p - w / 2)

/-- Symmetric clamped ask around center `p` with target spread `w`: `min 1 (p + w / 2)`. -/
def askOf (w p : ℚ) : ℚ := min 1 (p + w / 2)

theorem bidOf_bounds {w p : ℚ} (hw0 : 0 ≤ w) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bidOf w p ∧ bidOf w p ≤ p ∧ bidOf w p ≤ 1 := by
  unfold bidOf
  refine ⟨le_max_left _ _, max_le hp0 (by linarith), max_le (by norm_num) (by linarith)⟩

theorem askOf_bounds {w p : ℚ} (hw0 : 0 ≤ w) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ askOf w p ∧ p ≤ askOf w p ∧ askOf w p ≤ 1 := by
  unfold askOf
  refine ⟨le_min (by norm_num) (by linarith), le_min hp1 (by linarith), min_le_left _ _⟩

theorem askOf_sub_bidOf_le (w p : ℚ) :
    askOf w p - bidOf w p ≤ w := by
  unfold askOf bidOf
  have h1 : min 1 (p + w / 2) ≤ p + w / 2 := min_le_right _ _
  have h2 : p - w / 2 ≤ max 0 (p - w / 2) := le_max_right _ _
  linarith

theorem bidOf_lip (w : ℚ) : IsLipschitzOnUnit (bidOf w) 1 := by
  intro p q _ _ _ _
  unfold bidOf
  have h := Rati.LogicalInduction.ReflectiveOracle.abs_max_zero_sub_le (p - w / 2) (q - w / 2)
  have hsub : (p - w / 2) - (q - w / 2) = p - q := by ring
  rw [hsub] at h
  linarith

theorem askOf_lip (w : ℚ) : IsLipschitzOnUnit (askOf w) 1 := by
  intro p q _ _ _ _
  unfold askOf
  have hmin : ∀ x y : ℚ, |min 1 x - min 1 y| ≤ |x - y| := fun x y => by
    rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have h := hmin (p + w / 2) (q + w / 2)
  have hsub : (p + w / 2) - (q + w / 2) = p - q := by ring
  rw [hsub] at h
  linarith

/-- 2D Bid-Ask multicalibration critic bank indexed by `(i, k_b, k_a)`. -/
def bidAskOmniCritic {ι : Type*} (m : ℕ) (g : ι → ℕ → ℚ) (w : ℕ → ℚ)
    (idx : ι × Fin (m + 2) × Fin (m + 2)) (t : ℕ) (p : ℚ) : ℚ :=
  g idx.1 t * bidAskTent m idx.2.1 idx.2.2 (bidOf (w t) p) (askOf (w t) p)

theorem bidAskOmniCritic_lip {ι : Type*} (m : ℕ) (g : ι → ℕ → ℚ)
    (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) (w : ℕ → ℚ) (hw : ∀ t, 0 ≤ w t)
    (idx : ι × Fin (m + 2) × Fin (m + 2)) (t : ℕ) :
    IsLipschitzOnUnit (bidAskOmniCritic m g w idx t) (2 * (m + 1 : ℚ)) := by
  intro p q hp0 hp1 hq0 hq1
  unfold bidAskOmniCritic bidAskTent
  have hb_p := bidOf_bounds (hw t) hp0 hp1
  have hb_q := bidOf_bounds (hw t) hq0 hq1
  have ha_p := askOf_bounds (hw t) hp0 hp1
  have ha_q := askOf_bounds (hw t) hq0 hq1
  have htb : |tentWeight m idx.2.1 (bidOf (w t) p) - tentWeight m idx.2.1 (bidOf (w t) q)| ≤
      (m + 1 : ℚ) * |p - q| := by
    have h1 := tentWeight_lip m idx.2.1 (bidOf (w t) p) (bidOf (w t) q)
      hb_p.1 hb_p.2.2 hb_q.1 hb_q.2.2
    have h2 := bidOf_lip (w t) p q hp0 hp1 hq0 hq1
    have hm0 : (0 : ℚ) ≤ (m + 1 : ℚ) := by positivity
    calc |tentWeight m idx.2.1 (bidOf (w t) p) - tentWeight m idx.2.1 (bidOf (w t) q)|
        ≤ (m + 1 : ℚ) * |bidOf (w t) p - bidOf (w t) q| := h1
      _ ≤ (m + 1 : ℚ) * (1 * |p - q|) := mul_le_mul_of_nonneg_left h2 hm0
      _ = (m + 1 : ℚ) * |p - q| := by ring
  have hta : |tentWeight m idx.2.2 (askOf (w t) p) - tentWeight m idx.2.2 (askOf (w t) q)| ≤
      (m + 1 : ℚ) * |p - q| := by
    have h1 := tentWeight_lip m idx.2.2 (askOf (w t) p) (askOf (w t) q)
      ha_p.1 ha_p.2.2 ha_q.1 ha_q.2.2
    have h2 := askOf_lip (w t) p q hp0 hp1 hq0 hq1
    have hm0 : (0 : ℚ) ≤ (m + 1 : ℚ) := by positivity
    calc |tentWeight m idx.2.2 (askOf (w t) p) - tentWeight m idx.2.2 (askOf (w t) q)|
        ≤ (m + 1 : ℚ) * |askOf (w t) p - askOf (w t) q| := h1
      _ ≤ (m + 1 : ℚ) * (1 * |p - q|) := mul_le_mul_of_nonneg_left h2 hm0
      _ = (m + 1 : ℚ) * |p - q| := by ring
  set u₁ := tentWeight m idx.2.1 (bidOf (w t) p)
  set u₂ := tentWeight m idx.2.1 (bidOf (w t) q)
  set v₁ := tentWeight m idx.2.2 (askOf (w t) p)
  set v₂ := tentWeight m idx.2.2 (askOf (w t) q)
  have huv : |u₁ * v₁ - u₂ * v₂| ≤ 2 * (m + 1 : ℚ) * |p - q| := by
    have hid : u₁ * v₁ - u₂ * v₂ = (u₁ - u₂) * v₁ + u₂ * (v₁ - v₂) := by ring
    rw [hid]
    have htri := abs_add_le ((u₁ - u₂) * v₁) (u₂ * (v₁ - v₂))
    rw [abs_mul, abs_mul] at htri
    have hv1 : |v₁| ≤ 1 := by
      rw [abs_of_nonneg (tentWeight_nonneg _ _ _)]; exact tentWeight_le_one _ _ _
    have hu2 : |u₂| ≤ 1 := by
      rw [abs_of_nonneg (tentWeight_nonneg _ _ _)]; exact tentWeight_le_one _ _ _
    have h1 : |u₁ - u₂| * |v₁| ≤ |u₁ - u₂| := by nlinarith [abs_nonneg (u₁ - u₂), abs_nonneg v₁]
    have h2 : |u₂| * |v₁ - v₂| ≤ |v₁ - v₂| := by nlinarith [abs_nonneg u₂, abs_nonneg (v₁ - v₂)]
    linarith
  have hgi0 : 0 ≤ g idx.1 t := (hg idx.1 t).1
  have hgi1 : g idx.1 t ≤ 1 := (hg idx.1 t).2
  have hpull : g idx.1 t * (u₁ * v₁) - g idx.1 t * (u₂ * v₂) = g idx.1 t * (u₁ * v₁ - u₂ * v₂) := by
    ring
  rw [hpull, abs_mul, abs_of_nonneg hgi0]
  have hnn : 0 ≤ |u₁ * v₁ - u₂ * v₂| := abs_nonneg _
  nlinarith

/-- Computable center forecast sequence of the online Bid-Ask omnipredictor. -/
def bidAskDefCenter {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → ℕ → ℚ) (w : ℕ → ℚ)
    (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  defensiveForecastSeq (bidAskOmniCritic m g w) (2 * (m + 1 : ℚ)) adv t

/-- Computable bid sequence `b_t = bidOf (w t) (p_t)` of the online Bid-Ask omnipredictor. -/
def bidAskDefBid {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → ℕ → ℚ) (w : ℕ → ℚ)
    (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  bidOf (w t) (bidAskDefCenter m g w adv t)

/-- Computable ask sequence `a_t = askOf (w t) (p_t)` of the online Bid-Ask omnipredictor. -/
def bidAskDefAsk {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → ℕ → ℚ) (w : ℕ → ℚ)
    (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  askOf (w t) (bidAskDefCenter m g w adv t)

/-- Realized outcome sequence against adaptive/performative adversary `adv`. -/
def bidAskDefOutcome {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → ℕ → ℚ) (w : ℕ → ℚ)
    (adv : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  defensiveOutcome (bidAskOmniCritic m g w) (2 * (m + 1 : ℚ)) adv t

/-- **SHARP `m`-INDEPENDENT BID-ASK POTENTIAL BOUND (`bidAskDefOmni_pot_bound_rat`)**:
Using `bidAskTent_sq_sum_le_one`, the squared defensive potential over all `(i, k_b, k_a)` satisfies
`defensivePot (G_T) ≤ (2 + |ι|) * T` — completely independent of the grid resolution `m`! -/
theorem bidAskDefOmni_pot_bound_rat {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → ℕ → ℚ)
    (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) (w : ℕ → ℚ) (hw : ∀ t, 0 ≤ w t)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1) (T : ℕ) :
    defensivePot (defensiveState (bidAskOmniCritic m g w) (2 * (m + 1 : ℚ)) adv T) ≤
      (2 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
  induction T with
  | zero => simp [defensiveState, defensivePot]
  | succ T ih =>
    set c := bidAskOmniCritic m g w
    set Lc : ℚ := 2 * (m + 1 : ℚ)
    set G := defensiveState c Lc adv T
    set p := defensiveAction c Lc G T
    set y := adv T p
    have hp := defensiveAction_in_unit c Lc G T
    have hy := hadv T p hp.1 hp.2
    have hD_lip : IsLipschitzOnUnit (defensiveDir c G T)
        ((∑ idx : ι × Fin (m + 2) × Fin (m + 2), |G idx|) * Lc) :=
      IsLipschitzOnUnit.sum_mul G (fun idx => c idx T)
        (fun idx => bidAskOmniCritic_lip m g hg w hw idx T)
    have hsteer : defensiveDir c G T p * (y - p) ≤ 1 :=
      le_trans
        (defensiveForecast_steering_bound (defensiveDir c G T) hD_lip
          (defensivePrecision Lc G) hy.1 hy.2)
        (div_two_pow_bisectSteps_le_one _)
    have hexpand :
        defensivePot (defensiveState c Lc adv (T + 1)) =
          defensivePot G + 2 * (defensiveDir c G T p * (y - p)) +
            ∑ idx : ι × Fin (m + 2) × Fin (m + 2), (c idx T p * (y - p)) ^ 2 := by
      unfold defensivePot defensiveDir
      simp only [defensiveState]
      calc ∑ idx : ι × Fin (m + 2) × Fin (m + 2), (G idx + c idx T p * (y - p)) ^ 2
          = ∑ idx, (G idx ^ 2 + 2 * (G idx * c idx T p * (y - p)) + (c idx T p * (y - p)) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ idx, G idx ^ 2) + 2 * (∑ idx, G idx * c idx T p * (y - p)) +
              ∑ idx, (c idx T p * (y - p)) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ idx, G idx ^ 2) + 2 * ((∑ idx, G idx * c idx T p) * (y - p)) +
              ∑ idx, (c idx T p * (y - p)) ^ 2 := by
            rw [Finset.sum_mul]
    have hnorm :
        ∑ idx : ι × Fin (m + 2) × Fin (m + 2), (c idx T p * (y - p)) ^ 2 ≤
          (Fintype.card ι : ℚ) := by
      have hdiff_sq : (y - p) ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2, hy.1, hy.2]
      have hstep : ∑ idx : ι × Fin (m + 2) × Fin (m + 2), (c idx T p * (y - p)) ^ 2 ≤
          ∑ idx : ι × Fin (m + 2) × Fin (m + 2), (c idx T p) ^ 2 := by
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [mul_pow]
        nlinarith [sq_nonneg (c idx T p), sq_nonneg (y - p)]
      have hprod :
          ∑ idx : ι × Fin (m + 2) × Fin (m + 2), (c idx T p) ^ 2 =
          ∑ i : ι, (g i T) ^ 2 *
            (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
              (bidAskTent m k_b k_a (bidOf (w T) p) (askOf (w T) p)) ^ 2) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k_b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k_a _ => ?_
        simp only [c, bidAskOmniCritic, mul_pow]
      have hb := bidOf_bounds (hw T) hp.1 hp.2
      have ha := askOf_bounds (hw T) hp.1 hp.2
      have htent_sq :
          ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
            (bidAskTent m k_b k_a (bidOf (w T) p) (askOf (w T) p)) ^ 2 ≤ 1 :=
        bidAskTent_sq_sum_le_one m hb.1 hb.2.2 ha.1 ha.2.2
      have htent_nn :
          0 ≤ ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
            (bidAskTent m k_b k_a (bidOf (w T) p) (askOf (w T) p)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum_i :
          ∑ i : ι, (g i T) ^ 2 *
            (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
              (bidAskTent m k_b k_a (bidOf (w T) p) (askOf (w T) p)) ^ 2) ≤
          (Fintype.card ι : ℚ) := by
        calc ∑ i : ι, (g i T) ^ 2 *
                (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2),
                  (bidAskTent m k_b k_a (bidOf (w T) p) (askOf (w T) p)) ^ 2)
            ≤ ∑ _i : ι, (1 : ℚ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hg_sq : (g i T) ^ 2 ≤ 1 := by nlinarith [(hg i T).1, (hg i T).2]
              nlinarith [sq_nonneg (g i T)]
          _ = (Fintype.card ι : ℚ) := by simp
      linarith
    have hcast : ((T + 1 : ℕ) : ℚ) = (T : ℚ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- One-sided Bid-Ask calibration bound for `bidAskDefOmni`:
`bidAskCalL1 i ≤ (m + 2) * ratCeilSqrt ((2 + |ι|) * T)` purely over `ℚ`! -/
theorem bidAskDefOmni_calL1_bound_rat {ι : Type*} [Fintype ι] (m : ℕ) (g : ι → ℕ → ℚ)
    (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) (w : ℕ → ℚ) (hw : ∀ t, 0 ≤ w t)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1)
    (T : ℕ) (i : ι) :
    bidAskCalL1 m g (bidAskDefBid m g w adv) (bidAskDefAsk m g w adv)
      (bidAskDefOutcome m g w adv) T i ≤
      (m + 2 : ℚ) * ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
  set c := bidAskOmniCritic m g w
  set Lc : ℚ := 2 * (m + 1 : ℚ)
  set G := defensiveState c Lc adv T
  -- Each one-sided error is bounded above by `|G (i, k_b, k_a)|` because `b_t ≤ p_t ≤ a_t`!
  have hle_abs : ∀ k_b k_a : Fin (m + 2),
      max (max (bidOverErr m g (bidAskDefBid m g w adv) (bidAskDefAsk m g w adv)
          (bidAskDefOutcome m g w adv) T i k_b k_a)
        (askUnderErr m g (bidAskDefBid m g w adv) (bidAskDefAsk m g w adv)
          (bidAskDefOutcome m g w adv) T i k_b k_a)) 0 ≤
      |G (i, k_b, k_a)| := fun k_b k_a => by
    have hG_eq : G (i, k_b, k_a) = ∑ t : Fin T,
        g i t * bidAskTent m k_b k_a (bidAskDefBid m g w adv t) (bidAskDefAsk m g w adv t) *
          (bidAskDefOutcome m g w adv t - bidAskDefCenter m g w adv t) := by
      dsimp only [G]
      rw [defensiveState_eq_sum c Lc adv T (i, k_b, k_a),
        ← Fin.sum_univ_eq_sum_range (fun t : ℕ => c (i, k_b, k_a) t
          (defensiveForecastSeq c Lc adv t) *
          (defensiveOutcome c Lc adv t - defensiveForecastSeq c Lc adv t))]
      rfl
    have hbid : bidOverErr m g (bidAskDefBid m g w adv) (bidAskDefAsk m g w adv)
        (bidAskDefOutcome m g w adv) T i k_b k_a ≤ -G (i, k_b, k_a) := by
      rw [hG_eq, ← Finset.sum_neg_distrib]
      unfold bidOverErr
      refine Finset.sum_le_sum fun t _ => ?_
      have hp := defensiveForecastSeq_in_unit c Lc adv t
      have hb := bidOf_bounds (hw t) hp.1 hp.2
      have hwt : 0 ≤ g i t *
          bidAskTent m k_b k_a (bidAskDefBid m g w adv t) (bidAskDefAsk m g w adv t) :=
        mul_nonneg (hg i t).1 (bidAskTent_nonneg _ _ _ _ _)
      have hle : bidAskDefBid m g w adv t ≤ bidAskDefCenter m g w adv t := hb.2.1
      nlinarith
    have hask : askUnderErr m g (bidAskDefBid m g w adv) (bidAskDefAsk m g w adv)
        (bidAskDefOutcome m g w adv) T i k_b k_a ≤ G (i, k_b, k_a) := by
      rw [hG_eq]
      unfold askUnderErr
      refine Finset.sum_le_sum fun t _ => ?_
      have hp := defensiveForecastSeq_in_unit c Lc adv t
      have ha := askOf_bounds (hw t) hp.1 hp.2
      have hwt : 0 ≤ g i t *
          bidAskTent m k_b k_a (bidAskDefBid m g w adv t) (bidAskDefAsk m g w adv t) :=
        mul_nonneg (hg i t).1 (bidAskTent_nonneg _ _ _ _ _)
      have hle : bidAskDefCenter m g w adv t ≤ bidAskDefAsk m g w adv t := ha.2.1
      nlinarith
    exact max_le (max_le (le_trans hbid (neg_le_abs _)) (le_trans hask (le_abs_self _)))
      (abs_nonneg _)
  -- Cauchy-Schwarz over `(k_b, k_a) : Fin (m + 2) × Fin (m + 2)`!
  set S := ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), |G (i, k_b, k_a)|
  have hcal_le_S : bidAskCalL1 m g (bidAskDefBid m g w adv) (bidAskDefAsk m g w adv)
      (bidAskDefOutcome m g w adv) T i ≤ S :=
    Finset.sum_le_sum fun k_b _ => Finset.sum_le_sum fun k_a _ => hle_abs k_b k_a
  have hcs : S ^ 2 ≤ ((m + 2 : ℚ) ^ 2) *
      (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), (G (i, k_b, k_a)) ^ 2) := by
    let f : Fin (m + 2) × Fin (m + 2) → ℚ := fun p => |G (i, p.1, p.2)|
    have hcs_prod : (∑ p : Fin (m + 2) × Fin (m + 2), f p) ^ 2 ≤
        ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).card : ℚ) *
          (∑ p : Fin (m + 2) × Fin (m + 2), (f p) ^ 2) := by
      have hnn : 0 ≤ ∑ p : Fin (m + 2) × Fin (m + 2),
          ∑ q : Fin (m + 2) × Fin (m + 2), (f p - f q) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ p : Fin (m + 2) × Fin (m + 2),
          ∑ q : Fin (m + 2) × Fin (m + 2), (f p - f q) ^ 2 =
          2 * (((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).card : ℚ) *
            (∑ p : Fin (m + 2) × Fin (m + 2), (f p) ^ 2) -
            (∑ p : Fin (m + 2) × Fin (m + 2), f p) ^ 2) := by
        have h1 : ∀ p q, (f p - f q) ^ 2 = (f p) ^ 2 + (f q) ^ 2 - 2 * (f p * f q) :=
          fun p q => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      linarith
    have hS_eq : S = ∑ p : Fin (m + 2) × Fin (m + 2), f p := by
      rw [Fintype.sum_prod_type]
    have hsq_eq :
        (∑ p : Fin (m + 2) × Fin (m + 2), (f p) ^ 2) =
        ∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), (G (i, k_b, k_a)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k_b _ => Finset.sum_congr rfl fun k_a _ => sq_abs _
    have hcard : ((Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).card : ℚ) =
        (m + 2 : ℚ) ^ 2 := by
      simp [Fintype.card_prod]; ring
    rw [hS_eq]
    rw [hsq_eq, hcard] at hcs_prod
    exact hcs_prod
  have hpot_i :
      (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), (G (i, k_b, k_a)) ^ 2) ≤
        defensivePot G := by
    unfold defensivePot
    rw [Fintype.sum_prod_type]
    have hle := Finset.single_le_sum
      (f := fun j : ι => ∑ p : Fin (m + 2) × Fin (m + 2), (G (j, p)) ^ 2)
      (fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Fintype.sum_prod_type] at hle
    exact hle
  have hpot := bidAskDefOmni_pot_bound_rat m g hg w hw adv hadv T
  set R : ℚ := ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ))
  have hR_pos : 0 < R := ratCeilSqrt_pos _
  have hR_sq : (2 + (Fintype.card ι : ℚ)) * (T : ℚ) ≤ R ^ 2 := le_ratCeilSqrt_sq _
  have hS_sq : S ^ 2 ≤ ((m + 2 : ℚ) * R) ^ 2 := by
    calc S ^ 2
        ≤ (m + 2 : ℚ) ^ 2 * (∑ k_b : Fin (m + 2), ∑ k_a : Fin (m + 2), (G (i, k_b, k_a)) ^ 2) := hcs
      _ ≤ (m + 2 : ℚ) ^ 2 * ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left (le_trans hpot_i hpot) (sq_nonneg _)
      _ ≤ (m + 2 : ℚ) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hR_sq (sq_nonneg _)
      _ = ((m + 2 : ℚ) * R) ^ 2 := by ring
  have hS_le : S ≤ (m + 2 : ℚ) * R := by
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmR_nn : 0 ≤ (m + 2 : ℚ) * R := by positivity
    nlinarith
  linarith

/-- **FLAGSHIP THEOREM 3 — END-TO-END COMPUTABLE `ℚ`-EXACT INFRA-OMNIPREDICTION
(`computable_infra_omniprediction_rat`)**:
For ANY finite group family `g`, ANY Knightian spread schedule `w : ℕ → ℚ` (`0 ≤ w t`), and ANY
adaptive/performative `[0, 1]` adversary `adv`:
the computable Bid-Ask predictor `(bidAskDefBid, bidAskDefAsk)` satisfies **SIMULTANEOUSLY** for
EVERY finite action set `A`, EVERY `L`-Lipschitz loss `ℓ : A → Bool → ℚ`, EVERY grid minimax
rule `br`, EVERY group `i : ι`, EVERY comparator action `aStar : A`, and EVERY horizon `T : ℕ`:
1. **Universal Knightian Safety Floor** (zero `|A|` factor!):
   `∑ g_i(t) * infraOmniLoss ≤ ∑ g_i(t) * infraMinimaxVal + (2 * L / (m + 1)) * T +`
   `L * (m + 2) * ratCeilSqrt ((2 + |ι|) * T)`
2. **Universal Spread-Adaptive Optimality Unlock**:
   `∑ g_i(t) * (infraOmniLoss - affLoss ℓ aStar y_t) ≤ L * ∑ g_i(t) * w t +`
   `(2 * L / (m + 1)) * T + 2 * L * (m + 2) * ratCeilSqrt ((2 + |ι|) * T)`! -/
theorem computable_infra_omniprediction_rat {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    (m : ℕ) (g : ι → ℕ → ℚ) (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    (w : ℕ → ℚ) (hw : ∀ t, 0 ≤ w t)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ act : A, |ℓ act true - ℓ act false| ≤ L)
    (br : Fin (m + 2) → Fin (m + 2) → A)
    (hbr : ∀ k_b k_a, IsInfraMinimaxAct ℓ (gridPt m k_b) (gridPt m k_a) (br k_b k_a))
    (T : ℕ) (i : ι) (aStar : A) :
    let b := bidAskDefBid m g w adv
    let a := bidAskDefAsk m g w adv
    let y := bidAskDefOutcome m g w adv
    ((∑ t : Fin T, g i t * infraOmniLoss ℓ m br (b t) (a t) (y t)) ≤
      (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) +
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      L * (m + 2 : ℚ) * ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ))) ∧
    ((∑ t : Fin T, g i t * (infraOmniLoss ℓ m br (b t) (a t) (y t) - affLoss ℓ aStar (y t))) ≤
      L * (∑ t : Fin T, g i t * w t) +
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      2 * L * (m + 2 : ℚ) * ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ))) := by
  intro b a y
  obtain ⟨act₀⟩ := ‹Nonempty A›
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL act₀)
  have hba : ∀ t : ℕ, 0 ≤ b t ∧ b t ≤ a t ∧ a t ≤ 1 := fun t => by
    have hp := defensiveForecastSeq_in_unit (bidAskOmniCritic m g w) (2 * (m + 1 : ℚ)) adv t
    have hb := bidOf_bounds (hw t) hp.1 hp.2
    have ha := askOf_bounds (hw t) hp.1 hp.2
    exact ⟨hb.1, le_trans hb.2.1 ha.2.1, ha.2.2⟩
  have hcal := bidAskDefOmni_calL1_bound_rat m g hg w hw adv hadv T i
  have hsafe := infraOmni_universal_safety_floor_rat m g hg b a y hba ℓ hL br hbr T i
  have hunlock := infraOmni_universal_optimality_unlock_rat m g hg b a y hba ℓ hL br hbr T i aStar
  have hspread : ∑ t : Fin T, g i t * (a t - b t) ≤ ∑ t : Fin T, g i t * w t :=
    Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (askOf_sub_bidOf_le (w t) _) (hg i t).1
  refine ⟨?_, ?_⟩
  · have hmul : L * bidAskCalL1 m g b a y T i ≤
        L * ((m + 2 : ℚ) * ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ))) :=
      mul_le_mul_of_nonneg_left hcal hL0
    linarith
  · have hmul1 : L * (∑ t : Fin T, g i t * (a t - b t)) ≤ L * (∑ t : Fin T, g i t * w t) :=
      mul_le_mul_of_nonneg_left hspread hL0
    have hmul2 : 2 * L * bidAskCalL1 m g b a y T i ≤
        2 * L * ((m + 2 : ℚ) * ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ))) :=
      mul_le_mul_of_nonneg_left hcal (by linarith)
    linarith

/-- Explicit finite-`T` vanishing average slack corollary
(`computable_infra_eps_omnipredictor_rat`):
for any `ε > 0` and `L > 0`, choosing grid resolution `m` with `4 * L / (m + 1) ≤ ε` and horizon
`T` with `4 * L * (m + 2) * ratCeilSqrt ((2 + |ι|) * T) ≤ ε * T` yields average safety slack
`≤ ε` AND average regret `≤ L * ((∑ g_i * w) / T) + ε` across ALL losses simultaneously! -/
theorem computable_infra_eps_omnipredictor_rat {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    (m : ℕ) (g : ι → ℕ → ℚ) (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    (w : ℕ → ℚ) (hw : ∀ t, 0 ≤ w t)
    (adv : ℕ → ℚ → ℚ) (hadv : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1)
    (ℓ : A → Bool → ℚ) {L ε : ℚ} (hL : ∀ act : A, |ℓ act true - ℓ act false| ≤ L)
    (br : Fin (m + 2) → Fin (m + 2) → A)
    (hbr : ∀ k_b k_a, IsInfraMinimaxAct ℓ (gridPt m k_b) (gridPt m k_a) (br k_b k_a))
    {T : ℕ} (hTpos : 0 < T)
    (hm : 4 * L ≤ ε * (m + 1 : ℚ))
    (hT : 4 * L * (m + 2 : ℚ) * ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) ≤
      ε * (T : ℚ))
    (i : ι) (aStar : A) :
    let b := bidAskDefBid m g w adv
    let a := bidAskDefAsk m g w adv
    let y := bidAskDefOutcome m g w adv
    ((∑ t : Fin T, g i t * infraOmniLoss ℓ m br (b t) (a t) (y t)) / (T : ℚ) ≤
      (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) / (T : ℚ) + ε) ∧
    ((∑ t : Fin T, g i t * (infraOmniLoss ℓ m br (b t) (a t) (y t) - affLoss ℓ aStar (y t))) /
        (T : ℚ) ≤
      L * ((∑ t : Fin T, g i t * w t) / (T : ℚ)) + ε) := by
  intro b a y
  obtain ⟨act₀⟩ := ‹Nonempty A›
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL act₀)
  have hTq : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hTpos
  have hm_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hdisc : 2 * L / (m + 1 : ℚ) ≤ ε / 2 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℚ) < 2)]
    linarith
  have hcal_nn : 0 ≤ L * (m + 2 : ℚ) * ratCeilSqrt ((2 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
    have hR := ratCeilSqrt_pos ((2 + (Fintype.card ι : ℚ)) * (T : ℚ))
    positivity
  have ⟨hsafe, hunlock⟩ := computable_infra_omniprediction_rat m g hg w hw adv hadv ℓ hL br hbr
    T i aStar
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hTq]
    have hrhs : ((∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) / (T : ℚ) + ε) * (T : ℚ) =
        (∑ t : Fin T, g i t * infraMinimaxVal ℓ (b t) (a t)) + ε * (T : ℚ) := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hTq)]
    rw [hrhs]
    have h1 : (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤ (ε / 2) * (T : ℚ) :=
      mul_le_mul_of_nonneg_right hdisc (le_of_lt hTq)
    linarith
  · rw [div_le_iff₀ hTq]
    have hrhs : (L * ((∑ t : Fin T, g i t * w t) / (T : ℚ)) + ε) * (T : ℚ) =
        L * (∑ t : Fin T, g i t * w t) + ε * (T : ℚ) := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hTq)]
    rw [hrhs]
    have h1 : (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤ (ε / 2) * (T : ℚ) :=
      mul_le_mul_of_nonneg_right hdisc (le_of_lt hTq)
    linarith

end ComputableBidAskOmni

/-! ## §4 Kernel-Verified Concrete Rational Benchmark -/

section Benchmark

/-- Asymmetric catastrophe-vs.-reward loss (`Bool` actions: `false` = Safe, `true` = Risky):
- `Safe` always suffers modest loss `1/4` regardless of outcome;
- `Risky` earns `0` loss if `y = true`, but suffers catastrophic loss `1` if `y = false`! -/
def catLoss : Bool → Bool → ℚ
  | false, _ => 1 / 4
  | true, true => 0
  | true, false => 1

theorem catLoss_lip (act : Bool) : |catLoss act true - catLoss act false| ≤ 1 := by
  cases act <;> norm_num [catLoss]

/-- Exact grid minimax decision rule for `catLoss` on `m = 1` (`{0, 1/2, 1}`):
choose `Risky` (`true`) iff both endpoints are `1` (`k_b = 2 ∧ k_a = 2`), else `Safe` (`false`)! -/
def catGridBR (k_b k_a : Fin 3) : Bool := decide (k_b = 2 ∧ k_a = 2)

theorem catGridBR_isMinimax (k_b k_a : Fin 3) :
    IsInfraMinimaxAct catLoss (gridPt 1 k_b) (gridPt 1 k_a) (catGridBR k_b k_a) := by
  intro act
  fin_cases k_b <;> fin_cases k_a <;> cases act <;>
    simp [catGridBR, intervalUpperLoss, affLoss, catLoss, gridPt] <;> norm_num

/-- **KERNEL-VERIFIED INFRA-OMNIPREDICTION BENCHMARK
(`bench_infra_omniprediction_safe_and_unlock`)**:
On the asymmetric catastrophe loss `catLoss`:
1. On a Knightian interval `[1/4, 3/4]` (midpoint `1/2`!), `Safe` (`false`) is the unique
   `IsInfraMinimaxAct` with worst-case loss `1/4 < 3/4` (avoiding catastrophe)!
2. On a narrow confident interval `[7/8, 7/8]`, `Risky` (`true`) unlocks as the unique
   `IsInfraMinimaxAct` with loss `1/8 < 1/4`!
3. End-to-end instantiation of `computable_infra_omniprediction_rat` on `m = 1`, `T = 4`, single
   group `Unit`, spread schedule `w t = 0`, verifying explicit rational safety floor (`≤ ... + 16`)
   and optimality unlock (`≤ 28`)! -/
theorem bench_infra_omniprediction_safe_and_unlock :
    IsInfraMinimaxAct catLoss (1 / 4) (3 / 4) false ∧
    intervalUpperLoss catLoss false (1 / 4) (3 / 4) <
      intervalUpperLoss catLoss true (1 / 4) (3 / 4) ∧
    IsInfraMinimaxAct catLoss (7 / 8) (7 / 8) true ∧
    intervalUpperLoss catLoss true (7 / 8) (7 / 8) <
      intervalUpperLoss catLoss false (7 / 8) (7 / 8) ∧
    (∀ adv : ℕ → ℚ → ℚ, (∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ adv t p ∧ adv t p ≤ 1) →
      let g : Unit → ℕ → ℚ := fun _ _ => 1
      let w : ℕ → ℚ := fun _ => 0
      let b := bidAskDefBid 1 g w adv
      let a := bidAskDefAsk 1 g w adv
      let y := bidAskDefOutcome 1 g w adv
      (∑ t : Fin 4, infraOmniLoss catLoss 1 catGridBR (b t) (a t) (y t)) ≤
        (∑ t : Fin 4, infraMinimaxVal catLoss (b t) (a t)) + 16 ∧
      ∀ aStar : Bool,
        (∑ t : Fin 4, (infraOmniLoss catLoss 1 catGridBR (b t) (a t) (y t) -
          affLoss catLoss aStar (y t))) ≤ 28) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro act; cases act
    · simp [intervalUpperLoss, affLoss, catLoss]
    · simp [intervalUpperLoss, affLoss, catLoss]; norm_num
  · simp [intervalUpperLoss, affLoss, catLoss]; norm_num
  · intro act; cases act
    · simp [intervalUpperLoss, affLoss, catLoss]; norm_num
    · simp [intervalUpperLoss, affLoss, catLoss]
  · simp [intervalUpperLoss, affLoss, catLoss]; norm_num
  · intro adv hadv g w b a y
    have hg : ∀ i : Unit, ∀ t : ℕ, 0 ≤ g i t ∧ g i t ≤ 1 := fun _ _ => by norm_num [g]
    have hw : ∀ t : ℕ, 0 ≤ w t := fun _ => by norm_num [w]
    have hR : ratCeilSqrt ((2 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ)) = 4 := by
      have hsq : Nat.sqrt 12 = 3 := by
        have hlo : 3 ≤ Nat.sqrt 12 := Nat.le_sqrt.mpr (by norm_num)
        have hhi : Nat.sqrt 12 < 4 := Nat.sqrt_lt'.mpr (by norm_num)
        omega
      unfold ratCeilSqrt
      have hceil : ⌈(2 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ)⌉₊ = 12 := by
        simp
        norm_num
      rw [hceil, hsq]
      norm_num
    constructor
    · have h1 := (computable_infra_omniprediction_rat 1 g hg w hw adv hadv catLoss catLoss_lip
        catGridBR catGridBR_isMinimax 4 () false).1
      rw [hR] at h1
      change (∑ t : Fin 4, (1 : ℚ) * infraOmniLoss catLoss 1 catGridBR (b t) (a t) (y t)) ≤
        (∑ t : Fin 4, (1 : ℚ) * infraMinimaxVal catLoss (b t) (a t)) +
        (2 * (1 : ℚ) / ((1 : ℕ) + 1 : ℚ)) * ((4 : ℕ) : ℚ) +
        (1 : ℚ) * ((1 : ℕ) + 2 : ℚ) * 4 at h1
      simp only [one_mul] at h1
      norm_num at h1
      linarith
    · intro aStar
      have h2 := (computable_infra_omniprediction_rat 1 g hg w hw adv hadv catLoss catLoss_lip
        catGridBR catGridBR_isMinimax 4 () aStar).2
      rw [hR] at h2
      change (∑ t : Fin 4, (1 : ℚ) * (infraOmniLoss catLoss 1 catGridBR (b t) (a t) (y t) -
          affLoss catLoss aStar (y t))) ≤
        (1 : ℚ) * (∑ _t : Fin 4, (1 : ℚ) * (0 : ℚ)) +
        (2 * (1 : ℚ) / ((1 : ℕ) + 1 : ℚ)) * ((4 : ℕ) : ℚ) +
        2 * (1 : ℚ) * ((1 : ℕ) + 2 : ℚ) * 4 at h2
      simp only [one_mul, mul_zero, Finset.sum_const_zero] at h2
      norm_num at h2
      rw [Finset.sum_sub_distrib]
      linarith

end Benchmark

end Rati.LogicalInduction.InfraOmniprediction
