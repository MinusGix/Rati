/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.DefensiveLI
import Rati.LogicalInduction.InfraLIDT
import Rati.LogicalInduction.InfraStochastic
import Rati.LogicalInduction.Online
import Rati.LogicalInduction.TrainableInfra

/-!
# Bandit-Feedback Defensive Learning & `InfraDist`-Monad POMDPs (`ℝ`-Free over `ℚ`)

This module develops **100% `ℝ`-free, `log`-free, `exp`-free** bandit-feedback online learning,
partial-feedback defensive forecasting, and monadic Knightian POMDPs purely over `ℚ`:

## Architecture & Main Results

1. **§1 `ℚ`-Exact Adversarial Bandits via Importance-Weighted Rational MWU (`ratEXP3`)**:
   * Explores with floor `γ ∈ [0, 1)` via `exp3Dist w γ a = (1 - γ) * normWeights w a + γ / K`
     (`exp3Dist_bounds`) and forms unbiased importance-weighted loss estimators
     `iwLoss p a_played loss_played a = if a = a_played then loss_played / p a_played else 0`
     (`iwLoss_unbiased`, `iwLoss_second_moment_le`, `iwLoss_weighted_second_moment_le`).
   * **Harmonic Rational `EXP3` (`ratEXP3`)**: Uses the exact rational multiplicative update
     `w_{t+1}(a) = w_t(a) / (1 + η * ℓ̂_t(a))` — which is simultaneously an instance of
     `Online.mwuWeights` (`ratEXP3Weights_eq_mwuWeights`) with positive weights for ALL `η > 0`!
   * Exploits the exact 1-sparse potential step `W_{t+1} = W_t * (1 - d_t)`, Bernoulli's inequality
     `1 + k * s ≤ (1 + s)^k`, and the elementary `ℚ`-exact damping lemma
     `(1 + s)^k * (1 - k * s) ≤ 1` (`one_add_pow_mul_one_sub_le_one`) to derive the pathwise
     potential bound (`ratEXP3_pathwise_regret_bound`), exact finite-tree expectation tower
     property, and the **Flagship `O(√(K * T * log₂ K))` Adversarial Bandit Regret Theorem**
     **`ratEXP3_expected_regret_bound_rat`** (plus tuned `O(√((κ + 1) * K * T))` corollary
     **`ratEXP3_sqrt_regret_rat`**) with **ZERO `ℝ` and ZERO `exp`**!
   * Also connects linear-MWU `ratEXP3Linear` directly to `Online.mwuWeights` and
     `Online.mwu_additive_regret_bound` (`ratEXP3Linear_pathwise_regret_bound`).

2. **§2 Bandit Defensive Forecasting (Partial-Feedback Online Calibration / Critic Regret)**:
   * Models partial-feedback observation where outcomes `y_t ∈ [0, 1]` are queried with
     probability `q_t ∈ [γ, 1]` (`0 < γ ≤ 1`), using unbiased importance-weighted critics
     `iwCritic` and `iwCriticGain` (`bandit_critic_unbiased`, `bandit_critic_second_moment_le`).
   * Proves pathwise `O(√(|ι| T) / γ)` Blackwell regret (`bandit_blackwell_pathwise_regret_rat`),
     exact finite-tree expected Blackwell calibration bound
     `(E[∑_{t < T} ctx i t * (y_t - p_t)])^2 ≤ (|ι| * B^2 / γ) * T`
     (**`bandit_blackwell_expected_regret_rat`**), and the partial-feedback continuous
     price-dependent Defensive Forecasting theorem via `DefensiveLI.defensiveForecast`
     (**`bandit_defensive_expected_regret_rat`**)!

3. **§3 `InfraDist`-Monad POMDPs (Multi-Step Knightian Belief Updates & Bellman Optimality)**:
   * Defines finite Knightian **`InfraPOMDP S A O`** built directly on `AMeasure.bind`,
     `InfraDist.bind`, `InfraDist.pure`, and `InfraDist.eval_bind` (`TrainableInfra.lean`).
   * Constructs monadic belief propagation (`beliefStep`, `jointNext`, `obsDist`, `beliefRollout`,
     `rewardKernel`, `rewardRollout`, `rewardObsKernel`) and closed-loop observation-contingent
     policies (`ObsPolicy A O H`).
   * Proves **`infraPOMDP_belief_step_eval`**, **`infraPOMDP_jointNext_eval`**,
     **`infraPOMDP_bellman_monad_interchange`** (exact `H`-step dynamic programming via
     `InfraDist.eval_bind`), **`infraPOMDP_obsPolicy_bellman_interchange`**,
     **`infraPOMDP_optHorizonVal_ge_policy`**, and **`infraPOMDP_conservative_action_safe`**
     (wiring `InfraLIDT.finArgMax` to guarantee worst-case safety across ALL Murphy transitions
     and observations!).

4. **§4 Kernel-Verified Concrete Rational Benchmarks**:
   * **`bench_ratEXP3_2arm`**: 2-arm bandit verifying `exp3Dist_bounds`, `iwLoss_unbiased`,
     exact rational weight & play-distribution update, and exact 2-round expected regret bound.
   * **`bench_bandit_defensive_1critic`**: partial-feedback importance-weighted critic unbiasedness
     and second-moment bound.
   * **`bench_infraPOMDP_2step`**: 2-state, 2-action, 2-observation Knightian POMDP verifying
     exact monadic belief propagation, joint next-state/observation evaluation, and conservative
     safe action selection in Lean's kernel.
-/

namespace Rati.LogicalInduction.BanditDefensiveLI

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction.Online
  Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.InfraLIDT

/-! ## §0 Finite Trajectory Tree & `ℚ`-Exact Probability Helpers -/

section FiniteTreeHelpers

/-- Equivalence splitting a length-`(T + 1)` path `Fin (T + 1) → α` into its length-`T` prefix
`Fin.init ω` and final element `ω (Fin.last T)`. -/
def finSnocEquiv (T : ℕ) (α : Type*) : (Fin T → α) × α ≃ (Fin (T + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last T))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv f := Fin.snoc_init_self f

/-- Sum over length-`(T + 1)` finite trajectories by splitting off the last coordinate. -/
theorem sum_fin_succ_eq_sum_snoc {T : ℕ} {α : Type*} [Fintype α]
    (F : (Fin (T + 1) → α) → ℚ) :
    ∑ ω : Fin (T + 1) → α, F ω =
      ∑ ω' : Fin T → α, ∑ a : α, F (Fin.snoc ω' a) := by
  rw [← Fintype.sum_equiv (finSnocEquiv T α) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [finSnocEquiv, Equiv.coe_fn_mk]

/-- Prefix restriction of a trajectory `ω : Fin T → α` to `Fin t → α` for `t ≤ T`. -/
def pathPrefix {T t : ℕ} {α : Type*} (h : t ≤ T) (ω : Fin T → α) : Fin t → α :=
  fun i => ω (Fin.castLE h i)

theorem pathPrefix_refl {T : ℕ} {α : Type*} (ω : Fin T → α) :
    pathPrefix (le_refl T) ω = ω := by
  funext i; rfl

theorem pathPrefix_snoc_of_le {T t : ℕ} {α : Type*} (h : t ≤ T)
    (ω : Fin T → α) (a : α) :
    pathPrefix (Nat.le_succ_of_le h) (Fin.snoc ω a) = pathPrefix h ω := by
  funext i
  dsimp only [pathPrefix]
  have hi : (Fin.castLE (Nat.le_succ_of_le h) i : Fin (T + 1)) =
      Fin.castSucc (Fin.castLE h i) := rfl
  rw [hi, Fin.snoc_castSucc]

theorem pathPrefix_last_snoc {T : ℕ} {α : Type*} (ω : Fin T → α) (a : α) :
    Fin.init (Fin.snoc (α := fun _ => α) ω a) = ω ∧
      Fin.snoc (α := fun _ => α) ω a (Fin.last T) = a :=
  ⟨by simp, by simp⟩

/-- Elementary finite-product monotonicity for nonnegative rational factors. -/
theorem finset_prod_le_prod_nonneg {α : Type*} (s : Finset α) {f g : α → ℚ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfgs : ∀ x ∈ s, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (le_trans hfa hfga)

/-- **`ℚ`-Exact Jensen / Cauchy–Schwarz Inequality (`sq_expect_le_expect_sq`)**:
For any finite probability distribution `p : Ω → ℚ` (`p ≥ 0`, `∑ p = 1`) and any `X : Ω → ℚ`,
`(∑ ω, p ω * X ω) ^ 2 ≤ ∑ ω, p ω * (X ω) ^ 2`! -/
theorem sq_expect_le_expect_sq {Ω : Type*} [Fintype Ω] {p : Ω → ℚ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1) (X : Ω → ℚ) :
    (∑ ω : Ω, p ω * X ω) ^ 2 ≤ ∑ ω : Ω, p ω * X ω ^ 2 := by
  set μ : ℚ := ∑ ω : Ω, p ω * X ω
  have hvar_nn : 0 ≤ ∑ ω : Ω, p ω * (X ω - μ) ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hp0 ω) (sq_nonneg _)
  have hexpand : ∑ ω : Ω, p ω * (X ω - μ) ^ 2 =
      (∑ ω : Ω, p ω * X ω ^ 2) - μ ^ 2 := by
    have hterm : ∀ ω : Ω, p ω * (X ω - μ) ^ 2 =
        p ω * X ω ^ 2 - 2 * μ * (p ω * X ω) + μ ^ 2 * p ω := fun ω => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hμ : ∑ ω : Ω, p ω * X ω = μ := rfl
    rw [hμ, hp1]
    ring
  linarith

/-- **Elementary `ℚ`-Exact Damping Inequality (`one_add_pow_mul_one_sub_le_one`)**:
For every `k : ℕ` and every `s ≥ 0` in `ℚ`: `(1 + s) ^ k * (1 - (k : ℚ) * s) ≤ 1`!
This provides the rational upper bound `1 - x ≤ (1 + s)^{-⌊x/s⌋}` with ZERO `exp` or `log`! -/
theorem one_add_pow_mul_one_sub_le_one {s : ℚ} (hs : 0 ≤ s) (k : ℕ) :
    (1 + s) ^ k * (1 - (k : ℚ) * s) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_nn : 0 ≤ (1 + s) ^ k := pow_nonneg (by linarith) k
    have hstep : (1 + s) * (1 - ((k + 1 : ℕ) : ℚ) * s) ≤ 1 - (k : ℚ) * s := by
      push_cast
      have hsq : 0 ≤ ((k : ℚ) + 1) * s ^ 2 := mul_nonneg (by positivity) (sq_nonneg s)
      linarith [show (1 + s) * (1 - ((k : ℚ) + 1) * s) =
          1 - (k : ℚ) * s - ((k : ℚ) + 1) * s ^ 2 by ring]
    calc (1 + s) ^ (k + 1) * (1 - ((k + 1 : ℕ) : ℚ) * s)
        = (1 + s) ^ k * ((1 + s) * (1 - ((k + 1 : ℕ) : ℚ) * s)) := by rw [pow_succ]; ring
      _ ≤ (1 + s) ^ k * (1 - (k : ℚ) * s) := mul_le_mul_of_nonneg_left hstep hpow_nn
      _ ≤ 1 := ih

end FiniteTreeHelpers

/-! ## §1 `ℚ`-Exact Adversarial Bandits via Importance-Weighted Rational MWU (`ratEXP3`) -/

section RationalEXP3

variable {m : ℕ}

/-- Mixed `EXP3` play distribution with explicit exploration rate `γ ∈ [0, 1]`:
`exp3Dist w γ a = (1 - γ) * normWeights w a + γ / (m + 1)`.
Note `normWeights w a = w a / ∑ b, w b`, matching `Online.mwuDist` for `w = mwuWeights`. -/
def exp3Dist (w : Fin (m + 1) → ℚ) (γ : ℚ) (a : Fin (m + 1)) : ℚ :=
  (1 - γ) * normWeights w a + γ / ((m + 1 : ℕ) : ℚ)

/-- Exact identification of `normWeights (mwuWeights η loss t)` with `Online.mwuDist η loss t`. -/
theorem normWeights_mwuWeights_eq_mwuDist (η : ℚ) (loss : ℕ → Fin (m + 1) → ℚ) (t : ℕ) :
    normWeights (mwuWeights η loss t) = mwuDist η loss t :=
  rfl

/-- **Exploration Floor & Simplex Normalization (`exp3Dist_bounds`)**:
Whenever `w` has positive weights and `0 ≤ γ ≤ 1`:
1. `γ / (m + 1) ≤ exp3Dist w γ a` for every arm `a`,
2. `(1 - γ) * normWeights w a ≤ exp3Dist w γ a` for every arm `a`,
3. `∑ a, exp3Dist w γ a = 1`. -/
theorem exp3Dist_bounds {w : Fin (m + 1) → ℚ} (hw : ∀ a, 0 < w a)
    {γ : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∀ a, γ / ((m + 1 : ℕ) : ℚ) ≤ exp3Dist w γ a) ∧
    (∀ a, (1 - γ) * normWeights w a ≤ exp3Dist w γ a) ∧
    ∑ a : Fin (m + 1), exp3Dist w γ a = 1 := by
  have hZpos : 0 < ∑ b : Fin (m + 1), w b :=
    Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty
  have hq_nn : ∀ a, 0 ≤ normWeights w a := fun a => div_nonneg (hw a).le hZpos.le
  have hq_sum : ∑ a : Fin (m + 1), normWeights w a = 1 := by
    unfold normWeights
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZpos)
  have hKpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · unfold exp3Dist
    have hmul : 0 ≤ (1 - γ) * normWeights w a := mul_nonneg (by linarith) (hq_nn a)
    linarith
  · unfold exp3Dist
    have hdiv : 0 ≤ γ / ((m + 1 : ℕ) : ℚ) := div_nonneg hγ0 hKpos.le
    linarith
  · unfold exp3Dist
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : ((m + 1 : ℕ) : ℚ) * (γ / ((m + 1 : ℕ) : ℚ)) = γ :=
      mul_div_cancel₀ γ (ne_of_gt hKpos)
    linarith

theorem exp3Dist_pos {w : Fin (m + 1) → ℚ} (hw : ∀ a, 0 < w a)
    {γ : ℚ} (hγ0 : 0 ≤ γ) (hγlt : γ < 1) (a : Fin (m + 1)) :
    0 < exp3Dist w γ a := by
  have hZpos : 0 < ∑ b : Fin (m + 1), w b :=
    Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty
  have hq_pos : 0 < normWeights w a := div_pos (hw a) hZpos
  have hKpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  unfold exp3Dist
  have h1 : 0 < (1 - γ) * normWeights w a := mul_pos (by linarith) hq_pos
  have h2 : 0 ≤ γ / ((m + 1 : ℕ) : ℚ) := div_nonneg hγ0 hKpos.le
  linarith

/-- Importance-weighted unbiased bandit loss estimator observing ONLY the played arm `a_played`
and its realized loss `loss_played`:
`iwLoss p a_played loss_played a = if a = a_played then loss_played / p a_played else 0`. -/
def iwLoss (p : Fin (m + 1) → ℚ) (a_played : Fin (m + 1)) (loss_played : ℚ)
    (a : Fin (m + 1)) : ℚ :=
  if a = a_played then loss_played / p a_played else 0

theorem iwLoss_nonneg {p : Fin (m + 1) → ℚ} {a_played : Fin (m + 1)} {loss_played : ℚ}
    (hp : 0 < p a_played) (hloss : 0 ≤ loss_played) (a : Fin (m + 1)) :
    0 ≤ iwLoss p a_played loss_played a := by
  unfold iwLoss
  split_ifs
  · exact div_nonneg hloss hp.le
  · exact le_rfl

theorem iwLoss_le_inv_floor {p : Fin (m + 1) → ℚ} {a_played : Fin (m + 1)} {loss_played B : ℚ}
    (hp : 0 < p a_played) (hfloor : 1 / B ≤ p a_played) (hB : 0 < B)
    (hloss : loss_played ≤ 1) (a : Fin (m + 1)) :
    iwLoss p a_played loss_played a ≤ B := by
  unfold iwLoss
  split_ifs
  · rw [div_le_iff₀ hp]
    have h1 : 1 ≤ B * p a_played := by
      have := (div_le_iff₀ hB).mp hfloor
      linarith
    linarith
  · exact hB.le

/-- **Exact Unbiasedness of Importance-Weighted Bandit Loss (`iwLoss_unbiased`)**:
For any nonzero play distribution `p`,
`∑ a_played, p a_played * iwLoss p a_played (ℓ a_played) a = ℓ a`! -/
theorem iwLoss_unbiased {p : Fin (m + 1) → ℚ} (hp : ∀ a, p a ≠ 0)
    (ℓ : Fin (m + 1) → ℚ) (a : Fin (m + 1)) :
    ∑ a_played : Fin (m + 1), p a_played * iwLoss p a_played (ℓ a_played) a = ℓ a := by
  have hrew : ∀ a_played : Fin (m + 1),
      p a_played * iwLoss p a_played (ℓ a_played) a =
        if a_played = a then ℓ a_played else 0 := fun a_played => by
    unfold iwLoss
    by_cases h : a_played = a
    · subst h
      simp only [↓reduceIte]
      exact mul_div_cancel₀ (ℓ a_played) (hp a_played)
    · have h' : a ≠ a_played := Ne.symm h
      simp [h, h']
  simp_rw [hrew]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp

/-- **Per-Arm Second Moment Bound (`iwLoss_second_moment_le`)**:
For any positive play distribution `p` and losses `ℓ a ∈ [0, 1]`:
`∑ a_played, p a_played * (iwLoss p a_played (ℓ a_played) a)^2 ≤ 1 / p a`! -/
theorem iwLoss_second_moment_le {p : Fin (m + 1) → ℚ} (hp : ∀ a, 0 < p a)
    {ℓ : Fin (m + 1) → ℚ} (hℓ : ∀ a, 0 ≤ ℓ a ∧ ℓ a ≤ 1) (a : Fin (m + 1)) :
    ∑ a_played : Fin (m + 1), p a_played * (iwLoss p a_played (ℓ a_played) a) ^ 2 ≤
      1 / p a := by
  have hrew : ∀ a_played : Fin (m + 1),
      p a_played * (iwLoss p a_played (ℓ a_played) a) ^ 2 =
        if a_played = a then (ℓ a_played) ^ 2 / p a_played else 0 := fun a_played => by
    unfold iwLoss
    by_cases h : a_played = a
    · subst h
      simp only [↓reduceIte]
      have hne : p a_played ≠ 0 := ne_of_gt (hp a_played)
      field_simp [hne]
    · have h' : a ≠ a_played := Ne.symm h
      simp [h, h']
  simp_rw [hrew]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsq : (ℓ a) ^ 2 ≤ 1 := by nlinarith [(hℓ a).1, (hℓ a).2]
  exact div_le_div_of_nonneg_right hsq (hp a).le

/-- **Famous `EXP3` `K`-Variance Cancellation (`iwLoss_weighted_second_moment_le`)**:
Summing the per-arm second moments weighted by `p a` cancels `1 / p a` identically, yielding
`∑ a, p a * (∑ a_played, p a_played * (iwLoss p a_played (ℓ a_played) a)^2) ≤ K` in pure `ℚ`! -/
theorem iwLoss_weighted_second_moment_le {p : Fin (m + 1) → ℚ} (hp : ∀ a, 0 < p a)
    {ℓ : Fin (m + 1) → ℚ} (hℓ : ∀ a, 0 ≤ ℓ a ∧ ℓ a ≤ 1) :
    ∑ a : Fin (m + 1),
      p a * (∑ a_played : Fin (m + 1), p a_played * (iwLoss p a_played (ℓ a_played) a) ^ 2) ≤
      ((m + 1 : ℕ) : ℚ) := by
  calc ∑ a : Fin (m + 1),
        p a * (∑ a_played : Fin (m + 1), p a_played * (iwLoss p a_played (ℓ a_played) a) ^ 2)
      ≤ ∑ a : Fin (m + 1), p a * (1 / p a) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (iwLoss_second_moment_le hp hℓ a) (hp a).le
    _ = ∑ _a : Fin (m + 1), (1 : ℚ) :=
        Finset.sum_congr rfl fun a _ => mul_one_div_cancel (ne_of_gt (hp a))
    _ = ((m + 1 : ℕ) : ℚ) := by simp

/-! ### §1.1 Harmonic Rational `EXP3` (`ratEXP3`) & Sharp `O(√(K T log₂ K))` Bandit Regret -/

/-- Single-step **Harmonic Rational `EXP3`** weight update:
`w'(a) = w(a) / (1 + η * iwLoss (exp3Dist w γ) a_played loss_played a)`.
Only depends on the observed scalar loss `loss_played` of the played arm `a_played`! -/
def ratEXP3Step (η γ : ℚ) (w : Fin (m + 1) → ℚ) (a_played : Fin (m + 1)) (loss_played : ℚ)
    (a : Fin (m + 1)) : ℚ :=
  w a / (1 + η * iwLoss (exp3Dist w γ) a_played loss_played a)

/-- Harmonic `ratEXP3` weight vector after executing play prefix `ω : Fin t → Fin (m + 1)`
against an oblivious loss sequence `ℓ : ℕ → Fin (m + 1) → ℚ`. -/
def ratEXP3Weights (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ) :
    (t : ℕ) → (Fin t → Fin (m + 1)) → Fin (m + 1) → ℚ
  | 0, _ => fun _ => 1
  | t + 1, ω =>
    let w := ratEXP3Weights η γ ℓ t (Fin.init ω)
    let a := ω (Fin.last t)
    ratEXP3Step η γ w a (ℓ t a)

theorem ratEXP3Weights_succ (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ)
    (t : ℕ) (ω : Fin (t + 1) → Fin (m + 1)) :
    ratEXP3Weights η γ ℓ (t + 1) ω =
      ratEXP3Step η γ (ratEXP3Weights η γ ℓ t (Fin.init ω))
        (ω (Fin.last t)) (ℓ t (ω (Fin.last t))) :=
  rfl

/-- Play distribution `p_t(ω)` of `ratEXP3` given play history `ω : Fin t → Fin (m + 1)`. -/
def ratEXP3Dist (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ) (t : ℕ) (ω : Fin t → Fin (m + 1)) :
    Fin (m + 1) → ℚ :=
  exp3Dist (ratEXP3Weights η γ ℓ t ω) γ

/-- Exact probability of realizing play trajectory `ω : Fin T → Fin (m + 1)` under `ratEXP3`. -/
def ratEXP3PathProb (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ) :
    (T : ℕ) → (Fin T → Fin (m + 1)) → ℚ
  | 0, _ => 1
  | T + 1, ω =>
    ratEXP3PathProb η γ ℓ T (Fin.init ω) *
      ratEXP3Dist η γ ℓ T (Fin.init ω) (ω (Fin.last T))

theorem ratEXP3PathProb_snoc (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ)
    (T : ℕ) (ω' : Fin T → Fin (m + 1)) (a : Fin (m + 1)) :
    ratEXP3PathProb η γ ℓ (T + 1) (Fin.snoc ω' a) =
      ratEXP3PathProb η γ ℓ T ω' * ratEXP3Dist η γ ℓ T ω' a := by
  conv_lhs => unfold ratEXP3PathProb
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Realized importance-weighted loss vector at round `t < T` along `ω : Fin T → Fin (m + 1)`. -/
def ratEXP3EstLoss (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ) {T : ℕ} (ω : Fin T → Fin (m + 1))
    (t : ℕ) (ht : t < T) : Fin (m + 1) → ℚ :=
  let pref := pathPrefix (Nat.le_of_lt ht) ω
  let a := ω ⟨t, ht⟩
  iwLoss (ratEXP3Dist η γ ℓ t pref) a (ℓ t a)

theorem ratEXP3Weights_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (t : ℕ) (ω : Fin t → Fin (m + 1)) (a : Fin (m + 1)) :
    0 < ratEXP3Weights η γ ℓ t ω a := by
  induction t generalizing a with
  | zero => exact zero_lt_one
  | succ t ih =>
    rw [ratEXP3Weights_succ]
    unfold ratEXP3Step
    have hp : 0 < exp3Dist (ratEXP3Weights η γ ℓ t (Fin.init ω)) γ (ω (Fin.last t)) :=
      exp3Dist_pos (ih (Fin.init ω)) hγ0 hγlt _
    have hiw : 0 ≤ iwLoss (exp3Dist (ratEXP3Weights η γ ℓ t (Fin.init ω)) γ)
        (ω (Fin.last t)) (ℓ t (ω (Fin.last t))) a :=
      iwLoss_nonneg hp (hℓ t _).1 a
    exact div_pos (ih (Fin.init ω) a) (by nlinarith)

/-- Exact identification of `ratEXP3Weights` with `Online.mwuWeights` using damped loss
`ℓ̃_t(a) = η * ℓ̂_t(a) / (1 + η * ℓ̂_t(a))` (showing harmonic `ratEXP3` is an exact instance
of `Online.mwuWeights`!). -/
theorem ratEXP3Weights_eq_mwuWeights {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {T : ℕ} (ω : Fin T → Fin (m + 1)) :
    let dampedLoss : ℕ → Fin (m + 1) → ℚ := fun t a =>
      if ht : t < T then
        let x := η * ratEXP3EstLoss η γ ℓ ω t ht a
        x / (1 + x)
      else 0
    ∀ (t : ℕ) (ht : t ≤ T) (a : Fin (m + 1)),
      ratEXP3Weights η γ ℓ t (pathPrefix ht ω) a = mwuWeights 1 dampedLoss t a := by
  intro dampedLoss t ht
  induction t with
  | zero =>
    intro a; rfl
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    have hle : t ≤ T := Nat.le_of_lt hlt
    have hinit : Fin.init (pathPrefix ht ω) = pathPrefix hle ω := by
      funext i; rfl
    have hlast : pathPrefix ht ω (Fin.last t) = ω ⟨t, hlt⟩ := rfl
    intro a
    rw [ratEXP3Weights_succ]
    unfold ratEXP3Step
    conv_rhs => unfold mwuWeights
    rw [hinit, hlast, ih hle a]
    dsimp only [dampedLoss, ratEXP3EstLoss, ratEXP3Dist]
    simp only [hlt, ↓reduceDIte]
    have hppos : 0 < exp3Dist (ratEXP3Weights η γ ℓ t (pathPrefix hle ω)) γ (ω ⟨t, hlt⟩) :=
      exp3Dist_pos (ratEXP3Weights_pos hη hγ0 hγlt hℓ t (pathPrefix hle ω)) hγ0 hγlt _
    have hiw_nn : 0 ≤ iwLoss (exp3Dist (ratEXP3Weights η γ ℓ t (pathPrefix hle ω)) γ)
        (ω ⟨t, hlt⟩) (ℓ t (ω ⟨t, hlt⟩)) a :=
      iwLoss_nonneg hppos (hℓ t _).1 a
    set x := η * iwLoss (exp3Dist (ratEXP3Weights η γ ℓ t (pathPrefix hle ω)) γ)
      (ω ⟨t, hlt⟩) (ℓ t (ω ⟨t, hlt⟩)) a
    have h1x : 1 + x ≠ 0 := ne_of_gt (by nlinarith)
    field_simp [h1x]
    ring

theorem ratEXP3Dist_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (t : ℕ) (ω : Fin t → Fin (m + 1)) (a : Fin (m + 1)) :
    0 < ratEXP3Dist η γ ℓ t ω a :=
  exp3Dist_pos (ratEXP3Weights_pos hη hγ0 hγlt hℓ t ω) hγ0 hγlt a

theorem ratEXP3Dist_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (t : ℕ) (ω : Fin t → Fin (m + 1)) :
    ∑ a : Fin (m + 1), ratEXP3Dist η γ ℓ t ω a = 1 :=
  (exp3Dist_bounds (ratEXP3Weights_pos hη hγ0 hγlt hℓ t ω) hγ0 hγlt.le).2.2

theorem ratEXP3PathProb_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (T : ℕ) (ω : Fin T → Fin (m + 1)) :
    0 < ratEXP3PathProb η γ ℓ T ω := by
  induction T with
  | zero => exact zero_lt_one
  | succ T ih =>
    unfold ratEXP3PathProb
    exact mul_pos (ih (Fin.init ω)) (ratEXP3Dist_pos hη hγ0 hγlt hℓ T (Fin.init ω) _)

theorem ratEXP3PathProb_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1) (T : ℕ) :
    ∑ ω : Fin T → Fin (m + 1), ratEXP3PathProb η γ ℓ T ω = 1 := by
  induction T with
  | zero =>
    simp [ratEXP3PathProb]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ ω' : Fin T → Fin (m + 1),
        ∑ a : Fin (m + 1), ratEXP3PathProb η γ ℓ (T + 1) (Fin.snoc ω' a) =
          ratEXP3PathProb η γ ℓ T ω' := by
      intro ω'
      simp_rw [ratEXP3PathProb_snoc, ← Finset.mul_sum,
        ratEXP3Dist_sum_one hη hγ0 hγlt hℓ T ω', mul_one]
    simp_rw [hstep]
    exact ih

/-- **Exact Marginalization / Tower Law for `ratEXP3PathProb`**:
Expectation of any function depending only on the prefix `pathPrefix h ω` equals its
expectation at horizon `t`! -/
theorem ratEXP3_expect_prefix {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {T t : ℕ} (h : t ≤ T) (F : (Fin t → Fin (m + 1)) → ℚ) :
    ∑ ω : Fin T → Fin (m + 1), ratEXP3PathProb η γ ℓ T ω * F (pathPrefix h ω) =
      ∑ ω' : Fin t → Fin (m + 1), ratEXP3PathProb η γ ℓ t ω' * F ω' := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero h
    subst ht0
    simp [pathPrefix_refl]
  | succ T ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp [pathPrefix_refl]
    · have hle : t ≤ T := Nat.le_of_lt_succ hlt
      rw [sum_fin_succ_eq_sum_snoc]
      have hinner : ∀ ω' : Fin T → Fin (m + 1),
          ∑ a : Fin (m + 1),
            ratEXP3PathProb η γ ℓ (T + 1) (Fin.snoc ω' a) * F (pathPrefix h (Fin.snoc ω' a)) =
            ratEXP3PathProb η γ ℓ T ω' * F (pathPrefix hle ω') := by
        intro ω'
        have hrew : ∀ a : Fin (m + 1),
            ratEXP3PathProb η γ ℓ (T + 1) (Fin.snoc ω' a) * F (pathPrefix h (Fin.snoc ω' a)) =
              (ratEXP3PathProb η γ ℓ T ω' * F (pathPrefix hle ω')) *
                ratEXP3Dist η γ ℓ T ω' a := fun a => by
          rw [ratEXP3PathProb_snoc, pathPrefix_snoc_of_le hle ω' a]
          ring
        simp_rw [hrew, ← Finset.mul_sum, ratEXP3Dist_sum_one hη hγ0 hγlt hℓ T ω', mul_one]
      simp_rw [hinner]
      exact ih hle

/-- **Exact Single-Step Potential Identity for Harmonic `ratEXP3`**:
For any positive weight vector `w`, `η > 0`, `γ ∈ [0, 1)`, and nonnegative observed loss
`loss_played ≥ 0`, total weight drops by the exact 1-sparse factor
`1 - q(a_played) * (X / (1 + X))` where `X = η * loss_played / p(a_played)`! -/
theorem ratEXP3Step_total_eq {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {w : Fin (m + 1) → ℚ} (hw : ∀ a, 0 < w a)
    (a_played : Fin (m + 1)) {loss_played : ℚ} (hloss : 0 ≤ loss_played) :
    let x := η * iwLoss (exp3Dist w γ) a_played loss_played a_played
    ∑ a : Fin (m + 1), ratEXP3Step η γ w a_played loss_played a =
      (∑ b : Fin (m + 1), w b) * (1 - normWeights w a_played * (x / (1 + x))) := by
  intro x
  have hZpos : 0 < ∑ b : Fin (m + 1), w b :=
    Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty
  have hZne : (∑ b : Fin (m + 1), w b) ≠ 0 := ne_of_gt hZpos
  have hp_pos : 0 < exp3Dist w γ a_played := exp3Dist_pos hw hγ0 hγlt a_played
  have hx_nn : 0 ≤ x := mul_nonneg hη.le (iwLoss_nonneg hp_pos hloss a_played)
  have h1x : 1 + x ≠ 0 := ne_of_gt (by linarith)
  have hdiff : ∀ a : Fin (m + 1),
      ratEXP3Step η γ w a_played loss_played a =
        w a - if a = a_played then w a_played * (x / (1 + x)) else 0 := by
    intro a
    unfold ratEXP3Step iwLoss
    by_cases h : a = a_played
    · subst h
      simp only [↓reduceIte]
      have hx_eq : η * (loss_played / exp3Dist w γ a) = x := by
        dsimp only [x, iwLoss]; simp
      rw [hx_eq]
      field_simp [h1x]
      ring
    · simp [h]
  simp_rw [hdiff]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a_played]
  simp only [Finset.mem_univ, ↓reduceIte]
  unfold normWeights
  field_simp [hZne]

/-- **PATHWISE `ℚ`-EXACT HARMONIC `ratEXP3` POTENTIAL BOUND (`ratEXP3_pathwise_regret_bound`)**:
For **EVERY** play trajectory `ω : Fin T → Fin (m + 1)`, **EVERY** comparator arm `aStar`,
**EVERY** `η > 0`, **EVERY** `γ ∈ [0, 1)`, and **EVERY** `κ : ℕ` with `m + 1 ≤ 2 ^ κ`:
`∑_{t < T} q_t(a_t) * ℓ̂_t(a_t) - ∑_{t < T} ℓ̂_t(aStar) ≤
  (κ + 1) / η + η * ∑_{t < T} q_t(a_t) * (ℓ̂_t(a_t))^2`!
Proved 100% in `ℚ` using ONLY Bernoulli's inequality and `one_add_pow_mul_one_sub_le_one`! -/
theorem ratEXP3_pathwise_regret_bound {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {κ : ℕ} (hcard : m + 1 ≤ 2 ^ κ) (T : ℕ) (ω : Fin T → Fin (m + 1)) (aStar : Fin (m + 1)) :
    (∑ t : Fin T,
        normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
          ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) -
      (∑ t : Fin T, ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar) ≤
      ((κ : ℚ) + 1) / η +
        η * ∑ t : Fin T,
          normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
            (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2 := by
  let q : Fin T → ℚ := fun t =>
    normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t)
  let X : Fin T → ℚ := fun t => η * ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)
  let Y : Fin T → ℚ := fun t => η * ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar
  let d : Fin T → ℚ := fun t => q t * (X t / (1 + X t))
  have hq_bounds : ∀ t : Fin T, 0 < q t ∧ q t ≤ 1 := fun t => by
    have hw := ratEXP3Weights_pos hη hγ0 hγlt hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)
    have hZpos : 0 < ∑ b : Fin (m + 1),
        ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω) b :=
      Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty
    refine ⟨div_pos (hw (ω t)) hZpos, (div_le_one hZpos).mpr ?_⟩
    exact Finset.single_le_sum (fun b _ => (hw b).le) (Finset.mem_univ (ω t))
  have hX_nn : ∀ t : Fin T, 0 ≤ X t := fun t => by
    dsimp only [X, ratEXP3EstLoss]
    have hp := ratEXP3Dist_pos hη hγ0 hγlt hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω) (ω t)
    exact mul_nonneg hη.le (iwLoss_nonneg hp (hℓ t.1 (ω t)).1 (ω t))
  have hY_nn : ∀ t : Fin T, 0 ≤ Y t := fun t => by
    dsimp only [Y, ratEXP3EstLoss]
    have hp := ratEXP3Dist_pos hη hγ0 hγlt hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω) (ω t)
    exact mul_nonneg hη.le (iwLoss_nonneg hp (hℓ t.1 (ω t)).1 aStar)
  have hd_bounds : ∀ t : Fin T, 0 ≤ d t ∧ d t < 1 := fun t => by
    dsimp only [d]
    have h1X : 0 < 1 + X t := by linarith [hX_nn t]
    have hfrac_nn : 0 ≤ X t / (1 + X t) := div_nonneg (hX_nn t) h1X.le
    have hfrac_lt : X t / (1 + X t) < 1 := (div_lt_one h1X).mpr (by linarith)
    refine ⟨mul_nonneg (hq_bounds t).1.le hfrac_nn, ?_⟩
    calc q t * (X t / (1 + X t)) < q t * 1 := mul_lt_mul_of_pos_left hfrac_lt (hq_bounds t).1
      _ = q t := mul_one _
      _ ≤ 1 := (hq_bounds t).2
  have hd_quad : ∀ t : Fin T, q t * X t - q t * (X t) ^ 2 ≤ d t := fun t => by
    dsimp only [d]
    have h1X : 0 < 1 + X t := by linarith [hX_nn t]
    have hsub : X t / (1 + X t) - (X t - (X t) ^ 2) = (X t) ^ 3 / (1 + X t) := by
      have hne : 1 + X t ≠ 0 := ne_of_gt h1X
      field_simp [hne]; ring
    have hcube : 0 ≤ (X t) ^ 3 / (1 + X t) := div_nonneg (pow_nonneg (hX_nn t) 3) h1X.le
    have hle : X t - (X t) ^ 2 ≤ X t / (1 + X t) := by linarith
    have := mul_le_mul_of_nonneg_left hle (hq_bounds t).1.le
    linarith
  -- Step 1: Product inequality `1 ≤ (m + 1) * ∏_{t : Fin T} ((1 + Y t) * (1 - d t))`
  have hprod_ge : ∀ (k : ℕ) (hk : k ≤ T),
      (∑ b : Fin (m + 1), ratEXP3Weights η γ ℓ k (pathPrefix hk ω) b) =
        ((m + 1 : ℕ) : ℚ) * ∏ t : Fin k, (1 - d ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩) ∧
      ratEXP3Weights η γ ℓ k (pathPrefix hk ω) aStar *
        (∏ t : Fin k, (1 + Y ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩)) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [ratEXP3Weights]
    | succ k ih =>
      intro hk
      have hle : k ≤ T := Nat.le_of_succ_le hk
      have hlt : k < T := Nat.lt_of_succ_le hk
      have hinit : Fin.init (pathPrefix hk ω) = pathPrefix hle ω := by funext i; rfl
      have hlast : pathPrefix hk ω (Fin.last k) = ω ⟨k, hlt⟩ := rfl
      rcases ih hle with ⟨hZ_ih, hw_ih⟩
      constructor
      · simp_rw [ratEXP3Weights_succ]
        rw [hinit, hlast,
          ratEXP3Step_total_eq hη hγ0 hγlt
            (ratEXP3Weights_pos hη hγ0 hγlt hℓ k (pathPrefix hle ω))
            (ω ⟨k, hlt⟩) (hℓ k (ω ⟨k, hlt⟩)).1]
        rw [hZ_ih, Fin.prod_univ_castSucc]
        have hcast : ∀ t : Fin k,
            (⟨(Fin.castSucc t).1, Nat.lt_of_lt_of_le (Fin.castSucc t).2 hk⟩ : Fin T) =
              ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩ := fun _ => rfl
        simp_rw [hcast]
        have hlast_d : d ⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩ =
            normWeights (ratEXP3Weights η γ ℓ k (pathPrefix hle ω)) (ω ⟨k, hlt⟩) *
              ((η * iwLoss (exp3Dist (ratEXP3Weights η γ ℓ k (pathPrefix hle ω)) γ)
                  (ω ⟨k, hlt⟩) (ℓ k (ω ⟨k, hlt⟩)) (ω ⟨k, hlt⟩)) /
                (1 + η * iwLoss (exp3Dist (ratEXP3Weights η γ ℓ k (pathPrefix hle ω)) γ)
                  (ω ⟨k, hlt⟩) (ℓ k (ω ⟨k, hlt⟩)) (ω ⟨k, hlt⟩))) := rfl
        rw [hlast_d]
        ring
      · rw [ratEXP3Weights_succ]
        unfold ratEXP3Step
        rw [hinit, hlast, Fin.prod_univ_castSucc]
        have hcast : ∀ t : Fin k,
            (⟨(Fin.castSucc t).1, Nat.lt_of_lt_of_le (Fin.castSucc t).2 hk⟩ : Fin T) =
              ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩ := fun _ => rfl
        simp_rw [hcast]
        have hlast_Y : Y ⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩ =
            η * iwLoss (exp3Dist (ratEXP3Weights η γ ℓ k (pathPrefix hle ω)) γ)
              (ω ⟨k, hlt⟩) (ℓ k (ω ⟨k, hlt⟩)) aStar := rfl
        have h1Y_pos : 0 < 1 + Y ⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩ := by
          linarith [hY_nn ⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩]
        rw [← hlast_Y]
        have hcancel :
            ratEXP3Weights η γ ℓ k (pathPrefix hle ω) aStar /
                (1 + Y ⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩) *
              ((∏ x : Fin k, (1 + Y ⟨x.1, Nat.lt_of_lt_of_le x.2 hle⟩)) *
                (1 + Y ⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩)) =
            ratEXP3Weights η γ ℓ k (pathPrefix hle ω) aStar *
              (∏ x : Fin k, (1 + Y ⟨x.1, Nat.lt_of_lt_of_le x.2 hle⟩)) := by
          have hne := ne_of_gt h1Y_pos
          field_simp [hne]
        rw [hcancel, hw_ih]
  rcases hprod_ge T (le_refl T) with ⟨hZT, hwT⟩
  have hsingle_le : ratEXP3Weights η γ ℓ T (pathPrefix (le_refl T) ω) aStar ≤
      ∑ b : Fin (m + 1), ratEXP3Weights η γ ℓ T (pathPrefix (le_refl T) ω) b :=
    Finset.single_le_sum
      (fun b _ => (ratEXP3Weights_pos hη hγ0 hγlt hℓ T (pathPrefix (le_refl T) ω) b).le)
      (Finset.mem_univ aStar)
  have hprod_one :
      (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) * ∏ t : Fin T, ((1 + Y t) * (1 - d t)) := by
    have hprodY_nn : 0 ≤ ∏ t : Fin T, (1 + Y t) :=
      Finset.prod_nonneg fun t _ => by linarith [hY_nn t]
    have hmul := mul_le_mul_of_nonneg_right hsingle_le hprodY_nn
    rw [hwT, hZT] at hmul
    have heq : ((m + 1 : ℕ) : ℚ) * (∏ t : Fin T, (1 - d t)) * (∏ t : Fin T, (1 + Y t)) =
        ((m + 1 : ℕ) : ℚ) * ∏ t : Fin T, ((1 + Y t) * (1 - d t)) := by
      rw [Finset.prod_mul_distrib]; ring
    linarith
  -- Step 2: Discretize in `ℚ` with step `s = 1 / (2 * (T + 1))` using ONLY natural exponents!
  let n : ℕ := 2 * (T + 1)
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hnQ_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
  let s : ℚ := 1 / (n : ℚ)
  have hs_pos : 0 < s := div_pos zero_lt_one hnQ_pos
  have h1s_gt : (1 : ℚ) < 1 + s := by linarith
  have h1s_nn : (0 : ℚ) ≤ 1 + s := by linarith
  let u : Fin T → ℕ := fun t => ⌈Y t / s⌉₊
  let v : Fin T → ℕ := fun t => ⌊d t / s⌋₊
  have hu_ge : ∀ t : Fin T, Y t ≤ (u t : ℚ) * s := fun t =>
    (div_le_iff₀ hs_pos).mp (Nat.le_ceil (Y t / s))
  have hu_lt : ∀ t : Fin T, (u t : ℚ) * s ≤ Y t + s := fun t => by
    have hnn : 0 ≤ Y t / s := div_nonneg (hY_nn t) hs_pos.le
    have hlt := Nat.ceil_lt_add_one hnn
    have h1 := (lt_div_iff₀ hs_pos).mp (by
      have : ((u t : ℚ) - 1) < Y t / s := by dsimp [u]; linarith
      exact this)
    linarith
  have hv_le : ∀ t : Fin T, (v t : ℚ) * s ≤ d t := fun t =>
    (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg (hd_bounds t).1 hs_pos.le))
  have hv_gt : ∀ t : Fin T, d t - s ≤ (v t : ℚ) * s := fun t => by
    have hlt := Nat.lt_floor_add_one (d t / s)
    have h1 := (div_lt_iff₀ hs_pos).mp hlt
    dsimp [v]; linarith
  -- Upper bound `(1 + Y t) ≤ (1 + s) ^ (u t)` via Bernoulli, and `(1 + s) ^ (v t) * (1 - d t) ≤ 1`
  have hstep_le : ∀ t : Fin T,
      (1 + s) ^ (v t) * ((1 + Y t) * (1 - d t)) ≤ (1 + s) ^ (u t) := fun t => by
    have hY_pow : 1 + Y t ≤ (1 + s) ^ (u t) :=
      le_trans (by linarith [hu_ge t]) (one_add_mul_le_pow (by linarith) (u t))
    have hd_pow : (1 + s) ^ (v t) * (1 - d t) ≤ 1 := by
      have h1 : 1 - d t ≤ 1 - (v t : ℚ) * s := by linarith [hv_le t]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg h1s_nn _))
        (one_add_pow_mul_one_sub_le_one hs_pos.le (v t))
    calc (1 + s) ^ (v t) * ((1 + Y t) * (1 - d t))
        = (1 + Y t) * ((1 + s) ^ (v t) * (1 - d t)) := by ring
      _ ≤ (1 + Y t) * 1 := mul_le_mul_of_nonneg_left hd_pow (by linarith [hY_nn t])
      _ = 1 + Y t := mul_one _
      _ ≤ (1 + s) ^ (u t) := hY_pow
  have hK_pow : ((m + 1 : ℕ) : ℚ) ≤ (1 + s) ^ (κ * n) := by
    have h1 : ((m + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ κ := by exact_mod_cast hcard
    have h2 : (2 : ℚ) ^ κ ≤ (1 + s) ^ (κ * n) := by
      rw [mul_comm κ n, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (two_le_one_add_inv_pow hn_pos) κ
    exact le_trans h1 h2
  have hfactor_nn : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      0 ≤ (1 + s) ^ (v t) * ((1 + Y t) * (1 - d t)) := fun t _ =>
    mul_nonneg (pow_nonneg h1s_nn _)
      (mul_nonneg (by linarith [hY_nn t]) (by linarith [(hd_bounds t).2]))
  have hpow_chain :
      (1 + s) ^ (∑ t : Fin T, v t) ≤ (1 + s) ^ (κ * n + ∑ t : Fin T, u t) := by
    calc (1 + s) ^ (∑ t : Fin T, v t)
        = (1 + s) ^ (∑ t : Fin T, v t) * 1 := (mul_one _).symm
      _ ≤ (1 + s) ^ (∑ t : Fin T, v t) *
            (((m + 1 : ℕ) : ℚ) * ∏ t : Fin T, ((1 + Y t) * (1 - d t))) :=
          mul_le_mul_of_nonneg_left hprod_one (pow_nonneg h1s_nn _)
      _ = ((m + 1 : ℕ) : ℚ) *
            ((∏ t : Fin T, (1 + s) ^ (v t)) * ∏ t : Fin T, ((1 + Y t) * (1 - d t))) := by
          rw [Finset.prod_pow_eq_pow_sum]; ring
      _ = ((m + 1 : ℕ) : ℚ) *
            ∏ t : Fin T, ((1 + s) ^ (v t) * ((1 + Y t) * (1 - d t))) := by
          rw [← Finset.prod_mul_distrib]
      _ ≤ (1 + s) ^ (κ * n) * ∏ t : Fin T, (1 + s) ^ (u t) :=
          mul_le_mul hK_pow
            (finset_prod_le_prod_nonneg Finset.univ hfactor_nn (fun t _ => hstep_le t))
            (Finset.prod_nonneg hfactor_nn) (pow_nonneg h1s_nn _)
      _ = (1 + s) ^ (κ * n + ∑ t : Fin T, u t) := by
          rw [Finset.prod_pow_eq_pow_sum, pow_add]
  have hexp_le : ∑ t : Fin T, v t ≤ κ * n + ∑ t : Fin T, u t :=
    (pow_le_pow_iff_right₀ h1s_gt).mp hpow_chain
  -- Step 3: Multiply exponent bound by `s = 1 / n` and recover the rational regret bound!
  have hsum_s : (∑ t : Fin T, (v t : ℚ) * s) ≤ (κ : ℚ) + ∑ t : Fin T, (u t : ℚ) * s := by
    have hcast : ((∑ t : Fin T, v t : ℕ) : ℚ) ≤ ((κ * n + ∑ t : Fin T, u t : ℕ) : ℚ) := by
      exact_mod_cast hexp_le
    push_cast at hcast
    have hmul := mul_le_mul_of_nonneg_right hcast hs_pos.le
    rw [Finset.sum_mul, add_mul, Finset.sum_mul] at hmul
    have hkn : (κ : ℚ) * (n : ℚ) * s = (κ : ℚ) := by
      dsimp [s]; field_simp [ne_of_gt hnQ_pos]
    linarith
  have hd_sum : ∑ t : Fin T, d t - (T : ℚ) * s ≤ ∑ t : Fin T, (v t : ℚ) * s := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun t _ => hv_gt t
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    exact h1
  have hu_sum : ∑ t : Fin T, (u t : ℚ) * s ≤ (∑ t : Fin T, Y t) + (T : ℚ) * s := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun t _ => hu_lt t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    exact h1
  have h2Ts : 2 * ((T : ℚ) * s) ≤ 1 := by
    dsimp [s, n]
    have hden : (0 : ℚ) < ((2 * (T + 1) : ℕ) : ℚ) := by positivity
    have hrew : 2 * ((T : ℚ) * (1 / ((2 * (T + 1) : ℕ) : ℚ))) =
        (2 * (T : ℚ)) / ((2 * (T + 1) : ℕ) : ℚ) := by ring
    rw [hrew, div_le_one hden]
    push_cast; linarith
  have hquad_sum :
      (∑ t : Fin T, q t * X t) - (∑ t : Fin T, q t * (X t) ^ 2) ≤ ∑ t : Fin T, d t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun t _ => hd_quad t
  have hη_bound :
      (∑ t : Fin T, q t * X t) - (∑ t : Fin T, Y t) ≤
        ((κ : ℚ) + 1) + ∑ t : Fin T, q t * (X t) ^ 2 := by
    linarith
  have hqX : ∑ t : Fin T, q t * X t =
      η * ∑ t : Fin T, q t * ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by dsimp [X]; ring
  have hYsum : ∑ t : Fin T, Y t =
      η * ∑ t : Fin T, ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar := by
    rw [Finset.mul_sum]
  have hqX2 : ∑ t : Fin T, q t * (X t) ^ 2 =
      η ^ 2 * ∑ t : Fin T, q t * (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by dsimp [X]; ring
  rw [hqX, hYsum, hqX2] at hη_bound
  rw [← mul_le_mul_iff_right₀ hη]
  have hrhs : η * (((κ : ℚ) + 1) / η +
      η * ∑ t : Fin T, q t * (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2) =
      ((κ : ℚ) + 1) +
        η ^ 2 * ∑ t : Fin T, q t * (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2 := by
    field_simp [ne_of_gt hη]
  linarith

/-- Exact `ℚ`-expected cumulative loss of `ratEXP3` over horizon `T` against oblivious `ℓ`. -/
def ratEXP3ExpectedLoss (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ) (T : ℕ) : ℚ :=
  ∑ ω : Fin T → Fin (m + 1),
    ratEXP3PathProb η γ ℓ T ω * (∑ t : Fin T, ℓ t.1 (ω t))

/-- Exact `ℚ`-expected external bandit regret of `ratEXP3` against fixed comparator arm `aStar`. -/
def ratEXP3ExpectedRegret (η γ : ℚ) (ℓ : ℕ → Fin (m + 1) → ℚ) (T : ℕ) (aStar : Fin (m + 1)) : ℚ :=
  ratEXP3ExpectedLoss η γ ℓ T - ∑ t : Fin T, ℓ t.1 aStar

/-- **FLAGSHIP `ℚ`-EXACT ADVERSARIAL BANDIT REGRET THEOREM (`ratEXP3_expected_regret_bound_rat`)**:
Against **ANY** oblivious adversary `ℓ : ℕ → Fin (m + 1) → ℚ` in `[0, 1]` with **BANDIT-ONLY**
feedback (observing ONLY `ℓ t a_t` of the played arm!), for **ANY** `η > 0`, **ANY**
exploration floor `γ ∈ [0, 1)`, **ANY** `κ` with `m + 1 ≤ 2 ^ κ`, **ANY** horizon `T`, and
**ANY** comparator arm `aStar : Fin (m + 1)`:
`ratEXP3ExpectedRegret η γ ℓ T aStar ≤ γ * T + (κ + 1) / η + (η * (m + 1) / (1 - γ)) * T`!
Completely `ℝ`-free, `exp`-free, `log`-free over `ℚ`! -/
theorem ratEXP3_expected_regret_bound_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγlt : γ < 1)
    {ℓ : ℕ → Fin (m + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {κ : ℕ} (hcard : m + 1 ≤ 2 ^ κ) (T : ℕ) (aStar : Fin (m + 1)) :
    ratEXP3ExpectedRegret η γ ℓ T aStar ≤
      γ * (T : ℚ) + ((κ : ℚ) + 1) / η + (η * ((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
  have h1γ : 0 < 1 - γ := by linarith
  -- Expectation helper for a round-`t` observable depending on `(prefix t, ω t)`
  have hround_expect : ∀ (t : Fin T) (G : (Fin t.1 → Fin (m + 1)) → Fin (m + 1) → ℚ),
      ∑ ω : Fin T → Fin (m + 1),
        ratEXP3PathProb η γ ℓ T ω * G (pathPrefix (Nat.le_of_lt t.2) ω) (ω t) =
      ∑ ω₀ : Fin t.1 → Fin (m + 1),
        ratEXP3PathProb η γ ℓ t.1 ω₀ *
          (∑ a : Fin (m + 1), ratEXP3Dist η γ ℓ t.1 ω₀ a * G ω₀ a) := by
    intro t G
    let F : (Fin (t.1 + 1) → Fin (m + 1)) → ℚ := fun ω' => G (Fin.init ω') (ω' (Fin.last t.1))
    have hF_eq : ∀ ω : Fin T → Fin (m + 1),
        G (pathPrefix (Nat.le_of_lt t.2) ω) (ω t) = F (pathPrefix t.2 ω) := fun ω => by
      dsimp only [F]
      have h1 : Fin.init (pathPrefix t.2 ω) = pathPrefix (Nat.le_of_lt t.2) ω := by funext i; rfl
      have h2 : pathPrefix t.2 ω (Fin.last t.1) = ω t := rfl
      rw [h1, h2]
    simp_rw [hF_eq]
    rw [ratEXP3_expect_prefix hη hγ0 hγlt hℓ t.2 F, sum_fin_succ_eq_sum_snoc]
    refine Finset.sum_congr rfl fun ω₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [F]
    rw [ratEXP3PathProb_snoc, Fin.init_snoc, Fin.snoc_last]
    ring
  -- (1) Expected `ratEXP3EstLoss` at `aStar` equals `ℓ t aStar` (exact unbiasedness!)
  have hE_aStar :
      ∑ ω : Fin T → Fin (m + 1),
        ratEXP3PathProb η γ ℓ T ω * (∑ t : Fin T, ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar) =
      ∑ t : Fin T, ℓ t.1 aStar := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold ratEXP3EstLoss
    rw [hround_expect t (fun ω₀ a => iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) aStar)]
    have hinner : ∀ ω₀ : Fin t.1 → Fin (m + 1),
        ∑ a : Fin (m + 1),
          ratEXP3Dist η γ ℓ t.1 ω₀ a *
            iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) aStar = ℓ t.1 aStar := fun ω₀ =>
      iwLoss_unbiased (fun a => ne_of_gt (ratEXP3Dist_pos hη hγ0 hγlt hℓ t.1 ω₀ a)) (ℓ t.1) aStar
    simp_rw [hinner, ← Finset.sum_mul, ratEXP3PathProb_sum_one hη hγ0 hγlt hℓ t.1, one_mul]
  -- (2) Expected `q_t(a_t) * ℓ̂_t(a_t)` is `E[⟨q_t, ℓ_t⟩]`, and `E[ℓ_t(a_t)] ≤ E[⟨q_t, ℓ_t⟩] + γ`
  have hE_play_le :
      ratEXP3ExpectedLoss η γ ℓ T ≤
        (∑ ω : Fin T → Fin (m + 1),
          ratEXP3PathProb η γ ℓ T ω *
            ∑ t : Fin T,
              normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) +
          γ * (T : ℚ) := by
    unfold ratEXP3ExpectedLoss
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    have hγT : γ * (T : ℚ) = ∑ _t : Fin T, γ := by simp [mul_comm]
    rw [hγT, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hL := hround_expect t (fun _ a => ℓ t.1 a)
    have hR := hround_expect t (fun ω₀ a =>
      normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a *
        iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) a)
    unfold ratEXP3EstLoss
    rw [hL, hR]
    have hγ_rew : γ = ∑ ω₀ : Fin t.1 → Fin (m + 1), ratEXP3PathProb η γ ℓ t.1 ω₀ * γ := by
      rw [← Finset.sum_mul, ratEXP3PathProb_sum_one hη hγ0 hγlt hℓ t.1, one_mul]
    conv_rhs => arg 2; rw [hγ_rew]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω₀ _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (ratEXP3PathProb_pos hη hγ0 hγlt hℓ t.1 ω₀).le
    have hR_eq :
        ∑ a : Fin (m + 1),
          ratEXP3Dist η γ ℓ t.1 ω₀ a *
            (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a *
              iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) a) =
        ∑ a : Fin (m + 1), normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a * ℓ t.1 a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold iwLoss
      simp only [↓reduceIte]
      have hpne := ne_of_gt (ratEXP3Dist_pos hη hγ0 hγlt hℓ t.1 ω₀ a)
      field_simp [hpne]
    rw [hR_eq]
    have hq_nn : ∀ a, 0 ≤ normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a := fun a =>
      div_nonneg (ratEXP3Weights_pos hη hγ0 hγlt hℓ t.1 ω₀ a).le
        (Finset.sum_pos (fun b _ => ratEXP3Weights_pos hη hγ0 hγlt hℓ t.1 ω₀ b)
          Finset.univ_nonempty).le
    have hq_ell_nn : 0 ≤ ∑ a : Fin (m + 1),
        normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a * ℓ t.1 a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hq_nn a) (hℓ t.1 a).1
    have hKpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hexp_split :
        ∑ a : Fin (m + 1), ratEXP3Dist η γ ℓ t.1 ω₀ a * ℓ t.1 a =
        (1 - γ) * (∑ a : Fin (m + 1), normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a * ℓ t.1 a) +
          (γ / ((m + 1 : ℕ) : ℚ)) * ∑ a : Fin (m + 1), ℓ t.1 a := by
      unfold ratEXP3Dist exp3Dist
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_ell_le : ∑ a : Fin (m + 1), ℓ t.1 a ≤ ((m + 1 : ℕ) : ℚ) := by
      calc ∑ a : Fin (m + 1), ℓ t.1 a
          ≤ ∑ _a : Fin (m + 1), (1 : ℚ) := Finset.sum_le_sum fun a _ => (hℓ t.1 a).2
        _ = ((m + 1 : ℕ) : ℚ) := by simp
    have hterm2 : (γ / ((m + 1 : ℕ) : ℚ)) * ∑ a : Fin (m + 1), ℓ t.1 a ≤ γ := by
      calc (γ / ((m + 1 : ℕ) : ℚ)) * ∑ a : Fin (m + 1), ℓ t.1 a
          ≤ (γ / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hsum_ell_le (div_nonneg hγ0 hKpos.le)
        _ = γ := div_mul_cancel₀ γ (ne_of_gt hKpos)
    have hterm1 :
        (1 - γ) * (∑ a : Fin (m + 1), normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a * ℓ t.1 a) ≤
        ∑ a : Fin (m + 1), normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a * ℓ t.1 a := by
      nlinarith
    linarith
  -- (3) Expected variance term `≤ ((m + 1) / (1 - γ)) * T` (`K`-variance cancellation!)
  have hE_var_le :
      ∑ ω : Fin T → Fin (m + 1),
        ratEXP3PathProb η γ ℓ T ω *
          (∑ t : Fin T,
            normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2) ≤
      (((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ t : Fin T, ∑ ω : Fin T → Fin (m + 1),
          ratEXP3PathProb η γ ℓ T ω *
            (normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2)
        ≤ ∑ _t : Fin T, ((m + 1 : ℕ) : ℚ) / (1 - γ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          unfold ratEXP3EstLoss
          rw [hround_expect t (fun ω₀ a =>
            normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a *
              (iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) a) ^ 2)]
          have hstep : ∀ ω₀ : Fin t.1 → Fin (m + 1),
              ∑ a : Fin (m + 1),
                ratEXP3Dist η γ ℓ t.1 ω₀ a *
                  (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a *
                    (iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) a) ^ 2) ≤
              ((m + 1 : ℕ) : ℚ) / (1 - γ) := fun ω₀ => by
            calc ∑ a : Fin (m + 1),
                  ratEXP3Dist η γ ℓ t.1 ω₀ a *
                    (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a *
                      (iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) a) ^ 2)
                ≤ ∑ _a : Fin (m + 1), (1 : ℚ) / (1 - γ) := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  unfold iwLoss
                  simp only [↓reduceIte]
                  have hp_pos := ratEXP3Dist_pos hη hγ0 hγlt hℓ t.1 ω₀ a
                  have hp_ne := ne_of_gt hp_pos
                  have hqp : (1 - γ) * normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a ≤
                      ratEXP3Dist η γ ℓ t.1 ω₀ a :=
                    (exp3Dist_bounds (ratEXP3Weights_pos hη hγ0 hγlt hℓ t.1 ω₀) hγ0 hγlt.le).2.1 a
                  have hq_div_p :
                      normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a /
                        ratEXP3Dist η γ ℓ t.1 ω₀ a ≤ 1 / (1 - γ) := by
                    rw [div_le_div_iff₀ hp_pos h1γ]
                    linarith
                  have hsimp :
                      ratEXP3Dist η γ ℓ t.1 ω₀ a *
                        (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a *
                          (ℓ t.1 a / ratEXP3Dist η γ ℓ t.1 ω₀ a) ^ 2) =
                      (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a /
                        ratEXP3Dist η γ ℓ t.1 ω₀ a) * (ℓ t.1 a) ^ 2 := by
                    field_simp [hp_ne]
                  rw [hsimp]
                  have hℓ2 : (ℓ t.1 a) ^ 2 ≤ 1 := by nlinarith [(hℓ t.1 a).1, (hℓ t.1 a).2]
                  have hq_div_nn : 0 ≤ normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a /
                      ratEXP3Dist η γ ℓ t.1 ω₀ a :=
                    div_nonneg
                      (div_nonneg (ratEXP3Weights_pos hη hγ0 hγlt hℓ t.1 ω₀ a).le
                        (Finset.sum_pos
                          (fun b _ => ratEXP3Weights_pos hη hγ0 hγlt hℓ t.1 ω₀ b)
                          Finset.univ_nonempty).le)
                      hp_pos.le
                  calc (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a /
                          ratEXP3Dist η γ ℓ t.1 ω₀ a) * (ℓ t.1 a) ^ 2
                      ≤ (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a /
                          ratEXP3Dist η γ ℓ t.1 ω₀ a) * 1 :=
                        mul_le_mul_of_nonneg_left hℓ2 hq_div_nn
                    _ = normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a /
                          ratEXP3Dist η γ ℓ t.1 ω₀ a := mul_one _
                    _ ≤ 1 / (1 - γ) := hq_div_p
              _ = ((m + 1 : ℕ) : ℚ) / (1 - γ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    mul_one_div]
          calc ∑ ω₀ : Fin t.1 → Fin (m + 1),
                ratEXP3PathProb η γ ℓ t.1 ω₀ *
                  (∑ a : Fin (m + 1),
                    ratEXP3Dist η γ ℓ t.1 ω₀ a *
                      (normWeights (ratEXP3Weights η γ ℓ t.1 ω₀) a *
                        (iwLoss (ratEXP3Dist η γ ℓ t.1 ω₀) a (ℓ t.1 a) a) ^ 2))
              ≤ ∑ ω₀ : Fin t.1 → Fin (m + 1),
                  ratEXP3PathProb η γ ℓ t.1 ω₀ * (((m + 1 : ℕ) : ℚ) / (1 - γ)) :=
                Finset.sum_le_sum fun ω₀ _ =>
                  mul_le_mul_of_nonneg_left (hstep ω₀)
                    (ratEXP3PathProb_pos hη hγ0 hγlt hℓ t.1 ω₀).le
            _ = ((m + 1 : ℕ) : ℚ) / (1 - γ) := by
                rw [← Finset.sum_mul, ratEXP3PathProb_sum_one hη hγ0 hγlt hℓ t.1, one_mul]
      _ = (((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  -- (4) Average the pathwise potential bound over `ratEXP3PathProb`!
  have hE_path :
      (∑ ω : Fin T → Fin (m + 1),
        ratEXP3PathProb η γ ℓ T ω *
          ∑ t : Fin T,
            normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) -
      (∑ ω : Fin T → Fin (m + 1),
        ratEXP3PathProb η γ ℓ T ω *
          ∑ t : Fin T, ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar) ≤
      ((κ : ℚ) + 1) / η +
        η * ∑ ω : Fin T → Fin (m + 1),
          ratEXP3PathProb η γ ℓ T ω *
            ∑ t : Fin T,
              normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hsum1 :
        ∑ ω : Fin T → Fin (m + 1),
          ratEXP3PathProb η γ ℓ T ω *
            ((∑ t : Fin T,
                normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) -
              ∑ t : Fin T, ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar) ≤
        ∑ ω : Fin T → Fin (m + 1),
          ratEXP3PathProb η γ ℓ T ω *
            (((κ : ℚ) + 1) / η +
              η * ∑ t : Fin T,
                normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left
          (ratEXP3_pathwise_regret_bound hη hγ0 hγlt hℓ hcard T ω aStar)
          (ratEXP3PathProb_pos hη hγ0 hγlt hℓ T ω).le
    have hLrew :
        ∑ ω : Fin T → Fin (m + 1),
          (ratEXP3PathProb η γ ℓ T ω *
              ∑ t : Fin T,
                normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t) -
            ratEXP3PathProb η γ ℓ T ω *
              ∑ t : Fin T, ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar) =
        ∑ ω : Fin T → Fin (m + 1),
          ratEXP3PathProb η γ ℓ T ω *
            ((∑ t : Fin T,
                normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) -
              ∑ t : Fin T, ratEXP3EstLoss η γ ℓ ω t.1 t.2 aStar) :=
      Finset.sum_congr rfl fun ω _ => by ring
    have hRrew :
        ∑ ω : Fin T → Fin (m + 1),
          ratEXP3PathProb η γ ℓ T ω *
            (((κ : ℚ) + 1) / η +
              η * ∑ t : Fin T,
                normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2) =
        ((κ : ℚ) + 1) / η +
          η * ∑ ω : Fin T → Fin (m + 1),
            ratEXP3PathProb η γ ℓ T ω *
              ∑ t : Fin T,
                normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        ratEXP3PathProb_sum_one hη hγ0 hγlt hℓ T, one_mul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    linarith
  have hmul_var :
      η * (∑ ω : Fin T → Fin (m + 1),
        ratEXP3PathProb η γ ℓ T ω *
          ∑ t : Fin T,
            normWeights (ratEXP3Weights η γ ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              (ratEXP3EstLoss η γ ℓ ω t.1 t.2 (ω t)) ^ 2) ≤
      (η * ((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
    have h := mul_le_mul_of_nonneg_left hE_var_le hη.le
    have heq : η * ((((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ)) =
        (η * ((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by ring
    linarith
  unfold ratEXP3ExpectedRegret
  linarith

/-- **Explicit Minimax-Optimal `O(√(K * T * log₂ K))` Tuned `ℚ`-Exact Bandit Regret Corollary
(`ratEXP3_sqrt_regret_rat`)**:
With purely rational parameters
`γ = 1 / (2 * (Nat.sqrt T + 1))` (explicit positive exploration floor!) and
`η = (Nat.sqrt (κ + 1) + 1) / (Nat.sqrt ((m + 1) * T) + 1)`,
`ratEXP3` achieves expected external bandit regret
`≤ (7 / 2) * (√(κ + 1) + 1) * (√((m + 1) * T) + 1)` — completely `ℝ`-free! -/
theorem ratEXP3_sqrt_regret_rat {ℓ : ℕ → Fin (m + 1) → ℚ}
    (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {κ : ℕ} (hcard : m + 1 ≤ 2 ^ κ) (T : ℕ) (aStar : Fin (m + 1)) :
    let γ : ℚ := 1 / (2 * ((Nat.sqrt T : ℚ) + 1))
    let η : ℚ := ((Nat.sqrt (κ + 1) : ℚ) + 1) / ((Nat.sqrt ((m + 1) * T) : ℚ) + 1)
    ratEXP3ExpectedRegret η γ ℓ T aStar ≤
      (7 / 2 : ℚ) * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((m + 1) * T) : ℚ) + 1) := by
  intro γ η
  have hsqT_pos : (0 : ℚ) < (Nat.sqrt T : ℚ) + 1 := by positivity
  have hsqKT_pos : (0 : ℚ) < (Nat.sqrt ((m + 1) * T) : ℚ) + 1 := by positivity
  have hsqK_pos : (0 : ℚ) < (Nat.sqrt (κ + 1) : ℚ) + 1 := by positivity
  have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ_half : γ ≤ 1 / 2 := by
    dsimp [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℚ) (Nat.sqrt T)]
  have hγlt : γ < 1 := lt_of_le_of_lt hγ_half (by norm_num)
  have hη : 0 < η := div_pos hsqK_pos hsqKT_pos
  have hbase := ratEXP3_expected_regret_bound_rat hη hγ0 hγlt hℓ hcard T aStar
  have hT_le_sq : (T : ℚ) ≤ ((Nat.sqrt T : ℚ) + 1) ^ 2 := by
    have h : T ≤ (Nat.sqrt T + 1) * (Nat.sqrt T + 1) := le_of_lt (Nat.lt_succ_sqrt T)
    have hq : (T : ℚ) ≤ ((Nat.sqrt T + 1 : ℕ) : ℚ) * ((Nat.sqrt T + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith [sq ((Nat.sqrt T : ℚ) + 1)]
  have hKT_le_sq : ((m + 1 : ℕ) : ℚ) * (T : ℚ) ≤ ((Nat.sqrt ((m + 1) * T) : ℚ) + 1) ^ 2 := by
    have h : (m + 1) * T ≤ (Nat.sqrt ((m + 1) * T) + 1) * (Nat.sqrt ((m + 1) * T) + 1) :=
      le_of_lt (Nat.lt_succ_sqrt ((m + 1) * T))
    have hq : (((m + 1) * T : ℕ) : ℚ) ≤
        ((Nat.sqrt ((m + 1) * T) + 1 : ℕ) : ℚ) * ((Nat.sqrt ((m + 1) * T) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq ⊢
    linarith [sq ((Nat.sqrt ((m + 1) * T) : ℚ) + 1)]
  have hκ_le_sq : (κ : ℚ) + 1 ≤ ((Nat.sqrt (κ + 1) : ℚ) + 1) ^ 2 := by
    have h : κ + 1 ≤ (Nat.sqrt (κ + 1) + 1) * (Nat.sqrt (κ + 1) + 1) :=
      le_of_lt (Nat.lt_succ_sqrt (κ + 1))
    have hq : ((κ + 1 : ℕ) : ℚ) ≤
        ((Nat.sqrt (κ + 1) + 1 : ℕ) : ℚ) * ((Nat.sqrt (κ + 1) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith [sq ((Nat.sqrt (κ + 1) : ℚ) + 1)]
  have hsqT_le_sqKT : (Nat.sqrt T : ℚ) + 1 ≤ (Nat.sqrt ((m + 1) * T) : ℚ) + 1 := by
    have h : T ≤ (m + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos m)
    have h2 : Nat.sqrt T ≤ Nat.sqrt ((m + 1) * T) := Nat.sqrt_le_sqrt h
    have hq : (Nat.sqrt T : ℚ) ≤ (Nat.sqrt ((m + 1) * T) : ℚ) := by exact_mod_cast h2
    linarith
  have hterm1 : γ * (T : ℚ) ≤
      (1 / 2 : ℚ) * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((m + 1) * T) : ℚ) + 1) := by
    have h1 : γ * (T : ℚ) ≤ (1 / 2 : ℚ) * ((Nat.sqrt T : ℚ) + 1) := by
      dsimp [γ]
      have hden : (0 : ℚ) < 2 * ((Nat.sqrt T : ℚ) + 1) := by positivity
      rw [one_div_mul_eq_div, div_le_iff₀ hden]
      nlinarith
    have h1K : (1 : ℚ) ≤ (Nat.sqrt (κ + 1) : ℚ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℚ) (Nat.sqrt (κ + 1))]
    nlinarith
  have hterm2 : ((κ : ℚ) + 1) / η ≤
      ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((m + 1) * T) : ℚ) + 1) := by
    dsimp [η]
    rw [div_div_eq_mul_div, div_le_iff₀ hsqK_pos]
    nlinarith
  have hterm3 : (η * ((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) ≤
      2 * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((m + 1) * T) : ℚ) + 1) := by
    have h1γ_ge : (1 / 2 : ℚ) ≤ 1 - γ := by linarith
    have hinv_le : 1 / (1 - γ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℚ) < 1 - γ)]
      linarith
    have hrew : (η * ((m + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) =
        (1 / (1 - γ)) * (η * (((m + 1 : ℕ) : ℚ) * (T : ℚ))) := by ring
    rw [hrew]
    have hηKT : η * (((m + 1 : ℕ) : ℚ) * (T : ℚ)) ≤
        ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((m + 1) * T) : ℚ) + 1) := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ hsqKT_pos]
      nlinarith
    have hηKT_nn : 0 ≤ η * (((m + 1 : ℕ) : ℚ) * (T : ℚ)) := by positivity
    calc (1 / (1 - γ)) * (η * (((m + 1 : ℕ) : ℚ) * (T : ℚ)))
        ≤ 2 * (η * (((m + 1 : ℕ) : ℚ) * (T : ℚ))) :=
          mul_le_mul_of_nonneg_right hinv_le hηKT_nn
      _ ≤ 2 * (((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((m + 1) * T) : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left hηKT (by norm_num)
      _ = 2 * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((m + 1) * T) : ℚ) + 1) := by ring
  linarith

/-! ### §1.2 Direct Linear-MWU `ratEXP3Linear` Bridge to `Online.mwu_additive_regret_bound` -/

/-- Direct reuse of `Online.mwu_additive_regret_bound` for linear multiplicative weights
`w_{t+1}(a) = w_t(a) * (1 - η * ℓ̂_t(a))` on any importance-weighted loss stream `estLoss`
satisfying `0 ≤ estLoss t a ≤ (m + 1) / γ` and `η * ((m + 1) / γ) ≤ 1/4`! -/
theorem ratEXP3Linear_pathwise_regret_bound {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ)
    (hstep : η * (((m + 1 : ℕ) : ℚ) / γ) ≤ 1 / 4)
    {estLoss : ℕ → Fin (m + 1) → ℚ}
    (hest : ∀ t a, 0 ≤ estLoss t a ∧ estLoss t a ≤ ((m + 1 : ℕ) : ℚ) / γ)
    {κ : ℕ} (hcard : m + 1 ≤ 2 ^ κ) (T : ℕ) (aStar : Fin (m + 1)) :
    (∑ t ∈ Finset.range T, mwuExpLoss η estLoss t) -
      (∑ t ∈ Finset.range T, estLoss t aStar) ≤
      ((κ : ℚ) + 1 / 2) / η + 6 * η * (((m + 1 : ℕ) : ℚ) / γ) ^ 2 * (T : ℚ) := by
  let B : ℚ := ((m + 1 : ℕ) : ℚ) / γ
  have hKpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hBpos : 0 < B := div_pos hKpos hγ0
  have hBne : B ≠ 0 := ne_of_gt hBpos
  let η' : ℚ := η * B
  let L' : ℕ → Fin (m + 1) → ℚ := fun t a => estLoss t a / B
  have hη'0 : 0 < η' := mul_pos hη hBpos
  have hη'4 : η' ≤ 1 / 4 := hstep
  have hL' : ∀ t a, 0 ≤ L' t a ∧ L' t a ≤ 1 := fun t a =>
    ⟨div_nonneg (hest t a).1 hBpos.le, (div_le_one hBpos).mpr (hest t a).2⟩
  have hcard' : Fintype.card (Fin (m + 1)) ≤ 2 ^ κ := by simpa using hcard
  have hreg := mwu_additive_regret_bound hη'0 hη'4 hL' hcard' T aStar
  have hw_eq : ∀ t a, mwuWeights η' L' t a = mwuWeights η estLoss t a := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro a
      unfold mwuWeights
      rw [ih a]
      have hmul : η' * L' t a = η * estLoss t a := by
        dsimp [η', L']; field_simp [hBne]
      rw [hmul]
  have hdist_eq : ∀ t a, mwuDist η' L' t a = mwuDist η estLoss t a := fun t a => by
    unfold mwuDist mwuTotal
    simp_rw [hw_eq]
  have hexp_eq : ∀ t, mwuExpLoss η' L' t = mwuExpLoss η estLoss t / B := fun t => by
    unfold mwuExpLoss
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hdist_eq t a]
    dsimp [L']
    ring
  simp_rw [hexp_eq] at hreg
  have hL'_sum : ∑ t ∈ Finset.range T, L' t aStar =
      (∑ t ∈ Finset.range T, estLoss t aStar) / B := by
    dsimp [L']; rw [Finset.sum_div]
  rw [← Finset.sum_div, hL'_sum, ← sub_div, div_le_iff₀ hBpos] at hreg
  have hrhs : (((κ : ℚ) + 1 / 2) / η' + 6 * η' * (T : ℚ)) * B =
      ((κ : ℚ) + 1 / 2) / η + 6 * η * B ^ 2 * (T : ℚ) := by
    dsimp [η']
    have hηne : η ≠ 0 := ne_of_gt hη
    field_simp [hηne, hBne]
  linarith

end RationalEXP3

/-! ## §2 Bandit Defensive Forecasting (Partial-Feedback Calibration / Critic Regret) -/

section BanditDefensiveForecasting

variable {ι : Type*} [Fintype ι]

/-- Importance-weighted partial-feedback critic weight: returns `c / q` when the outcome is
queried (`z = true`) and `0` otherwise. -/
def iwCritic (c q : ℚ) (z : Bool) : ℚ :=
  if z then c / q else 0

/-- Importance-weighted partial-feedback calibration gain `iwCritic c q z * (y - p)`. -/
def iwCriticGain (c q p y : ℚ) (z : Bool) : ℚ :=
  iwCritic c q z * (y - p)

/-- **Exact Unbiasedness of Partial-Feedback Importance-Weighted Critics
(`bandit_critic_unbiased`)**:
When outcome `y` is queried with probability `q ≠ 0`, BOTH `iwCritic` and `iwCriticGain` are
exact unbiased estimators in `ℚ`! -/
theorem bandit_critic_unbiased {q : ℚ} (hq : q ≠ 0) (c p y : ℚ) :
    q * iwCritic c q true + (1 - q) * iwCritic c q false = c ∧
    q * iwCriticGain c q p y true + (1 - q) * iwCriticGain c q p y false = c * (y - p) := by
  unfold iwCriticGain iwCritic
  simp only [↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero, add_zero]
  constructor
  · exact mul_div_cancel₀ c hq
  · field_simp [hq]

/-- **Exact Second Moment Bound for Partial-Feedback Critics (`bandit_critic_second_moment_le`)**:
If `|c| ≤ B`, `p, y ∈ [0, 1]`, and `0 < γ ≤ q`, then the expected squared importance-weighted
calibration step is bounded by `B^2 / γ`! -/
theorem bandit_critic_second_moment_le {c q p y B γ : ℚ} (hγ : 0 < γ) (hq : γ ≤ q)
    (hc : |c| ≤ B) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    q * iwCriticGain c q p y true ^ 2 + (1 - q) * iwCriticGain c q p y false ^ 2 ≤
      B ^ 2 / γ := by
  have hqpos : 0 < q := lt_of_lt_of_le hγ hq
  have hqne : q ≠ 0 := ne_of_gt hqpos
  unfold iwCriticGain iwCritic
  simp only [↓reduceIte, Bool.false_eq_true, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]
  have hrew : q * (c / q * (y - p)) ^ 2 = (c * (y - p)) ^ 2 / q := by
    field_simp [hqne]
  rw [hrew]
  have hdiff_abs : |y - p| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hB0 : 0 ≤ B := le_trans (abs_nonneg c) hc
  have hprod_abs : |c * (y - p)| ≤ B := by
    rw [abs_mul]
    calc |c| * |y - p| ≤ B * 1 := mul_le_mul hc hdiff_abs (abs_nonneg _) hB0
      _ = B := mul_one B
  have hsq : (c * (y - p)) ^ 2 ≤ B ^ 2 := by
    have h := mul_le_mul hprod_abs hprod_abs (abs_nonneg _) hB0
    rwa [← sq, ← sq, sq_abs] at h
  calc (c * (y - p)) ^ 2 / q ≤ B ^ 2 / q := div_le_div_of_nonneg_right hsq hqpos.le
    _ ≤ B ^ 2 / γ := div_le_div_of_nonneg_left (sq_nonneg B) hγ hq

/-- Product Bernoulli probability of a binary query trajectory `z : Fin T → Bool` under query
probabilities `q : ℕ → ℚ`. -/
def queryPathProb (q : ℕ → ℚ) : (T : ℕ) → (Fin T → Bool) → ℚ
  | 0, _ => 1
  | T + 1, z =>
    queryPathProb q T (Fin.init z) *
      (if z (Fin.last T) then q T else 1 - q T)

theorem queryPathProb_snoc (q : ℕ → ℚ) (T : ℕ) (z' : Fin T → Bool) (b : Bool) :
    queryPathProb q (T + 1) (Fin.snoc z' b) =
      queryPathProb q T z' * (if b then q T else 1 - q T) := by
  conv_lhs => unfold queryPathProb
  simp only [Fin.init_snoc, Fin.snoc_last]

theorem queryPathProb_nonneg {q : ℕ → ℚ} (hq : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (T : ℕ) (z : Fin T → Bool) : 0 ≤ queryPathProb q T z := by
  induction T with
  | zero => exact zero_le_one
  | succ T ih =>
    unfold queryPathProb
    refine mul_nonneg (ih (Fin.init z)) ?_
    split_ifs
    · exact (hq T).1
    · linarith [(hq T).2]

theorem queryPathProb_sum_one (q : ℕ → ℚ) (T : ℕ) :
    ∑ z : Fin T → Bool, queryPathProb q T z = 1 := by
  induction T with
  | zero => simp [queryPathProb]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hinner : ∀ z' : Fin T → Bool,
        ∑ b : Bool, queryPathProb q (T + 1) (Fin.snoc z' b) = queryPathProb q T z' := by
      intro z'
      rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hinner]
    exact ih

theorem queryPathProb_expect_prefix (q : ℕ → ℚ) {T t : ℕ} (h : t ≤ T)
    (F : (Fin t → Bool) → ℚ) :
    ∑ z : Fin T → Bool, queryPathProb q T z * F (pathPrefix h z) =
      ∑ z' : Fin t → Bool, queryPathProb q t z' * F z' := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero h
    subst ht0
    simp [pathPrefix_refl]
  | succ T ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp [pathPrefix_refl]
    · have hle : t ≤ T := Nat.le_of_lt_succ hlt
      rw [sum_fin_succ_eq_sum_snoc]
      have hinner : ∀ z' : Fin T → Bool,
          ∑ b : Bool,
            queryPathProb q (T + 1) (Fin.snoc z' b) * F (pathPrefix h (Fin.snoc z' b)) =
          queryPathProb q T z' * F (pathPrefix hle z') := by
        intro z'
        rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc,
          pathPrefix_snoc_of_le hle z' true, pathPrefix_snoc_of_le hle z' false]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      simp_rw [hinner]
      exact ih hle

/-! ### §2.1 Bandit Blackwell Calibration (Price-Independent Critics, Zero Bisection Slack) -/

/-- Single-step Blackwell forecast from cumulative importance-weighted calibration state `S` and
context vector `c`: outputs `1` if `∑ i, S i * c i ≥ 0` and `0` otherwise, giving exact
nonpositive steering `(∑ i, S i * c i) * (y - p) ≤ 0` for EVERY `y ∈ [0, 1]`! -/
def banditBlackwellAction (c S : ι → ℚ) : ℚ :=
  if 0 ≤ ∑ i : ι, S i * c i then 1 else 0

theorem banditBlackwellAction_in_unit (c S : ι → ℚ) :
    0 ≤ banditBlackwellAction c S ∧ banditBlackwellAction c S ≤ 1 := by
  unfold banditBlackwellAction
  split_ifs <;> norm_num

theorem banditBlackwellAction_steering (c S : ι → ℚ) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∑ i : ι, S i * (c i * (y - banditBlackwellAction c S))) ≤ 0 := by
  have hfac : ∑ i : ι, S i * (c i * (y - banditBlackwellAction c S)) =
      (∑ i : ι, S i * c i) * (y - banditBlackwellAction c S) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfac]
  unfold banditBlackwellAction
  split_ifs with h
  · exact mul_nonpos_of_nonneg_of_nonpos h (by linarith)
  · have hneg := (not_le.mp h).le
    rw [sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hneg hy0

/-- Cumulative importance-weighted calibration state along binary query prefix `z : Fin t → Bool`
against price-independent critics `ctx : ι → ℕ → ℚ` and outcomes `y : ℕ → ℚ`. -/
def banditBlackwellState (ctx : ι → ℕ → ℚ) (q y : ℕ → ℚ) :
    (t : ℕ) → (Fin t → Bool) → ι → ℚ
  | 0, _ => fun _ => 0
  | t + 1, z =>
    let S := banditBlackwellState ctx q y t (Fin.init z)
    let p := banditBlackwellAction (fun i => ctx i t) S
    fun i => S i + iwCriticGain (ctx i t) (q t) p (y t) (z (Fin.last t))

theorem banditBlackwellState_snoc (ctx : ι → ℕ → ℚ) (q y : ℕ → ℚ)
    (t : ℕ) (z' : Fin t → Bool) (b : Bool) (i : ι) :
    banditBlackwellState ctx q y (t + 1) (Fin.snoc z' b) i =
      banditBlackwellState ctx q y t z' i +
        iwCriticGain (ctx i t) (q t)
          (banditBlackwellAction (fun j => ctx j t) (banditBlackwellState ctx q y t z'))
          (y t) b := by
  conv_lhs => unfold banditBlackwellState
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Forecast output at round `t` given query prefix `z : Fin t → Bool`. -/
def banditBlackwellForecast (ctx : ι → ℕ → ℚ) (q y : ℕ → ℚ)
    (t : ℕ) (z : Fin t → Bool) : ℚ :=
  banditBlackwellAction (fun i => ctx i t) (banditBlackwellState ctx q y t z)

/-- **Pathwise Bandit Blackwell Bound (`bandit_blackwell_pathwise_regret_rat`)**:
Even on a single deterministic query sequence `z : ℕ → Bool`, the importance-weighted cumulative
critic state satisfies `(S_T i)^2 ≤ |ι| * (B / γ)^2 * T`! -/
theorem bandit_blackwell_pathwise_regret_rat {ctx : ι → ℕ → ℚ} {B γ : ℚ}
    (hγ : 0 < γ) (hctx : ∀ i t, |ctx i t| ≤ B)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1)
    (z : ℕ → Bool) (T : ℕ) (i : ι) :
    (banditBlackwellState ctx q y T (fun k => z k.1) i) ^ 2 ≤
      (Fintype.card ι : ℚ) * (B / γ) ^ 2 * (T : ℚ) := by
  have hpot : ∀ t : ℕ,
      defensivePot (banditBlackwellState ctx q y t (fun k => z k.1)) ≤
        (Fintype.card ι : ℚ) * (B / γ) ^ 2 * (t : ℚ) := by
    intro t
    induction t with
    | zero =>
      simp [banditBlackwellState, defensivePot]
    | succ t ih =>
      set S := banditBlackwellState ctx q y t (fun k => z k.1)
      set p := banditBlackwellAction (fun j => ctx j t) S
      have hinit : Fin.init (fun k : Fin (t + 1) => z k.1) = fun k : Fin t => z k.1 := rfl
      have hlast : (fun k : Fin (t + 1) => z k.1) (Fin.last t) = z t := rfl
      have hSsucc : banditBlackwellState ctx q y (t + 1) (fun k => z k.1) =
          fun j => S j + iwCriticGain (ctx j t) (q t) p (y t) (z t) := by
        funext j; unfold banditBlackwellState; rw [hinit, hlast]
      rw [hSsucc]
      have hexpand :
          defensivePot (fun j => S j + iwCriticGain (ctx j t) (q t) p (y t) (z t)) =
            defensivePot S +
              2 * (∑ j : ι, S j * iwCriticGain (ctx j t) (q t) p (y t) (z t)) +
              ∑ j : ι, iwCriticGain (ctx j t) (q t) p (y t) (z t) ^ 2 := by
        unfold defensivePot
        calc ∑ j : ι, (S j + iwCriticGain (ctx j t) (q t) p (y t) (z t)) ^ 2
            = ∑ j : ι, (S j ^ 2 + 2 * (S j * iwCriticGain (ctx j t) (q t) p (y t) (z t)) +
                iwCriticGain (ctx j t) (q t) p (y t) (z t) ^ 2) :=
              Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j : ι, S j ^ 2) +
                2 * (∑ j : ι, S j * iwCriticGain (ctx j t) (q t) p (y t) (z t)) +
                ∑ j : ι, iwCriticGain (ctx j t) (q t) p (y t) (z t) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hexpand]
      have hqpos : 0 < q t := lt_of_lt_of_le hγ (hq t)
      have hsteer : ∑ j : ι, S j * iwCriticGain (ctx j t) (q t) p (y t) (z t) ≤ 0 := by
        cases hzt : z t
        · simp [iwCriticGain, iwCritic]
        · have hrew : ∑ j : ι, S j * iwCriticGain (ctx j t) (q t) p (y t) true =
              (1 / q t) * ∑ j : ι, S j * (ctx j t * (y t - p)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold iwCriticGain iwCritic; simp only [↓reduceIte]; ring
          rw [hrew]
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hqpos.le)
            (banditBlackwellAction_steering (fun j => ctx j t) S (hy t).1 (hy t).2)
      have hnorm : ∑ j : ι, iwCriticGain (ctx j t) (q t) p (y t) (z t) ^ 2 ≤
          (Fintype.card ι : ℚ) * (B / γ) ^ 2 := by
        have hp := banditBlackwellAction_in_unit (fun j => ctx j t) S
        calc ∑ j : ι, iwCriticGain (ctx j t) (q t) p (y t) (z t) ^ 2
            ≤ ∑ _j : ι, (B / γ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              cases hzt : z t
              · simp only [iwCriticGain, iwCritic, Bool.false_eq_true, ↓reduceIte, zero_mul,
                  ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
                exact sq_nonneg _
              · unfold iwCriticGain iwCritic; simp only [↓reduceIte]
                have hdiff : |y t - p| ≤ 1 := by
                  rw [abs_le]; constructor <;> linarith [(hy t).1, (hy t).2, hp.1, hp.2]
                have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hctx j t)
                have habs : |ctx j t / q t * (y t - p)| ≤ B / γ := by
                  rw [abs_mul, abs_div, abs_of_pos hqpos]
                  calc |ctx j t| / q t * |y t - p|
                      ≤ (B / γ) * 1 :=
                        mul_le_mul (le_trans (div_le_div_of_nonneg_right (hctx j t) hqpos.le)
                          (div_le_div_of_nonneg_left hB0 hγ (hq t))) hdiff (abs_nonneg _)
                          (div_nonneg hB0 hγ.le)
                    _ = B / γ := mul_one _
                have hsq := mul_le_mul habs habs (abs_nonneg _) (div_nonneg hB0 hγ.le)
                rwa [← sq, ← sq, sq_abs] at hsq
          _ = (Fintype.card ι : ℚ) * (B / γ) ^ 2 := by simp
      push_cast
      linarith
  have hsingle : (banditBlackwellState ctx q y T (fun k => z k.1) i) ^ 2 ≤
      defensivePot (banditBlackwellState ctx q y T (fun k => z k.1)) :=
    Finset.single_le_sum (f := fun j => (banditBlackwellState ctx q y T (fun k => z k.1) j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_trans hsingle (hpot T)

/-- **FLAGSHIP BANDIT BLACKWELL EXPECTED CALIBRATION REGRET THEOREM
(`bandit_blackwell_expected_regret_rat`)**:
Under partial feedback where outcome `y_t ∈ [0, 1]` is queried only with probability
`q_t ∈ [γ, 1]` (`0 < γ ≤ 1`), for EVERY `[-B, B]`-bounded critic bank `ctx : ι → ℕ → ℚ`,
EVERY horizon `T`, and EVERY critic `i : ι`:
`(E_z[∑_{t < T} ctx i t * (y t - p_t)]) ^ 2 ≤ (|ι| * B^2 / γ) * T`!
(i.e. `|E[true calibration error]| ≤ B * √(|ι| * T / γ)`, purely over `ℚ`!) -/
theorem bandit_blackwell_expected_regret_rat {ctx : ι → ℕ → ℚ} {B γ : ℚ}
    (hγ : 0 < γ) (hctx : ∀ i t, |ctx i t| ≤ B)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1)
    (T : ℕ) (i : ι) :
    (∑ z : Fin T → Bool, queryPathProb q T z *
        ∑ t : Fin T,
          ctx i t.1 *
            (y t.1 - banditBlackwellForecast ctx q y t.1 (pathPrefix (Nat.le_of_lt t.2) z))) ^ 2 ≤
      ((Fintype.card ι : ℚ) * B ^ 2 / γ) * (T : ℚ) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  -- Step 1: Exact unbiasedness `E[S_T i] = E[∑_{t < T} ctx i t * (y t - p_t)]`
  have hunbiased : ∀ k : ℕ,
      ∑ z : Fin k → Bool, queryPathProb q k z * banditBlackwellState ctx q y k z i =
      ∑ z : Fin k → Bool, queryPathProb q k z *
        ∑ t : Fin k,
          ctx i t.1 *
            (y t.1 - banditBlackwellForecast ctx q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)) := by
    intro k
    induction k with
    | zero => simp [banditBlackwellState]
    | succ k ih =>
      rw [sum_fin_succ_eq_sum_snoc, sum_fin_succ_eq_sum_snoc]
      have hL : ∀ z' : Fin k → Bool,
          ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              banditBlackwellState ctx q y (k + 1) (Fin.snoc z' b) i =
          queryPathProb q k z' * banditBlackwellState ctx q y k z' i +
            queryPathProb q k z' *
              (ctx i k * (y k - banditBlackwellForecast ctx q y k z')) := by
        intro z'
        rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc,
          banditBlackwellState_snoc, banditBlackwellState_snoc]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hqne : q k ≠ 0 := ne_of_gt (lt_of_lt_of_le hγ (hq k).1)
        set S := banditBlackwellState ctx q y k z'
        set p := banditBlackwellAction (fun j => ctx j k) S
        have hub := (bandit_critic_unbiased hqne (ctx i k) p (y k)).2
        have halg :
            queryPathProb q k z' * q k * (S i + iwCriticGain (ctx i k) (q k) p (y k) true) +
              queryPathProb q k z' * (1 - q k) *
                (S i + iwCriticGain (ctx i k) (q k) p (y k) false) =
            queryPathProb q k z' * S i +
              queryPathProb q k z' *
                (q k * iwCriticGain (ctx i k) (q k) p (y k) true +
                  (1 - q k) * iwCriticGain (ctx i k) (q k) p (y k) false) := by ring
        rw [halg, hub]
        rfl
      have hR : ∀ z' : Fin k → Bool,
          ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              (∑ t : Fin (k + 1),
                ctx i t.1 *
                  (y t.1 - banditBlackwellForecast ctx q y t.1
                    (pathPrefix (Nat.le_of_lt t.2) (Fin.snoc z' b)))) =
          queryPathProb q k z' *
              (∑ t : Fin k,
                ctx i t.1 *
                  (y t.1 - banditBlackwellForecast ctx q y t.1
                    (pathPrefix (Nat.le_of_lt t.2) z'))) +
            queryPathProb q k z' *
              (ctx i k * (y k - banditBlackwellForecast ctx q y k z')) := by
        intro z'
        have hsum_split : ∀ b : Bool,
            (∑ t : Fin (k + 1),
              ctx i t.1 *
                (y t.1 - banditBlackwellForecast ctx q y t.1
                  (pathPrefix (Nat.le_of_lt t.2) (Fin.snoc z' b)))) =
            (∑ t : Fin k,
              ctx i t.1 *
                (y t.1 - banditBlackwellForecast ctx q y t.1
                  (pathPrefix (Nat.le_of_lt t.2) z'))) +
              ctx i k * (y k - banditBlackwellForecast ctx q y k z') := fun b => by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            have hp : pathPrefix (Nat.le_of_lt (Fin.castSucc t).2) (Fin.snoc z' b) =
                pathPrefix (Nat.le_of_lt t.2) z' :=
              pathPrefix_snoc_of_le (Nat.le_of_lt t.2) z' b
            rw [hp]; rfl
          · have hp : pathPrefix (Nat.le_of_lt (Fin.last k).2) (Fin.snoc z' b) = z' := by
              funext j
              dsimp only [pathPrefix]
              have hcast : (Fin.castLE (Nat.le_of_lt (Fin.last k).2) j : Fin (k + 1)) =
                  Fin.castSucc j := rfl
              rw [hcast, Fin.snoc_castSucc]
            rw [hp]; rfl
        simp_rw [hsum_split]
        rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      simp_rw [hL, hR]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih]
  -- Step 2: Expected potential bound `E[Φ(S_T)] ≤ (|ι| * B^2 / γ) * T`
  have hEpot : ∀ k : ℕ,
      ∑ z : Fin k → Bool, queryPathProb q k z * defensivePot (banditBlackwellState ctx q y k z) ≤
        ((Fintype.card ι : ℚ) * B ^ 2 / γ) * (k : ℚ) := by
    intro k
    induction k with
    | zero => simp [banditBlackwellState, defensivePot]
    | succ k ih =>
      rw [sum_fin_succ_eq_sum_snoc]
      have hstep : ∀ z' : Fin k → Bool,
          ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              defensivePot (banditBlackwellState ctx q y (k + 1) (Fin.snoc z' b)) ≤
          queryPathProb q k z' *
            (defensivePot (banditBlackwellState ctx q y k z') +
              (Fintype.card ι : ℚ) * B ^ 2 / γ) := by
        intro z'
        set S := banditBlackwellState ctx q y k z'
        set p := banditBlackwellAction (fun j => ctx j k) S
        have hp := banditBlackwellAction_in_unit (fun j => ctx j k) S
        rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
        have hStrue : banditBlackwellState ctx q y (k + 1) (Fin.snoc z' true) =
            fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) true :=
          funext fun j => banditBlackwellState_snoc ctx q y k z' true j
        have hSfalse : banditBlackwellState ctx q y (k + 1) (Fin.snoc z' false) =
            fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) false :=
          funext fun j => banditBlackwellState_snoc ctx q y k z' false j
        rw [hStrue, hSfalse]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hfac :
            queryPathProb q k z' * q k *
                defensivePot (fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) true) +
              queryPathProb q k z' * (1 - q k) *
                defensivePot (fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) false) =
            queryPathProb q k z' *
              (q k * defensivePot (fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) true) +
                (1 - q k) *
                  defensivePot (fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) false)) := by
          ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_left ?_ (queryPathProb_nonneg hq01 k z')
        have hexp :
            q k * defensivePot (fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) true) +
              (1 - q k) *
                defensivePot (fun j => S j + iwCriticGain (ctx j k) (q k) p (y k) false) =
            defensivePot S +
              2 * ∑ j : ι, S j *
                (q k * iwCriticGain (ctx j k) (q k) p (y k) true +
                  (1 - q k) * iwCriticGain (ctx j k) (q k) p (y k) false) +
              ∑ j : ι,
                (q k * iwCriticGain (ctx j k) (q k) p (y k) true ^ 2 +
                  (1 - q k) * iwCriticGain (ctx j k) (q k) p (y k) false ^ 2) := by
          unfold defensivePot
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hexp]
        have hqne : q k ≠ 0 := ne_of_gt (lt_of_lt_of_le hγ (hq k).1)
        have hcross :
            ∑ j : ι, S j *
              (q k * iwCriticGain (ctx j k) (q k) p (y k) true +
                (1 - q k) * iwCriticGain (ctx j k) (q k) p (y k) false) ≤ 0 := by
          have hrew : ∀ j : ι,
              q k * iwCriticGain (ctx j k) (q k) p (y k) true +
                (1 - q k) * iwCriticGain (ctx j k) (q k) p (y k) false =
              ctx j k * (y k - p) := fun j =>
            (bandit_critic_unbiased hqne (ctx j k) p (y k)).2
          simp_rw [hrew]
          exact banditBlackwellAction_steering (fun j => ctx j k) S (hy k).1 (hy k).2
        have hvar :
            ∑ j : ι,
              (q k * iwCriticGain (ctx j k) (q k) p (y k) true ^ 2 +
                (1 - q k) * iwCriticGain (ctx j k) (q k) p (y k) false ^ 2) ≤
            (Fintype.card ι : ℚ) * B ^ 2 / γ := by
          calc ∑ j : ι,
                (q k * iwCriticGain (ctx j k) (q k) p (y k) true ^ 2 +
                  (1 - q k) * iwCriticGain (ctx j k) (q k) p (y k) false ^ 2)
              ≤ ∑ _j : ι, B ^ 2 / γ :=
                Finset.sum_le_sum fun j _ =>
                  bandit_critic_second_moment_le hγ (hq k).1 (hctx j k) hp.1 hp.2 (hy k).1 (hy k).2
            _ = (Fintype.card ι : ℚ) * B ^ 2 / γ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
        linarith
      calc ∑ z' : Fin k → Bool, ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              defensivePot (banditBlackwellState ctx q y (k + 1) (Fin.snoc z' b))
          ≤ ∑ z' : Fin k → Bool,
              queryPathProb q k z' *
                (defensivePot (banditBlackwellState ctx q y k z') +
                  (Fintype.card ι : ℚ) * B ^ 2 / γ) :=
            Finset.sum_le_sum fun z' _ => hstep z'
        _ = (∑ z' : Fin k → Bool,
              queryPathProb q k z' * defensivePot (banditBlackwellState ctx q y k z')) +
              (Fintype.card ι : ℚ) * B ^ 2 / γ := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, queryPathProb_sum_one q k, one_mul]
        _ ≤ ((Fintype.card ι : ℚ) * B ^ 2 / γ) * ((k + 1 : ℕ) : ℚ) := by
            push_cast; linarith
  -- Step 3: Apply `ℚ`-exact Cauchy–Schwarz `sq_expect_le_expect_sq`!
  rw [← hunbiased T]
  calc (∑ z : Fin T → Bool, queryPathProb q T z * banditBlackwellState ctx q y T z i) ^ 2
      ≤ ∑ z : Fin T → Bool, queryPathProb q T z * (banditBlackwellState ctx q y T z i) ^ 2 :=
        sq_expect_le_expect_sq (queryPathProb_nonneg hq01 T) (queryPathProb_sum_one q T) _
    _ ≤ ∑ z : Fin T → Bool, queryPathProb q T z *
          defensivePot (banditBlackwellState ctx q y T z) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum
              (f := fun j => (banditBlackwellState ctx q y T z j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            (queryPathProb_nonneg hq01 T z)
    _ ≤ ((Fintype.card ι : ℚ) * B ^ 2 / γ) * (T : ℚ) := hEpot T

/-! ### §2.2 Bandit Defensive Forecasting for Continuous Price-Dependent Critics -/

/-- Cumulative importance-weighted state of partial-feedback **Defensive Forecasting**
using 1D rational bisection `DefensiveLI.defensiveAction` on continuous `L`-Lipschitz critics
`c : ι → ℕ → ℚ → ℚ` that may inspect TODAY'S forecast `p_t`! -/
def banditDefensiveState (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (q y : ℕ → ℚ) :
    (t : ℕ) → (Fin t → Bool) → ι → ℚ
  | 0, _ => fun _ => 0
  | t + 1, z =>
    let G := banditDefensiveState c L q y t (Fin.init z)
    let p := defensiveAction c L G t
    fun i => G i + iwCriticGain (c i t p) (q t) p (y t) (z (Fin.last t))

theorem banditDefensiveState_snoc (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (q y : ℕ → ℚ)
    (t : ℕ) (z' : Fin t → Bool) (b : Bool) (i : ι) :
    banditDefensiveState c L q y (t + 1) (Fin.snoc z' b) i =
      banditDefensiveState c L q y t z' i +
        iwCriticGain (c i t (defensiveAction c L (banditDefensiveState c L q y t z') t)) (q t)
          (defensiveAction c L (banditDefensiveState c L q y t z') t) (y t) b := by
  conv_lhs => unfold banditDefensiveState
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Forecast emitted on round `t` by partial-feedback Defensive Forecasting. -/
def banditDefensiveForecast (c : ι → ℕ → ℚ → ℚ) (L : ℚ) (q y : ℕ → ℚ)
    (t : ℕ) (z : Fin t → Bool) : ℚ :=
  defensiveAction c L (banditDefensiveState c L q y t z) t

/-- **FLAGSHIP BANDIT DEFENSIVE FORECASTING THEOREM (`bandit_defensive_expected_regret_rat`)**:
Even when critics `c : ι → ℕ → ℚ → ℚ` are **continuous `L`-Lipschitz functions of TODAY'S
forecast `p_t`** AND outcomes `y_t ∈ [0, 1]` are only queried with probability `q_t ∈ [γ, 1]`,
1D bisection `DefensiveLI.defensiveAction` + importance-weighted updates achieve:
`(E_z[∑_{t < T} c i t p_t * (y t - p_t)]) ^ 2 ≤ (2 + |ι| * B^2 / γ) * T`! -/
theorem bandit_defensive_expected_regret_rat {c : ι → ℕ → ℚ → ℚ} {L B γ : ℚ}
    (hγ : 0 < γ)
    (hlip : ∀ i t, IsLipschitzOnUnit (c i t) L)
    (hbound : ∀ i t p, 0 ≤ p → p ≤ 1 → |c i t p| ≤ B)
    {q : ℕ → ℚ} (hq : ∀ t, γ ≤ q t ∧ q t ≤ 1)
    {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1)
    (T : ℕ) (i : ι) :
    (∑ z : Fin T → Bool, queryPathProb q T z *
        ∑ t : Fin T,
          let p := banditDefensiveForecast c L q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
          c i t.1 p * (y t.1 - p)) ^ 2 ≤
      (2 + (Fintype.card ι : ℚ) * B ^ 2 / γ) * (T : ℚ) := by
  have hq01 : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t => ⟨le_trans hγ.le (hq t).1, (hq t).2⟩
  -- Step 1: Exact unbiasedness `E[G_T i] = E[∑ c i t p_t * (y t - p_t)]`
  have hunbiased : ∀ k : ℕ,
      ∑ z : Fin k → Bool, queryPathProb q k z * banditDefensiveState c L q y k z i =
      ∑ z : Fin k → Bool, queryPathProb q k z *
        ∑ t : Fin k,
          let p := banditDefensiveForecast c L q y t.1 (pathPrefix (Nat.le_of_lt t.2) z)
          c i t.1 p * (y t.1 - p) := by
    intro k
    induction k with
    | zero => simp [banditDefensiveState]
    | succ k ih =>
      rw [sum_fin_succ_eq_sum_snoc, sum_fin_succ_eq_sum_snoc]
      have hL : ∀ z' : Fin k → Bool,
          ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              banditDefensiveState c L q y (k + 1) (Fin.snoc z' b) i =
          queryPathProb q k z' * banditDefensiveState c L q y k z' i +
            queryPathProb q k z' *
              (let p := banditDefensiveForecast c L q y k z'; c i k p * (y k - p)) := by
        intro z'
        rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc,
          banditDefensiveState_snoc, banditDefensiveState_snoc]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hqne : q k ≠ 0 := ne_of_gt (lt_of_lt_of_le hγ (hq k).1)
        set G := banditDefensiveState c L q y k z'
        set p := defensiveAction c L G k
        have hub := (bandit_critic_unbiased hqne (c i k p) p (y k)).2
        have halg :
            queryPathProb q k z' * q k * (G i + iwCriticGain (c i k p) (q k) p (y k) true) +
              queryPathProb q k z' * (1 - q k) *
                (G i + iwCriticGain (c i k p) (q k) p (y k) false) =
            queryPathProb q k z' * G i +
              queryPathProb q k z' *
                (q k * iwCriticGain (c i k p) (q k) p (y k) true +
                  (1 - q k) * iwCriticGain (c i k p) (q k) p (y k) false) := by ring
        rw [halg, hub]
        rfl
      have hR : ∀ z' : Fin k → Bool,
          ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              (∑ t : Fin (k + 1),
                let p := banditDefensiveForecast c L q y t.1
                  (pathPrefix (Nat.le_of_lt t.2) (Fin.snoc z' b))
                c i t.1 p * (y t.1 - p)) =
          queryPathProb q k z' *
              (∑ t : Fin k,
                let p := banditDefensiveForecast c L q y t.1 (pathPrefix (Nat.le_of_lt t.2) z')
                c i t.1 p * (y t.1 - p)) +
            queryPathProb q k z' *
              (let p := banditDefensiveForecast c L q y k z'; c i k p * (y k - p)) := by
        intro z'
        have hsum_split : ∀ b : Bool,
            (∑ t : Fin (k + 1),
              let p := banditDefensiveForecast c L q y t.1
                (pathPrefix (Nat.le_of_lt t.2) (Fin.snoc z' b))
              c i t.1 p * (y t.1 - p)) =
            (∑ t : Fin k,
              let p := banditDefensiveForecast c L q y t.1 (pathPrefix (Nat.le_of_lt t.2) z')
              c i t.1 p * (y t.1 - p)) +
              (let p := banditDefensiveForecast c L q y k z'; c i k p * (y k - p)) := fun b => by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            have hp : pathPrefix (Nat.le_of_lt (Fin.castSucc t).2) (Fin.snoc z' b) =
                pathPrefix (Nat.le_of_lt t.2) z' :=
              pathPrefix_snoc_of_le (Nat.le_of_lt t.2) z' b
            dsimp only
            rw [hp]; rfl
          · have hp : pathPrefix (Nat.le_of_lt (Fin.last k).2) (Fin.snoc z' b) = z' := by
              funext j
              dsimp only [pathPrefix]
              have hcast : (Fin.castLE (Nat.le_of_lt (Fin.last k).2) j : Fin (k + 1)) =
                  Fin.castSucc j := rfl
              rw [hcast, Fin.snoc_castSucc]
            dsimp only
            rw [hp]; rfl
        simp_rw [hsum_split]
        rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      simp_rw [hL, hR]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih]
  -- Step 2: Expected quadratic potential bound `E[Φ(G_T)] ≤ (2 + |ι| * B^2 / γ) * T`
  set C : ℚ := 2 + (Fintype.card ι : ℚ) * B ^ 2 / γ
  have hEpot : ∀ k : ℕ,
      ∑ z : Fin k → Bool,
        queryPathProb q k z * defensivePot (banditDefensiveState c L q y k z) ≤
      C * (k : ℚ) := by
    intro k
    induction k with
    | zero => simp [banditDefensiveState, defensivePot]
    | succ k ih =>
      rw [sum_fin_succ_eq_sum_snoc]
      have hstep : ∀ z' : Fin k → Bool,
          ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              defensivePot (banditDefensiveState c L q y (k + 1) (Fin.snoc z' b)) ≤
          queryPathProb q k z' *
            (defensivePot (banditDefensiveState c L q y k z') + C) := by
        intro z'
        set G := banditDefensiveState c L q y k z'
        set p := defensiveAction c L G k
        have hp := defensiveAction_in_unit c L G k
        rw [Fintype.sum_bool, queryPathProb_snoc, queryPathProb_snoc]
        have hGtrue : banditDefensiveState c L q y (k + 1) (Fin.snoc z' true) =
            fun j => G j + iwCriticGain (c j k p) (q k) p (y k) true :=
          funext fun j => banditDefensiveState_snoc c L q y k z' true j
        have hGfalse : banditDefensiveState c L q y (k + 1) (Fin.snoc z' false) =
            fun j => G j + iwCriticGain (c j k p) (q k) p (y k) false :=
          funext fun j => banditDefensiveState_snoc c L q y k z' false j
        rw [hGtrue, hGfalse]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hfac :
            queryPathProb q k z' * q k *
                defensivePot (fun j => G j + iwCriticGain (c j k p) (q k) p (y k) true) +
              queryPathProb q k z' * (1 - q k) *
                defensivePot (fun j => G j + iwCriticGain (c j k p) (q k) p (y k) false) =
            queryPathProb q k z' *
              (q k * defensivePot (fun j => G j + iwCriticGain (c j k p) (q k) p (y k) true) +
                (1 - q k) *
                  defensivePot (fun j => G j + iwCriticGain (c j k p) (q k) p (y k) false)) := by
          ring
        rw [hfac]
        refine mul_le_mul_of_nonneg_left ?_ (queryPathProb_nonneg hq01 k z')
        have hexp :
            q k * defensivePot (fun j => G j + iwCriticGain (c j k p) (q k) p (y k) true) +
              (1 - q k) *
                defensivePot (fun j => G j + iwCriticGain (c j k p) (q k) p (y k) false) =
            defensivePot G +
              2 * ∑ j : ι, G j *
                (q k * iwCriticGain (c j k p) (q k) p (y k) true +
                  (1 - q k) * iwCriticGain (c j k p) (q k) p (y k) false) +
              ∑ j : ι,
                (q k * iwCriticGain (c j k p) (q k) p (y k) true ^ 2 +
                  (1 - q k) * iwCriticGain (c j k p) (q k) p (y k) false ^ 2) := by
          unfold defensivePot
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hexp]
        have hqne : q k ≠ 0 := ne_of_gt (lt_of_lt_of_le hγ (hq k).1)
        have hD_lip : IsLipschitzOnUnit (defensiveDir c G k) ((∑ j : ι, |G j|) * L) :=
          IsLipschitzOnUnit.sum_mul G (fun j => c j k) (fun j => hlip j k)
        have hsteer : defensiveDir c G k p * (y k - p) ≤ 1 :=
          le_trans
            (defensiveForecast_steering_bound (defensiveDir c G k) hD_lip
              (defensivePrecision L G) (hy k).1 (hy k).2)
            (div_two_pow_bisectSteps_le_one _)
        have hcross :
            ∑ j : ι, G j *
              (q k * iwCriticGain (c j k p) (q k) p (y k) true +
                (1 - q k) * iwCriticGain (c j k p) (q k) p (y k) false) ≤ 1 := by
          have hrew : ∀ j : ι,
              q k * iwCriticGain (c j k p) (q k) p (y k) true +
                (1 - q k) * iwCriticGain (c j k p) (q k) p (y k) false =
              c j k p * (y k - p) := fun j =>
            (bandit_critic_unbiased hqne (c j k p) p (y k)).2
          simp_rw [hrew]
          have hdir : ∑ j : ι, G j * (c j k p * (y k - p)) = defensiveDir c G k p * (y k - p) := by
            unfold defensiveDir
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hdir]
          exact hsteer
        have hvar :
            ∑ j : ι,
              (q k * iwCriticGain (c j k p) (q k) p (y k) true ^ 2 +
                (1 - q k) * iwCriticGain (c j k p) (q k) p (y k) false ^ 2) ≤
            (Fintype.card ι : ℚ) * B ^ 2 / γ := by
          calc ∑ j : ι,
                (q k * iwCriticGain (c j k p) (q k) p (y k) true ^ 2 +
                  (1 - q k) * iwCriticGain (c j k p) (q k) p (y k) false ^ 2)
              ≤ ∑ _j : ι, B ^ 2 / γ :=
                Finset.sum_le_sum fun j _ =>
                  bandit_critic_second_moment_le hγ (hq k).1 (hbound j k p hp.1 hp.2)
                    hp.1 hp.2 (hy k).1 (hy k).2
            _ = (Fintype.card ι : ℚ) * B ^ 2 / γ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
        dsimp only [C]
        linarith
      calc ∑ z' : Fin k → Bool, ∑ b : Bool,
            queryPathProb q (k + 1) (Fin.snoc z' b) *
              defensivePot (banditDefensiveState c L q y (k + 1) (Fin.snoc z' b))
          ≤ ∑ z' : Fin k → Bool,
              queryPathProb q k z' * (defensivePot (banditDefensiveState c L q y k z') + C) :=
            Finset.sum_le_sum fun z' _ => hstep z'
        _ = (∑ z' : Fin k → Bool,
              queryPathProb q k z' * defensivePot (banditDefensiveState c L q y k z')) + C := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, queryPathProb_sum_one q k, one_mul]
        _ ≤ C * ((k + 1 : ℕ) : ℚ) := by
            push_cast; linarith
  -- Step 3: Conclude by Cauchy–Schwarz!
  rw [← hunbiased T]
  calc (∑ z : Fin T → Bool, queryPathProb q T z * banditDefensiveState c L q y T z i) ^ 2
      ≤ ∑ z : Fin T → Bool, queryPathProb q T z * (banditDefensiveState c L q y T z i) ^ 2 :=
        sq_expect_le_expect_sq (queryPathProb_nonneg hq01 T) (queryPathProb_sum_one q T) _
    _ ≤ ∑ z : Fin T → Bool, queryPathProb q T z *
          defensivePot (banditDefensiveState c L q y T z) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum
              (f := fun j => (banditDefensiveState c L q y T z j) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            (queryPathProb_nonneg hq01 T z)
    _ ≤ C * (T : ℚ) := hEpot T

end BanditDefensiveForecasting

/-! ## §3 `InfraDist`-Monad POMDPs (Knightian Belief Propagation & Bellman Optimality) -/

section InfraPOMDP

/-- A finite Knightian **Infra-POMDP (`InfraPOMDP S A O`)** over `ℚ`:
* `trans : S → A → InfraDist S`: Knightian transition infra-kernel (sub-unit `sa`-measures).
* `obs : S → InfraDist O`: Knightian observation infra-kernel (sub-unit `sa`-measures).
* `rew : S → A → ℚ`: bounded immediate stage reward.
* `γ : ℚ`: rational discount factor `0 ≤ γ < 1`. -/
structure InfraPOMDP (S A O : Type) [Fintype S] [Fintype O] where
  /-- Knightian transition infra-kernel `trans s a : InfraDist S`. -/
  trans : S → A → InfraDist S
  /-- Every transition `sa`-measure has sub-unit mass `≤ 1`. -/
  trans_mass_le_one : ∀ s a (i : (trans s a).Idx), ((trans s a).val i).mass ≤ 1
  /-- Knightian observation infra-kernel `obs s : InfraDist O`. -/
  obs : S → InfraDist O
  /-- Every observation `sa`-measure has sub-unit mass `≤ 1`. -/
  obs_mass_le_one : ∀ s (i : (obs s).Idx), ((obs s).val i).mass ≤ 1
  /-- Immediate stage reward `rew s a`. -/
  rew : S → A → ℚ
  /-- Rational discount factor `γ ∈ [0, 1)`. -/
  γ : ℚ
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

variable {S A O : Type} [Fintype S] [Fintype O]

/-- Monadic one-step Knightian belief transition `b >>= (fun s => P.trans s a)`. -/
def InfraPOMDP.beliefStep [DecidableEq S] (P : InfraPOMDP S A O) (b : InfraDist S) (a : A) :
    InfraDist S :=
  b.bind (fun s => P.trans s a)

/-- Monadic joint next-state-and-observation Knightian distribution:
`jointNext b a = (b >>= trans · a) >>= (fun s' => obs s' >>= (fun o => pure (s', o)))`. -/
def InfraPOMDP.jointNext [DecidableEq S] [DecidableEq O] (P : InfraPOMDP S A O)
    (b : InfraDist S) (a : A) : InfraDist (S × O) :=
  (b.bind (fun s => P.trans s a)).bind
    (fun s' => (P.obs s').bind (fun o => InfraDist.pure (s', o)))

/-- Monadic next-observation Knightian distribution `obsDist b a = (b >>= trans · a) >>= obs`. -/
def InfraPOMDP.obsDist [DecidableEq S] (P : InfraPOMDP S A O) (b : InfraDist S) (a : A) :
    InfraDist O :=
  (b.bind (fun s => P.trans s a)).bind P.obs

/-- Multi-step monadic open-loop belief rollout along an action list `as : List A`. -/
def InfraPOMDP.beliefRollout [DecidableEq S] (P : InfraPOMDP S A O) (b : InfraDist S) :
    List A → InfraDist S
  | [] => b
  | a :: as => P.beliefRollout (P.beliefStep b a) as

/-- **One-Step Monadic Belief Evaluation (`infraPOMDP_belief_step_eval`)**:
Directly via `InfraDist.eval_bind`:
`(P.beliefStep b a).eval V = b.eval (fun s => (P.trans s a).eval V)`! -/
theorem infraPOMDP_belief_step_eval [DecidableEq S] (P : InfraPOMDP S A O) (b : InfraDist S)
    (a : A) (V : S → ℚ) :
    (P.beliefStep b a).eval V = b.eval (fun s => (P.trans s a).eval V) :=
  InfraDist.eval_bind b (fun s => P.trans s a) V

/-- **Joint Next-State & Observation Monadic Evaluation (`infraPOMDP_jointNext_eval`)**:
Nested `InfraDist.eval_bind` + `InfraDist.eval_pure` reduces joint Knightian `(s', o)`
expectation to iterated Bellman evaluation! -/
theorem infraPOMDP_jointNext_eval [DecidableEq S] [DecidableEq O] (P : InfraPOMDP S A O)
    (b : InfraDist S) (a : A) (W : S × O → ℚ) :
    (P.jointNext b a).eval W =
      b.eval (fun s => (P.trans s a).eval (fun s' => (P.obs s').eval (fun o => W (s', o)))) := by
  unfold InfraPOMDP.jointNext
  rw [InfraDist.eval_bind, InfraDist.eval_bind]
  congr 1; funext s
  congr 1; funext s'
  rw [InfraDist.eval_bind]
  congr 1; funext o
  exact InfraDist.eval_pure (s', o) W

/-- **Next-Observation Monadic Evaluation (`infraPOMDP_obsDist_eval`)**. -/
theorem infraPOMDP_obsDist_eval [DecidableEq S] (P : InfraPOMDP S A O) (b : InfraDist S)
    (a : A) (f : O → ℚ) :
    (P.obsDist b a).eval f =
      b.eval (fun s => (P.trans s a).eval (fun s' => (P.obs s').eval f)) := by
  unfold InfraPOMDP.obsDist
  rw [InfraDist.eval_bind, InfraDist.eval_bind]

/-- Sub-unit mass preservation under `InfraPOMDP.beliefStep` via `AMeasure.mass_bind`. -/
theorem infraPOMDP_beliefStep_mass_le_one [DecidableEq S] (P : InfraPOMDP S A O) {b : InfraDist S}
    (hb : ∀ i, (b.val i).mass ≤ 1) (a : A) (p : (P.beliefStep b a).Idx) :
    ((P.beliefStep b a).val p).mass ≤ 1 := by
  change ((b.val p.1).bind (fun s => (P.trans s a).val (p.2 s))).mass ≤ 1
  rw [AMeasure.mass_bind]
  calc ∑ s : S, (b.val p.1).m s * ((P.trans s a).val (p.2 s)).mass
      ≤ ∑ s : S, (b.val p.1).m s * 1 :=
        Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (P.trans_mass_le_one s a (p.2 s)) ((b.val p.1).m_nonneg s)
    _ = (b.val p.1).mass := by simp [AMeasure.mass]
    _ ≤ 1 := hb p.1

/-- **Reward-Augmented Discounted `sa`-Measure Transition Kernel (`InfraPOMDP.rewardKernel`)**:
Encodes immediate stage reward `P.rew s a` into the affine offset `b` and discount `P.γ` into
the measure weights `m`, so that `InfraDist.bind` executes exact discounted Bellman backup! -/
def InfraPOMDP.rewardKernel (P : InfraPOMDP S A O) (a : A) (s : S) : InfraDist S where
  Idx := (P.trans s a).Idx
  idxFintype := (P.trans s a).idxFintype
  idxNonempty := (P.trans s a).idxNonempty
  val i :=
    { m := fun s' => P.γ * ((P.trans s a).val i).m s'
      b := P.rew s a + P.γ * ((P.trans s a).val i).b
      m_nonneg := fun s' => mul_nonneg P.γ_nonneg (((P.trans s a).val i).m_nonneg s') }

/-- Exact evaluation of `rewardKernel`:
`(P.rewardKernel a s).eval V = P.rew s a + P.γ * (P.trans s a).eval V`! -/
theorem InfraPOMDP.rewardKernel_eval (P : InfraPOMDP S A O) (a : A) (s : S) (V : S → ℚ) :
    (P.rewardKernel a s).eval V = P.rew s a + P.γ * (P.trans s a).eval V := by
  have hval : ∀ i : (P.trans s a).Idx,
      ((P.rewardKernel a s).val i).eval V = P.rew s a + P.γ * ((P.trans s a).val i).eval V := by
    intro i
    unfold AMeasure.eval InfraPOMDP.rewardKernel
    dsimp only
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ x : S, P.γ * ((P.trans s a).val i).m x * V x =
        ∑ x : S, P.γ * (((P.trans s a).val i).m x * V x) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hsum]
    ring
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := (P.trans s a).eval_exists V
    calc (P.rewardKernel a s).eval V
        ≤ ((P.rewardKernel a s).val i₀).eval V := (P.rewardKernel a s).eval_le V i₀
      _ = P.rew s a + P.γ * ((P.trans s a).val i₀).eval V := hval i₀
      _ = P.rew s a + P.γ * (P.trans s a).eval V := by rw [← hi₀]
  · rw [InfraDist.le_eval_iff]
    intro i
    rw [hval i]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((P.trans s a).eval_le V i) P.γ_nonneg)

/-- `H`-step open-loop monadic reward-augmented belief rollout using `InfraDist.bind`. -/
def InfraPOMDP.rewardRollout [DecidableEq S] (P : InfraPOMDP S A O) (π : ℕ → A) :
    ℕ → InfraDist S → InfraDist S
  | 0, b => b
  | H + 1, b => P.rewardRollout (fun t => π (t + 1)) H (b.bind (P.rewardKernel (π 0)))

/-- `H`-step state-level discounted dynamic programming value under open-loop plan `π : ℕ → A`
with terminal continuation `V : S → ℚ`. -/
def InfraPOMDP.horizonStateVal (P : InfraPOMDP S A O) (π : ℕ → A) (V : S → ℚ) : ℕ → S → ℚ
  | 0, s => V s
  | H + 1, s =>
    P.rew s (π 0) + P.γ * (P.trans s (π 0)).eval (P.horizonStateVal (fun t => π (t + 1)) V H)

/-- **FLAGSHIP `H`-STEP BELLMAN MONAD INTERCHANGE (`infraPOMDP_bellman_monad_interchange`)**:
For **EVERY** horizon `H`, **EVERY** open-loop action plan `π : ℕ → A`, **EVERY** Knightian
initial belief `b : InfraDist S`, and **EVERY** terminal payoff `V : S → ℚ`:
`(P.rewardRollout π H b).eval V = b.eval (P.horizonStateVal π V H)`!
Multi-step monadic `InfraDist.bind` lookahead equals exact backward dynamic programming! -/
theorem infraPOMDP_bellman_monad_interchange [DecidableEq S] (P : InfraPOMDP S A O)
    (π : ℕ → A) (V : S → ℚ) (H : ℕ) (b : InfraDist S) :
    (P.rewardRollout π H b).eval V = b.eval (P.horizonStateVal π V H) := by
  induction H generalizing π b with
  | zero => rfl
  | succ H ih =>
    unfold InfraPOMDP.rewardRollout
    rw [ih (fun t => π (t + 1)) (b.bind (P.rewardKernel (π 0))), InfraDist.eval_bind]
    congr 1; funext s
    rw [P.rewardKernel_eval]
    rfl

/-- **Closed-Loop Observation-Contingent Finite-Horizon POMDP Policy Tree (`ObsPolicy A O H`)**:
At horizon `H + 1`, selects action `a : A` and branches on the realized observation `o : O`
into an `H`-step continuation policy `cont o`. -/
inductive ObsPolicy (A O : Type) : ℕ → Type
  | stop : ObsPolicy A O 0
  | step {H : ℕ} (a : A) (cont : O → ObsPolicy A O H) : ObsPolicy A O (H + 1)

/-- Reward-augmented joint `(s', o)` transition kernel `S → InfraDist (S × O)` encoding immediate
reward `P.rew s a`, discount `P.γ`, transition `P.trans s a`, and observation `P.obs s'`. -/
def InfraPOMDP.rewardObsKernel [DecidableEq S] [DecidableEq O] (P : InfraPOMDP S A O)
    (a : A) (s : S) : InfraDist (S × O) :=
  (P.rewardKernel a s).bind (fun s' => (P.obs s').bind (fun o => InfraDist.pure (s', o)))

/-- Exact state-level value of a closed-loop observation-contingent POMDP policy `π`. -/
def InfraPOMDP.policyStateVal (P : InfraPOMDP S A O) :
    ∀ {H : ℕ}, ObsPolicy A O H → S → ℚ
  | 0, ObsPolicy.stop, _ => 0
  | _ + 1, ObsPolicy.step a cont, s =>
    P.rew s a + P.γ * (P.trans s a).eval (fun s' => (P.obs s').eval (fun o =>
      P.policyStateVal (cont o) s'))

/-- **Closed-Loop Observation-Contingent Bellman Monad Interchange
(`infraPOMDP_obsPolicy_bellman_interchange`)**:
One-step monadic `b.bind (P.rewardObsKernel a)` lookahead over joint `(s', o)` continuation
values equals the exact Knightian belief evaluation `b.eval (P.policyStateVal (step a cont))`! -/
theorem infraPOMDP_obsPolicy_bellman_interchange [DecidableEq S] [DecidableEq O]
    (P : InfraPOMDP S A O) {H : ℕ} (b : InfraDist S) (a : A) (cont : O → ObsPolicy A O H) :
    (b.bind (P.rewardObsKernel a)).eval (fun so => P.policyStateVal (cont so.2) so.1) =
      b.eval (P.policyStateVal (ObsPolicy.step a cont)) := by
  unfold InfraPOMDP.rewardObsKernel
  rw [InfraDist.eval_bind]
  congr 1; funext s
  rw [InfraDist.eval_bind, P.rewardKernel_eval]
  change P.rew s a + P.γ * (P.trans s a).eval _ =
    P.rew s a + P.γ * (P.trans s a).eval _
  congr 2; congr 1; funext s'
  rw [InfraDist.eval_bind]
  congr 1; funext o
  exact InfraDist.eval_pure (s', o) (fun so => P.policyStateVal (cont so.2) so.1)

section FiniteActionOptimality

variable {k : ℕ}

/-- Finite-horizon optimal state value `optHorizonVal H s` for an `InfraPOMDP S (Fin (k + 1)) O`
(full-state Bellman upper benchmark bounding every closed-loop observation policy!). -/
def InfraPOMDP.optHorizonVal (P : InfraPOMDP S (Fin (k + 1)) O) : ℕ → S → ℚ
  | 0, _ => 0
  | H + 1, s =>
    finMax (fun a : Fin (k + 1) =>
      P.rew s a + P.γ * (P.trans s a).eval (P.optHorizonVal H))

/-- **Bellman Optimality Upper Bound over All Observation Policies
(`infraPOMDP_optHorizonVal_ge_policy`)**:
When every observation `sa`-measure is a crisp probability measure (`mass = 1, b = 0`),
NO closed-loop observation-contingent `H`-step policy `π` can exceed `P.optHorizonVal H`! -/
theorem infraPOMDP_optHorizonVal_ge_policy (P : InfraPOMDP S (Fin (k + 1)) O)
    (hobs_prob : ∀ s (i : (P.obs s).Idx), ((P.obs s).val i).IsProb) :
    ∀ {H : ℕ} (π : ObsPolicy (Fin (k + 1)) O H) (s : S),
      P.policyStateVal π s ≤ P.optHorizonVal H s
  | 0, ObsPolicy.stop, _ => le_rfl
  | H + 1, ObsPolicy.step a cont, s => by
    change P.rew s a + P.γ * (P.trans s a).eval
        (fun s' => (P.obs s').eval (fun o => P.policyStateVal (cont o) s')) ≤
      finMax (fun a' : Fin (k + 1) =>
        P.rew s a' + P.γ * (P.trans s a').eval (P.optHorizonVal H))
    refine le_trans ?_ (le_finMax (fun a' : Fin (k + 1) =>
      P.rew s a' + P.γ * (P.trans s a').eval (P.optHorizonVal H)) a)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ P.γ_nonneg)
    refine (P.trans s a).eval_mono fun s' => ?_
    obtain ⟨j₀, _⟩ := (P.obs s').eval_exists (fun o => P.policyStateVal (cont o) s')
    calc (P.obs s').eval (fun o => P.policyStateVal (cont o) s')
        ≤ ((P.obs s').val j₀).eval (fun o => P.policyStateVal (cont o) s') :=
          (P.obs s').eval_le _ j₀
      _ ≤ ((P.obs s').val j₀).eval (fun _ => P.optHorizonVal H s') :=
          ((P.obs s').val j₀).eval_mono fun o =>
            infraPOMDP_optHorizonVal_ge_policy P hobs_prob (cont o) s'
      _ = P.optHorizonVal H s' := by
          unfold AMeasure.eval
          rw [(hobs_prob s' j₀).2, add_zero, ← Finset.sum_mul]
          have hm : ∑ x : O, ((P.obs s').val j₀).m x = 1 := (hobs_prob s' j₀).1
          rw [hm, one_mul]

/-- **Conservative `InfraLIDT`-Style Monadic Action Selector (`InfraPOMDP.conservativeAction`)**:
Selects `finArgMax` over `(P.beliefStep b a).eval V` across all actions `a : Fin (k + 1)`. -/
def InfraPOMDP.conservativeAction [DecidableEq S] (P : InfraPOMDP S (Fin (k + 1)) O)
    (b : InfraDist S) (V : S → ℚ) : Fin (k + 1) :=
  finArgMax (fun a : Fin (k + 1) => (P.beliefStep b a).eval V)

/-- Conservative reward-and-observation-aware monadic action selector over
`b.bind (P.rewardObsKernel a)`. -/
def InfraPOMDP.conservativeObsAction [DecidableEq S] [DecidableEq O]
    (P : InfraPOMDP S (Fin (k + 1)) O) (b : InfraDist S) (W : S × O → ℚ) : Fin (k + 1) :=
  finArgMax (fun a : Fin (k + 1) => (b.bind (P.rewardObsKernel a)).eval W)

/-- **FLAGSHIP CONSERVATIVE KNIGHTIAN POMDP SAFETY (`infraPOMDP_conservative_action_safe`)**:
1. Choosing `a* := P.conservativeAction b V` guarantees that for **EVERY** safe baseline action
   `a_safe`, **EVERY** Murphy belief measure `i : b.Idx`, and **EVERY** state-contingent Murphy
   transition choice `f : ∀ s, (P.trans s a*).Idx`:
   `(P.beliefStep b a_safe).eval V ≤ ((b.val i).bind (fun s => (P.trans s a*).val (f s))).eval V`!
2. Choosing `aObs := P.conservativeObsAction b W` guarantees that for **EVERY** safe baseline
   `a_safe`, **EVERY** Murphy belief `i : b.Idx`, **EVERY** state-contingent Murphy transition
   `f : ∀ s, (P.trans s aObs).Idx`, and **EVERY** state-contingent Murphy observation
   `g : ∀ s', (P.obs s').Idx`:
   `(b.bind (P.rewardObsKernel a_safe)).eval W` is lower-bounded by the realized joint Murphy
   expected value! -/
theorem infraPOMDP_conservative_action_safe [DecidableEq S] [DecidableEq O]
    (P : InfraPOMDP S (Fin (k + 1)) O)
    (b : InfraDist S) (V : S → ℚ) (W : S × O → ℚ) (a_safe : Fin (k + 1)) :
    (∀ (i : b.Idx) (f : ∀ s : S, (P.trans s (P.conservativeAction b V)).Idx),
      (P.beliefStep b a_safe).eval V ≤
        ((b.val i).bind (fun s => (P.trans s (P.conservativeAction b V)).val (f s))).eval V) ∧
    (∀ (i : b.Idx)
       (f : ∀ s : S, (P.trans s (P.conservativeObsAction b W)).Idx)
       (g : ∀ s' : S, (P.obs s').Idx),
      (b.bind (P.rewardObsKernel a_safe)).eval W ≤
        ((b.val i).bind (fun s =>
          ((P.rewardKernel (P.conservativeObsAction b W) s).val (f s)).bind (fun s' =>
            ((P.obs s').val (g s')).bind (fun o => AMeasure.pure (s', o))))).eval W) := by
  constructor
  · intro i f
    have hmax : (P.beliefStep b a_safe).eval V ≤
        (P.beliefStep b (P.conservativeAction b V)).eval V :=
      finArgMax_spec (fun a : Fin (k + 1) => (P.beliefStep b a).eval V) a_safe
    exact le_trans hmax ((P.beliefStep b (P.conservativeAction b V)).eval_le V (i, f))
  · intro i f g
    have hmax : (b.bind (P.rewardObsKernel a_safe)).eval W ≤
        (b.bind (P.rewardObsKernel (P.conservativeObsAction b W))).eval W :=
      finArgMax_spec (fun a : Fin (k + 1) => (b.bind (P.rewardObsKernel a)).eval W) a_safe
    let idx : (b.bind (P.rewardObsKernel (P.conservativeObsAction b W))).Idx :=
      (i, fun s => (f s, fun s' => (g s', fun _ => ())))
    exact le_trans hmax
      ((b.bind (P.rewardObsKernel (P.conservativeObsAction b W))).eval_le W idx)

end FiniteActionOptimality

end InfraPOMDP

/-! ## §4 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- **Kernel-Verified 2-Arm `ratEXP3` Benchmark (`bench_ratEXP3_2arm`)**:
On a 2-arm bandit (`Fin 2`) with exploration `γ = 1/4`, learning rate `η = 1/2`, and losses
`ℓ = (1/2, 1)`:
1. Initial distribution `p_0 = (1/2, 1/2)` satisfies `exp3Dist_bounds` (`1/8 ≤ p_0 a`, sum `1`).
2. `iwLoss` is **identically unbiased** for both arms (`∑ p_0 a * iwLoss ... = ℓ a`).
3. Playing arm `0` (loss `1/2`) updates `w_0 = (1, 1)` to `w_1 = (2/3, 1)`, shifting the mixed
   play distribution to `p_1 = (17/40, 23/40)` (favoring the unpenalized arm `1` while keeping
   exploration floor `≥ 1/8`!).
4. Concrete horizon `T = 2` expected regret satisfies `ratEXP3_expected_regret_bound_rat`! -/
theorem bench_ratEXP3_2arm :
    let w₀ : Fin 2 → ℚ := fun _ => 1
    let γ : ℚ := 1 / 4
    let η : ℚ := 1 / 2
    let ℓ : Fin 2 → ℚ := ![1 / 2, 1]
    let p₀ := exp3Dist w₀ γ
    let w₁ := ratEXP3Step η γ w₀ 0 (ℓ 0)
    let p₁ := exp3Dist w₁ γ
    (∀ a, γ / 2 ≤ p₀ a) ∧
    (∑ a : Fin 2, p₀ a = 1) ∧
    (∀ a, ∑ a_played : Fin 2, p₀ a_played * iwLoss p₀ a_played (ℓ a_played) a = ℓ a) ∧
    w₁ 0 = 2 / 3 ∧ w₁ 1 = 1 ∧
    p₁ 0 = 17 / 40 ∧ p₁ 1 = 23 / 40 ∧
    ratEXP3ExpectedRegret η γ (fun _ => ℓ) 2 0 ≤ 47 / 6 := by
  intro w₀ γ η ℓ p₀ w₁ p₁
  have hw₀ : ∀ a : Fin 2, 0 < w₀ a := fun _ => zero_lt_one
  have hb := exp3Dist_bounds (m := 1) hw₀ (γ := γ) (by norm_num) (by norm_num)
  have hp₀_pos : ∀ a : Fin 2, 0 < p₀ a := fun a =>
    exp3Dist_pos hw₀ (by norm_num) (by norm_num) a
  have hp₀_val : p₀ 0 = 1 / 2 ∧ p₀ 1 = 1 / 2 := by
    constructor <;>
      (dsimp only [p₀, exp3Dist, normWeights, w₀, γ]; rw [Fin.sum_univ_two]; norm_num)
  have hw₁_val : w₁ 0 = 2 / 3 ∧ w₁ 1 = 1 := by
    constructor
    · dsimp only [w₁, ratEXP3Step, iwLoss, w₀, η, ℓ]
      change 1 / (1 + (1 / 2 : ℚ) * ((1 / 2 : ℚ) / p₀ 0)) = 2 / 3
      rw [hp₀_val.1]; norm_num
    · dsimp only [w₁, ratEXP3Step, iwLoss, w₀, η, ℓ]
      have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
      simp [h10]
  have hp₁_val : p₁ 0 = 17 / 40 ∧ p₁ 1 = 23 / 40 := by
    constructor <;>
      (dsimp only [p₁, exp3Dist, normWeights, γ]; rw [Fin.sum_univ_two, hw₁_val.1, hw₁_val.2];
        norm_num)
  have hreg : ratEXP3ExpectedRegret η γ (fun _ => ℓ) 2 0 ≤ 47 / 6 := by
    have hℓ01 : ∀ (t : ℕ) (a : Fin 2), 0 ≤ ℓ a ∧ ℓ a ≤ 1 := fun _ a => by
      fin_cases a <;> dsimp [ℓ] <;> norm_num
    have h := ratEXP3_expected_regret_bound_rat (m := 1) (η := η) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num) hℓ01 (κ := 1) (by norm_num) 2 0
    have hnum : γ * (2 : ℚ) + ((1 : ℚ) + 1) / η + (η * ((1 + 1 : ℕ) : ℚ) / (1 - γ)) * (2 : ℚ) =
        43 / 6 := by
      dsimp [γ, η]; norm_num
    linarith
  refine ⟨fun a => by simpa using hb.1 a, hb.2.2,
    fun a => iwLoss_unbiased (fun b => ne_of_gt (hp₀_pos b)) ℓ a,
    hw₁_val.1, hw₁_val.2, hp₁_val.1, hp₁_val.2, hreg⟩

/-- **Kernel-Verified Partial-Feedback Critic Benchmark (`bench_bandit_defensive_1critic`)**:
Verifies exact unbiasedness (`3/4`) and sharp second-moment bound (`9/8 ≤ 2`) for a queried
critic (`q = 1/2`, `c = 1`, `p = 1/4`, `y = 1`). -/
theorem bench_bandit_defensive_1critic :
    (1 / 2 : ℚ) * iwCriticGain 1 (1 / 2) (1 / 4) 1 true +
      (1 - 1 / 2) * iwCriticGain 1 (1 / 2) (1 / 4) 1 false = 3 / 4 ∧
    (1 / 2 : ℚ) * iwCriticGain 1 (1 / 2) (1 / 4) 1 true ^ 2 +
      (1 - 1 / 2) * iwCriticGain 1 (1 / 2) (1 / 4) 1 false ^ 2 = 9 / 8 := by
  constructor <;> (unfold iwCriticGain iwCritic; norm_num)

/-- Concrete initial Knightian belief on `Bool`: `P(true) ∈ [1/4, 3/4]`. -/
def benchPOMDPBelief : InfraDist Bool where
  Idx := Bool
  idxFintype := inferInstance
  idxNonempty := ⟨true⟩
  val
    | false =>
        { m := fun b => if b then 1 / 4 else 3 / 4
          b := 0
          m_nonneg := fun b => by cases b <;> norm_num }
    | true =>
        { m := fun b => if b then 3 / 4 else 1 / 4
          b := 0
          m_nonneg := fun b => by cases b <;> norm_num }

/-- Transition `AMeasure` family for `benchInfraPOMDP` with fixed non-dependent index `Bool`:
* Action `0` (`Safe`): stays in `true` with `P(true | true) ∈ [1/2, 1]` and moves from `false` to
  `true` with `P(true | false) ∈ [1/4, 1/2]`.
* Action `1` (`Risky`): optimistic Murphy branch yields `P(true) = 1`, catastrophic Murphy branch
  yields `P(true) = 0`. -/
def benchPOMDPTransVal (s : Bool) (a : Fin 2) (i : Bool) : AMeasure Bool :=
  if a = 0 then
    if s then
      if i then
        { m := fun b => if b then 1 else 0, b := 0, m_nonneg := fun b => by cases b <;> norm_num }
      else
        { m := fun b => if b then 1 / 2 else 1 / 2, b := 0,
          m_nonneg := fun b => by cases b <;> norm_num }
    else
      if i then
        { m := fun b => if b then 1 / 2 else 1 / 2, b := 0,
          m_nonneg := fun b => by cases b <;> norm_num }
      else
        { m := fun b => if b then 1 / 4 else 3 / 4, b := 0,
          m_nonneg := fun b => by cases b <;> norm_num }
  else
    if i then
      { m := fun b => if b then 1 else 0, b := 0, m_nonneg := fun b => by cases b <;> norm_num }
    else
      { m := fun b => if b then 0 else 1, b := 0, m_nonneg := fun b => by cases b <;> norm_num }

/-- Concrete 2-state, 2-action (`0 = Safe`, `1 = Risky`), 2-observation Knightian `InfraPOMDP`. -/
def benchInfraPOMDP : InfraPOMDP Bool (Fin 2) Bool where
  trans s a :=
    { Idx := Bool
      idxFintype := inferInstance
      idxNonempty := ⟨true⟩
      val := benchPOMDPTransVal s a }
  trans_mass_le_one s a i := by
    fin_cases a <;> cases s <;> cases i <;>
      norm_num [benchPOMDPTransVal, AMeasure.mass]
  obs s :=
    { Idx := Bool, idxFintype := inferInstance, idxNonempty := ⟨true⟩
      val := fun
        | false => { m := fun o => if o = s then 3 / 4 else 1 / 4, b := 0,
                     m_nonneg := fun o => by split_ifs <;> norm_num }
        | true => { m := fun o => if o = s then 1 else 0, b := 0,
                    m_nonneg := fun o => by split_ifs <;> norm_num } }
  obs_mass_le_one s i := by
    cases s <;> cases i <;> norm_num [AMeasure.mass]
  rew _ _ := 1 / 2
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

/-- **Kernel-Verified 2-Step Knightian `InfraPOMDP` Benchmark (`bench_infraPOMDP_2step`)**:
Verifies in Lean's kernel:
1. Exact monadic belief propagation `(P.beliefStep b 0).eval V = 5 / 16`,
2. Risky action worst-case value `(P.beliefStep b 1).eval V = 0`,
3. Exact joint next-state & observation monadic evaluation `(P.jointNext b 0).eval W = 15 / 64`
   for `W (s', o) = if s' && o then 1 else 0`, AND
4. Conservative `finArgMax` action selection chooses `Safe` (`0`) over `Risky` (`1`)! -/
theorem bench_infraPOMDP_2step :
    let V : Bool → ℚ := fun s => if s then 1 else 0
    let W : Bool × Bool → ℚ := fun so => if so.1 && so.2 then 1 else 0
    (benchInfraPOMDP.beliefStep benchPOMDPBelief 0).eval V = 5 / 16 ∧
    (benchInfraPOMDP.beliefStep benchPOMDPBelief 1).eval V = 0 ∧
    (benchInfraPOMDP.jointNext benchPOMDPBelief 0).eval W = 15 / 64 ∧
    benchInfraPOMDP.conservativeAction benchPOMDPBelief V = 0 := by
  intro V W
  have hSafe : (benchInfraPOMDP.beliefStep benchPOMDPBelief 0).eval V = 5 / 16 := by
    rw [infraPOMDP_belief_step_eval]
    simp only [InfraDist.eval, AMeasure.eval, benchPOMDPBelief, benchInfraPOMDP,
      benchPOMDPTransVal, finMin_bool, Fintype.sum_bool, V, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hRisky : (benchInfraPOMDP.beliefStep benchPOMDPBelief 1).eval V = 0 := by
    rw [infraPOMDP_belief_step_eval]
    have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
    simp only [InfraDist.eval, AMeasure.eval, benchPOMDPBelief, benchInfraPOMDP,
      benchPOMDPTransVal, h10, finMin_bool, Fintype.sum_bool, V, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hJoint : (benchInfraPOMDP.jointNext benchPOMDPBelief 0).eval W = 15 / 64 := by
    rw [infraPOMDP_jointNext_eval]
    simp only [InfraDist.eval, AMeasure.eval, benchPOMDPBelief, benchInfraPOMDP,
      benchPOMDPTransVal, finMin_bool, Fintype.sum_bool, W, ↓reduceIte, Bool.false_eq_true,
      Bool.and_self, Bool.and_false, Bool.false_and]
    norm_num
  have hAct : benchInfraPOMDP.conservativeAction benchPOMDPBelief V = 0 := by
    unfold InfraPOMDP.conservativeAction
    refine finArgMax_eq_of_strict_max _ 0 fun j hj => ?_
    fin_cases j
    · exact absurd rfl hj
    · dsimp only
      change (benchInfraPOMDP.beliefStep benchPOMDPBelief 1).eval V <
        (benchInfraPOMDP.beliefStep benchPOMDPBelief 0).eval V
      rw [hSafe, hRisky]; norm_num
  exact ⟨hSafe, hRisky, hJoint, hAct⟩

end Benchmarks

end Rati.LogicalInduction.BanditDefensiveLI
