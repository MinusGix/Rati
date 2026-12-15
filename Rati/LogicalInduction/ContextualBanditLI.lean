/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.BanditDefensiveLI

/-!
# Contextual `ℚ`-Exact Bandits & High-Probability Adaptive-Adversary Bounds

This module develops **100% `ℝ`-free, `log`-free, `exp`-free, `Real.sqrt`-free** contextual
bandit learning over finite policy classes and high-probability adaptive-adversary bandit regret
bounds purely over `ℚ`:

## Architecture & Main Results

0. **§0 `ℚ`-Exact Markov, Chebyshev, & Union-Bound Primitives**:
   * Elementary rational concentration tools on any finite distribution `P : Ω → ℚ`:
     `rat_markov_ineq`, `rat_chebyshev_ineq`, `rat_union_bound`, `rat_complement_prob`,
     `rat_var_le_second_moment`, and the tight computable rational ceiling-square-root
     `ratCeilSqrt q := (Nat.sqrt ⌈q⌉₊ : ℚ) + 1` satisfying `q ≤ (ratCeilSqrt q) ^ 2`!

1. **§1 Contextual `ℚ`-Exact Bandits Over Finite Policy Classes `Π` (`contextualRatEXP3`)**:
   * Given arbitrary context space `X`, `K = k + 1` actions (`Fin (k + 1)`), and a finite policy
     class `pol : Fin (M + 1) → X → Fin (k + 1)`, maintains policy weights `w : Fin (M + 1) → ℚ`,
     policy distribution `polDist w π := w π / ∑ j, w j`, and exploration-floored action
     distribution `ctxActionDist pol x w γ a` (`ctxActionDist_bounds`, `ctxActionDist_pos`).
   * Observes ONLY the realized loss `ℓ_t(a_t) ∈ [0, 1]` of the played action `a_t`, forms the
     unbiased policy loss estimator `ctxPolicyEstLoss` (`ctxPolicyEstLoss_unbiased`), and updates
     policy weights via harmonic-damped rational MWU `ctxEXP3Step`.
   * **Exact `K`-Variance Cancellation Independent of `|Π|`**
     (`ctxPolicyEstLoss_weighted_second_moment_le`): grouping the policy-weighted second moment
     by action `a = pol π x` cancels `p a` identically and yields `≤ (k + 1) / (1 - γ)`,
     completely independent of policy class size `M + 1`!
   * **`contextualRatEXP3_expected_regret_bound_rat`**: For ANY oblivious sequence of contexts
     `x : ℕ → X` and `[0, 1]` losses `ℓ`, ANY `η > 0`, `γ ∈ (0, 1)`, `M + 1 ≤ 2 ^ κ`, and ANY
     benchmark policy `π*`:
     `ctxExpectedRegret ≤ γ * T + (κ + 1) / η + (η * (k + 1) / (1 - γ)) * T`!
   * **`contextualRatEXP3_sqrt_regret_rat`**: Explicit rational tuning achieving minimax-optimal
     `O(√((k + 1) * T * (κ + 1)))` = `O(√(K * T * log₂ |Π|))` expected contextual bandit regret!

2. **§2 High-Probability Adaptive-Adversary Bandit Regret Purely over `ℚ`**:
   * Models a fully **adaptive adversary**
     `adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ` whose round-`t` loss vector
     depends arbitrarily on the full past trajectory `hist : Fin t → Fin (k + 1)`.
   * General adaptive martingale-difference engine (`adapt_martingale_mean_zero`,
     `adapt_martingale_second_moment_le`, `adapt_martingale_chebyshev_rat`) exploiting exact
     martingale-difference orthogonality `E[D_t * S_t] = 0` against adaptive adversaries!
   * Applies the engine to the comparator estimation error `estErr` (`adapt_estErr_mean_zero`,
     `adapt_estErr_second_moment_le` proving `E[estErr^2] ≤ ((k + 1) / γ) * T`,
     `adapt_estErr_chebyshev_rat`), the realized-vs-expected learner loss `playErr`, the
     MWU-weighted estimated-loss deviation `qEstErr`, and the Markov-bounded pathwise variance
     `varSum`.
   * Combines all four concentration bounds with `ratEXP3_pathwise_regret_bound` (reused directly
     via per-trajectory oblivious reduction `adapt_pathwise_regret_bound`!) to prove the explicit
     **`1 - δ` High-Probability Adaptive-Adversary Bandit Regret Theorem**
     **`adapt_bandit_high_prob_regret_rat`** purely over `ℚ`!

3. **§3 Kernel-Verified Concrete Rational Benchmarks**:
   * **`bench_contextualRatEXP3`**: 2-context (`Bool`), 2-action (`Fin 2`), 4-policy (`Fin 4`)
     contextual bandit verifying `ctxActionDist_bounds`, `ctxPolicyEstLoss_unbiased`, exact
     `K`-variance cancellation `5 / 4 ≤ 2 / (1 - γ)`, and concrete 1-step weight update.
   * **`bench_adapt_martingale_orthogonality`**: 2-round genuinely adaptive adversary (round-1
     loss flips based on round-0 played action) verifying `E[estErr] = 0`,
     `E[estErr^2] ≤ (2 / γ) * 2`, and exact Chebyshev tail bound in Lean's kernel!
-/

namespace Rati.LogicalInduction.ContextualBanditLI

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.Online Rati.LogicalInduction.BanditDefensiveLI

/-! ## §0 `ℚ`-Exact Markov, Chebyshev, & Union-Bound Primitives -/

section RatProbabilityHelpers

/-- **Computable `ℚ`-Exact Ceiling Square Root (`ratCeilSqrt`)**:
`ratCeilSqrt q = Nat.sqrt ⌈q⌉₊ + 1` is strictly positive and satisfies `q ≤ (ratCeilSqrt q) ^ 2`
for EVERY `q : ℚ`, with ZERO `ℝ` and ZERO `Real.sqrt`! -/
def ratCeilSqrt (q : ℚ) : ℚ :=
  (Nat.sqrt ⌈q⌉₊ : ℚ) + 1

theorem ratCeilSqrt_pos (q : ℚ) : 0 < ratCeilSqrt q := by
  unfold ratCeilSqrt
  positivity

theorem le_ratCeilSqrt_sq (q : ℚ) : q ≤ (ratCeilSqrt q) ^ 2 := by
  unfold ratCeilSqrt
  have h1 : q ≤ (⌈q⌉₊ : ℚ) := Nat.le_ceil q
  have h2 : ⌈q⌉₊ ≤ (Nat.sqrt ⌈q⌉₊ + 1) * (Nat.sqrt ⌈q⌉₊ + 1) :=
    le_of_lt (Nat.lt_succ_sqrt ⌈q⌉₊)
  have h3 : (⌈q⌉₊ : ℚ) ≤
      ((Nat.sqrt ⌈q⌉₊ + 1 : ℕ) : ℚ) * ((Nat.sqrt ⌈q⌉₊ + 1 : ℕ) : ℚ) := by
    exact_mod_cast h2
  push_cast at h3
  linarith [sq ((Nat.sqrt ⌈q⌉₊ : ℚ) + 1)]

/-- **`ℚ`-Exact Markov Inequality (`rat_markov_ineq`)**:
For any nonnegative finite weights `P : Ω → ℚ`, nonnegative random variable `Z : Ω → ℚ`, and
threshold `λ > 0`:
`P(Z ≥ λ) ≤ E[Z] / λ`! -/
theorem rat_markov_ineq {Ω : Type*} [Fintype Ω] {P : Ω → ℚ} (hP : ∀ ω, 0 ≤ P ω)
    {Z : Ω → ℚ} (hZ : ∀ ω, 0 ≤ Z ω) {lam : ℚ} (hlam : 0 < lam) :
    ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ Z ω), P ω ≤
      (∑ ω : Ω, P ω * Z ω) / lam := by
  rw [le_div_iff₀ hlam, Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ Z ω), P ω * lam
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ Z ω), P ω * Z ω :=
        Finset.sum_le_sum fun ω hω =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hP ω)
    _ ≤ ∑ ω : Ω, P ω * Z ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun ω _ _ => mul_nonneg (hP ω) (hZ ω)

/-- **`ℚ`-Exact Chebyshev Inequality (`rat_chebyshev_ineq`)**:
For any nonnegative finite weights `P : Ω → ℚ`, random variable `X : Ω → ℚ`, and `λ > 0`:
`P(|X| ≥ λ) ≤ E[X ^ 2] / λ ^ 2`! -/
theorem rat_chebyshev_ineq {Ω : Type*} [Fintype Ω] {P : Ω → ℚ} (hP : ∀ ω, 0 ≤ P ω)
    (X : Ω → ℚ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ |X ω|), P ω ≤
      (∑ ω : Ω, P ω * (X ω) ^ 2) / lam ^ 2 := by
  have hsub :
      Finset.univ.filter (fun ω : Ω => lam ≤ |X ω|) ⊆
        Finset.univ.filter (fun ω : Ω => lam ^ 2 ≤ (X ω) ^ 2) := by
    intro ω hω
    have habs : lam ≤ |X ω| := (Finset.mem_filter.mp hω).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_⟩
    have hsq : lam ^ 2 ≤ |X ω| ^ 2 := by nlinarith [abs_nonneg (X ω)]
    rwa [sq_abs] at hsq
  calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ |X ω|), P ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => lam ^ 2 ≤ (X ω) ^ 2), P ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hP ω
    _ ≤ (∑ ω : Ω, P ω * (X ω) ^ 2) / lam ^ 2 :=
        rat_markov_ineq hP (fun ω => sq_nonneg (X ω)) (sq_pos_of_pos hlam)

/-- **Finite `ℚ`-Exact Union Bound (`rat_union_bound`)**:
For any nonnegative weights `P : Ω → ℚ` and decidable events `A, B`:
`P(A ∨ B) ≤ P(A) + P(B)`. -/
theorem rat_union_bound {Ω : Type*} [Fintype Ω] {P : Ω → ℚ} (hP : ∀ ω, 0 ≤ P ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    ∑ ω ∈ Finset.univ.filter (fun ω => A ω ∨ B ω), P ω ≤
      (∑ ω ∈ Finset.univ.filter A, P ω) + ∑ ω ∈ Finset.univ.filter B, P ω := by
  classical
  have hunion :
      Finset.univ.filter (fun ω => A ω ∨ B ω) =
        Finset.univ.filter A ∪ Finset.univ.filter B := by
    ext ω; simp
  rw [hunion]
  have hle :
      ∑ ω ∈ Finset.univ.filter A ∪ Finset.univ.filter B, P ω +
        ∑ ω ∈ Finset.univ.filter A ∩ Finset.univ.filter B, P ω =
      (∑ ω ∈ Finset.univ.filter A, P ω) + ∑ ω ∈ Finset.univ.filter B, P ω :=
    Finset.sum_union_inter
  have hinter_nn : 0 ≤ ∑ ω ∈ Finset.univ.filter A ∩ Finset.univ.filter B, P ω :=
    Finset.sum_nonneg fun ω _ => hP ω
  linarith

/-- **Complement Probability Identity (`rat_complement_prob`)**:
Whenever `∑ ω, P ω = 1`, `P(G) = 1 - P(¬ G)`. -/
theorem rat_complement_prob {Ω : Type*} [Fintype Ω] {P : Ω → ℚ} (hP1 : ∑ ω : Ω, P ω = 1)
    (G : Ω → Prop) [DecidablePred G] :
    ∑ ω ∈ Finset.univ.filter G, P ω =
      1 - ∑ ω ∈ Finset.univ.filter (fun ω => ¬ G ω), P ω := by
  have hadd := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Ω)) (p := G) P
  rw [hP1] at hadd
  linarith

/-- **Variance Is At Most Second Moment (`rat_var_le_second_moment`)**:
For any probability distribution `p` (`∑ p = 1`) and any `X : Ω → ℚ` with mean
`μ = ∑ ω, p ω * X ω`, `∑ ω, p ω * (X ω - μ) ^ 2 ≤ ∑ ω, p ω * (X ω) ^ 2`. -/
theorem rat_var_le_second_moment {Ω : Type*} [Fintype Ω] {p : Ω → ℚ}
    (hp1 : ∑ ω : Ω, p ω = 1) (X : Ω → ℚ) :
    let μ := ∑ ω : Ω, p ω * X ω
    ∑ ω : Ω, p ω * (X ω - μ) ^ 2 ≤ ∑ ω : Ω, p ω * (X ω) ^ 2 := by
  intro μ
  have hexpand : ∑ ω : Ω, p ω * (X ω - μ) ^ 2 = (∑ ω : Ω, p ω * (X ω) ^ 2) - μ ^ 2 := by
    have hterm : ∀ ω : Ω,
        p ω * (X ω - μ) ^ 2 = p ω * (X ω) ^ 2 - 2 * μ * (p ω * X ω) + μ ^ 2 * p ω :=
      fun ω => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hμ : ∑ ω : Ω, p ω * X ω = μ := rfl
    rw [hμ, hp1]
    ring
  linarith [sq_nonneg μ]

end RatProbabilityHelpers

/-! ## §1 Contextual `ℚ`-Exact Bandits Over Finite Policy Classes `Π` (`contextualRatEXP3`) -/

section ContextualBandits

variable {X : Type*} {k M : ℕ}

/-- Normalized policy distribution `polDist w π = w π / ∑ j, w j` over `Fin (M + 1)` policies. -/
def polDist (w : Fin (M + 1) → ℚ) (π : Fin (M + 1)) : ℚ :=
  normWeights w π

/-- Aggregate policy probability mass placed on action `a` in context `x`:
`policyActionMass pol x w a = ∑ π with pol π x = a, polDist w π`. -/
def policyActionMass (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    (w : Fin (M + 1) → ℚ) (a : Fin (k + 1)) : ℚ :=
  ∑ π : Fin (M + 1), if pol π x = a then polDist w π else 0

/-- Induced action distribution with uniform exploration floor `γ ∈ (0, 1)`:
`ctxActionDist pol x w γ a = (1 - γ) * (∑ π with pol π x = a, polDist w π) + γ / (k + 1)`. -/
def ctxActionDist (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    (w : Fin (M + 1) → ℚ) (γ : ℚ) (a : Fin (k + 1)) : ℚ :=
  (1 - γ) * policyActionMass pol x w a + γ / ((k + 1 : ℕ) : ℚ)

/-- Unbiased importance-weighted policy loss estimator observing ONLY the played action
`a_played` and its realized scalar loss `loss_played`:
`ctxPolicyEstLoss pol x p a_played loss_played π = iwLoss p a_played loss_played (pol π x)`. -/
def ctxPolicyEstLoss (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    (p : Fin (k + 1) → ℚ) (a_played : Fin (k + 1)) (loss_played : ℚ)
    (π : Fin (M + 1)) : ℚ :=
  iwLoss p a_played loss_played (pol π x)

/-- Single-step harmonic-damped rational MWU update over the policy class `Fin (M + 1)`:
`ctxEXP3Step η pol x p a_played loss_played w π = w π / (1 + η * ctxPolicyEstLoss ...)`. -/
def ctxEXP3Step (η : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    (p : Fin (k + 1) → ℚ) (a_played : Fin (k + 1)) (loss_played : ℚ)
    (w : Fin (M + 1) → ℚ) (π : Fin (M + 1)) : ℚ :=
  w π / (1 + η * ctxPolicyEstLoss pol x p a_played loss_played π)

theorem polDist_nonneg {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π) (π : Fin (M + 1)) :
    0 ≤ polDist w π := by
  unfold polDist normWeights
  exact div_nonneg (hw π).le (Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty).le

theorem polDist_sum_one {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π) :
    ∑ π : Fin (M + 1), polDist w π = 1 := by
  have hZpos : 0 < ∑ j : Fin (M + 1), w j :=
    Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  unfold polDist normWeights
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hZpos)

/-- Grouping any action-dependent function `f : Fin (k + 1) → ℚ` over policies by `a = pol π x`. -/
theorem sum_polDist_mul_eq_sum_actionMass (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    (w : Fin (M + 1) → ℚ) (f : Fin (k + 1) → ℚ) :
    ∑ π : Fin (M + 1), polDist w π * f (pol π x) =
      ∑ a : Fin (k + 1), policyActionMass pol x w a * f a := by
  unfold policyActionMass
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hrew : ∀ a : Fin (k + 1),
      (if pol π x = a then polDist w π * f a else 0) =
        if a = pol π x then polDist w π * f a else 0 := fun a => by
    by_cases h : pol π x = a
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hrew]
  rw [Finset.sum_ite_eq' Finset.univ (pol π x)]
  simp

theorem policyActionMass_nonneg (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π) (a : Fin (k + 1)) :
    0 ≤ policyActionMass pol x w a := by
  unfold policyActionMass
  refine Finset.sum_nonneg fun π _ => ?_
  split_ifs
  · exact polDist_nonneg hw π
  · exact le_rfl

theorem policyActionMass_sum_one (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π) :
    ∑ a : Fin (k + 1), policyActionMass pol x w a = 1 := by
  have h := sum_polDist_mul_eq_sum_actionMass pol x w (fun _ => (1 : ℚ))
  simp only [mul_one] at h
  rw [← h, polDist_sum_one hw]

theorem policyActionMass_le_one (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π) (a : Fin (k + 1)) :
    policyActionMass pol x w a ≤ 1 := by
  calc policyActionMass pol x w a
      ≤ ∑ b : Fin (k + 1), policyActionMass pol x w b :=
        Finset.single_le_sum (fun b _ => policyActionMass_nonneg pol x hw b) (Finset.mem_univ a)
    _ = 1 := policyActionMass_sum_one pol x hw

/-- **Exploration Floor & Simplex Normalization for Contextual Bandits (`ctxActionDist_bounds`)**:
Whenever `w` has positive policy weights and `0 ≤ γ ≤ 1`:
1. `γ / (k + 1) ≤ ctxActionDist pol x w γ a` for every action `a`,
2. `(1 - γ) * policyActionMass pol x w a ≤ ctxActionDist pol x w γ a` for every action `a`,
3. `∑ a, ctxActionDist pol x w γ a = 1`. -/
theorem ctxActionDist_bounds (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π)
    {γ : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∀ a, γ / ((k + 1 : ℕ) : ℚ) ≤ ctxActionDist pol x w γ a) ∧
    (∀ a, (1 - γ) * policyActionMass pol x w a ≤ ctxActionDist pol x w γ a) ∧
    ∑ a : Fin (k + 1), ctxActionDist pol x w γ a = 1 := by
  have hKpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · unfold ctxActionDist
    have hmul : 0 ≤ (1 - γ) * policyActionMass pol x w a :=
      mul_nonneg (by linarith) (policyActionMass_nonneg pol x hw a)
    linarith
  · unfold ctxActionDist
    have hdiv : 0 ≤ γ / ((k + 1 : ℕ) : ℚ) := div_nonneg hγ0 hKpos.le
    linarith
  · unfold ctxActionDist
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, policyActionMass_sum_one pol x hw, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : ((k + 1 : ℕ) : ℚ) * (γ / ((k + 1 : ℕ) : ℚ)) = γ :=
      mul_div_cancel₀ γ (ne_of_gt hKpos)
    linarith

theorem ctxActionDist_pos (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π)
    {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (a : Fin (k + 1)) :
    0 < ctxActionDist pol x w γ a := by
  have hKpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hfloor := (ctxActionDist_bounds pol x hw hγ0.le hγ1).1 a
  have hpos : 0 < γ / ((k + 1 : ℕ) : ℚ) := div_pos hγ0 hKpos
  linarith

/-- **Exact Unbiasedness of Contextual Policy Loss Estimator (`ctxPolicyEstLoss_unbiased`)**:
For any nonzero action distribution `p`, loss vector `ℓ`, and policy `π`:
`∑ a_played, p a_played * ctxPolicyEstLoss pol x p a_played (ℓ a_played) π = ℓ (pol π x)`! -/
theorem ctxPolicyEstLoss_unbiased (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {p : Fin (k + 1) → ℚ} (hp : ∀ a, p a ≠ 0)
    (ℓ : Fin (k + 1) → ℚ) (π : Fin (M + 1)) :
    ∑ a_played : Fin (k + 1),
      p a_played * ctxPolicyEstLoss pol x p a_played (ℓ a_played) π = ℓ (pol π x) :=
  iwLoss_unbiased hp ℓ (pol π x)

/-- **EXACT `K`-VARIANCE CANCELLATION INDEPENDENT OF `|Π|`
(`ctxPolicyEstLoss_weighted_second_moment_le`)**:
Grouping the outer sum over policies `π : Fin (M + 1)` by the action `a = pol π x` cancels
`p a = ctxActionDist pol x w γ a` identically and bounds the policy-weighted second moment by
`((k + 1 : ℕ) : ℚ) / (1 - γ)` — completely INDEPENDENT of policy class cardinality `M + 1`! -/
theorem ctxPolicyEstLoss_weighted_second_moment_le
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π)
    {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ℓ : Fin (k + 1) → ℚ} (hℓ : ∀ a, 0 ≤ ℓ a ∧ ℓ a ≤ 1) :
    let p := ctxActionDist pol x w γ
    ∑ π : Fin (M + 1),
      polDist w π *
        (∑ a_played : Fin (k + 1),
          p a_played * (ctxPolicyEstLoss pol x p a_played (ℓ a_played) π) ^ 2) ≤
      ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
  intro p
  have hp_pos : ∀ a : Fin (k + 1), 0 < p a := ctxActionDist_pos pol x hw hγ0 hγ1.le
  have h1γ : 0 < 1 - γ := by linarith
  calc ∑ π : Fin (M + 1),
        polDist w π *
          (∑ a_played : Fin (k + 1),
            p a_played * (ctxPolicyEstLoss pol x p a_played (ℓ a_played) π) ^ 2)
      ≤ ∑ π : Fin (M + 1), polDist w π * (1 / p (pol π x)) :=
        Finset.sum_le_sum fun π _ =>
          mul_le_mul_of_nonneg_left
            (iwLoss_second_moment_le hp_pos hℓ (pol π x))
            (polDist_nonneg hw π)
    _ = ∑ a : Fin (k + 1), policyActionMass pol x w a * (1 / p a) :=
        sum_polDist_mul_eq_sum_actionMass pol x w (fun a => 1 / p a)
    _ ≤ ∑ _a : Fin (k + 1), (1 : ℚ) / (1 - γ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hqp : (1 - γ) * policyActionMass pol x w a ≤ p a :=
          (ctxActionDist_bounds pol x hw hγ0.le hγ1.le).2.1 a
        rw [mul_one_div, div_le_div_iff₀ (hp_pos a) h1γ]
        linarith
    _ = ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-! ### §1.1 Contextual `EXP3` Trajectory Dynamics & `O(√(K * T * log₂ |Π|))` Regret -/

/-- Policy weight vector of `contextualRatEXP3` after executing action prefix
`ω : Fin t → Fin (k + 1)` on oblivious contexts `x : ℕ → X` and losses `ℓ`. -/
def ctxEXP3Weights (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ) :
    (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (M + 1) → ℚ
  | 0, _ => fun _ => 1
  | t + 1, ω =>
    let w := ctxEXP3Weights η γ pol x ℓ t (Fin.init ω)
    let p := ctxActionDist pol (x t) w γ
    let a := ω (Fin.last t)
    ctxEXP3Step η pol (x t) p a (ℓ t a) w

theorem ctxEXP3Weights_succ (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ) (t : ℕ) (ω : Fin (t + 1) → Fin (k + 1)) :
    ctxEXP3Weights η γ pol x ℓ (t + 1) ω =
      ctxEXP3Step η pol (x t)
        (ctxActionDist pol (x t) (ctxEXP3Weights η γ pol x ℓ t (Fin.init ω)) γ)
        (ω (Fin.last t)) (ℓ t (ω (Fin.last t)))
        (ctxEXP3Weights η γ pol x ℓ t (Fin.init ω)) :=
  rfl

/-- Play action distribution at round `t` given history `ω : Fin t → Fin (k + 1)`. -/
def ctxEXP3ActionDist (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ) (t : ℕ) (ω : Fin t → Fin (k + 1)) :
    Fin (k + 1) → ℚ :=
  ctxActionDist pol (x t) (ctxEXP3Weights η γ pol x ℓ t ω) γ

/-- Exact probability of realizing action trajectory `ω : Fin T → Fin (k + 1)` under
`contextualRatEXP3`. -/
def ctxEXP3PathProb (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ) :
    (T : ℕ) → (Fin T → Fin (k + 1)) → ℚ
  | 0, _ => 1
  | T + 1, ω =>
    ctxEXP3PathProb η γ pol x ℓ T (Fin.init ω) *
      ctxEXP3ActionDist η γ pol x ℓ T (Fin.init ω) (ω (Fin.last T))

theorem ctxEXP3PathProb_snoc (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ)
    (T : ℕ) (ω' : Fin T → Fin (k + 1)) (a : Fin (k + 1)) :
    ctxEXP3PathProb η γ pol x ℓ (T + 1) (Fin.snoc ω' a) =
      ctxEXP3PathProb η γ pol x ℓ T ω' * ctxEXP3ActionDist η γ pol x ℓ T ω' a := by
  conv_lhs => unfold ctxEXP3PathProb
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Realized importance-weighted policy loss estimator at round `t < T` along `ω`. -/
def ctxEXP3EstLoss (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ)
    {T : ℕ} (ω : Fin T → Fin (k + 1)) (t : ℕ) (ht : t < T) (π : Fin (M + 1)) : ℚ :=
  let pref := pathPrefix (Nat.le_of_lt ht) ω
  let a := ω ⟨t, ht⟩
  ctxPolicyEstLoss pol (x t) (ctxEXP3ActionDist η γ pol x ℓ t pref) a (ℓ t a) π

theorem ctxEXP3Weights_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (t : ℕ) (ω : Fin t → Fin (k + 1)) (π : Fin (M + 1)) :
    0 < ctxEXP3Weights η γ pol x ℓ t ω π := by
  induction t generalizing π with
  | zero => exact zero_lt_one
  | succ t ih =>
    rw [ctxEXP3Weights_succ]
    unfold ctxEXP3Step ctxPolicyEstLoss
    have hp : 0 < ctxActionDist pol (x t) (ctxEXP3Weights η γ pol x ℓ t (Fin.init ω)) γ
        (ω (Fin.last t)) :=
      ctxActionDist_pos pol (x t) (ih (Fin.init ω)) hγ0 hγ1.le _
    have hiw : 0 ≤ iwLoss (ctxActionDist pol (x t) (ctxEXP3Weights η γ pol x ℓ t (Fin.init ω)) γ)
        (ω (Fin.last t)) (ℓ t (ω (Fin.last t))) (pol π (x t)) :=
      iwLoss_nonneg hp (hℓ t _).1 _
    exact div_pos (ih (Fin.init ω) π) (by nlinarith)

theorem ctxEXP3ActionDist_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (t : ℕ) (ω : Fin t → Fin (k + 1)) (a : Fin (k + 1)) :
    0 < ctxEXP3ActionDist η γ pol x ℓ t ω a :=
  ctxActionDist_pos pol (x t) (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ t ω) hγ0 hγ1.le a

theorem ctxEXP3ActionDist_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (t : ℕ) (ω : Fin t → Fin (k + 1)) :
    ∑ a : Fin (k + 1), ctxEXP3ActionDist η γ pol x ℓ t ω a = 1 :=
  (ctxActionDist_bounds pol (x t)
    (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ t ω) hγ0.le hγ1.le).2.2

theorem ctxEXP3PathProb_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    (T : ℕ) (ω : Fin T → Fin (k + 1)) :
    0 < ctxEXP3PathProb η γ pol x ℓ T ω := by
  induction T with
  | zero => exact zero_lt_one
  | succ T ih =>
    unfold ctxEXP3PathProb
    exact mul_pos (ih (Fin.init ω))
      (ctxEXP3ActionDist_pos hη hγ0 hγ1 pol x hℓ T (Fin.init ω) _)

theorem ctxEXP3PathProb_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1) (T : ℕ) :
    ∑ ω : Fin T → Fin (k + 1), ctxEXP3PathProb η γ pol x ℓ T ω = 1 := by
  induction T with
  | zero => simp [ctxEXP3PathProb]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ ω' : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1), ctxEXP3PathProb η γ pol x ℓ (T + 1) (Fin.snoc ω' a) =
          ctxEXP3PathProb η γ pol x ℓ T ω' := fun ω' => by
      simp_rw [ctxEXP3PathProb_snoc, ← Finset.mul_sum,
        ctxEXP3ActionDist_sum_one hη hγ0 hγ1 pol x hℓ T ω', mul_one]
    simp_rw [hstep]
    exact ih

/-- Exact marginalization / tower law for `ctxEXP3PathProb`. -/
theorem ctxEXP3_expect_prefix {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {T t : ℕ} (h : t ≤ T) (F : (Fin t → Fin (k + 1)) → ℚ) :
    ∑ ω : Fin T → Fin (k + 1), ctxEXP3PathProb η γ pol x ℓ T ω * F (pathPrefix h ω) =
      ∑ ω' : Fin t → Fin (k + 1), ctxEXP3PathProb η γ pol x ℓ t ω' * F ω' := by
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
      have hinner : ∀ ω' : Fin T → Fin (k + 1),
          ∑ a : Fin (k + 1),
            ctxEXP3PathProb η γ pol x ℓ (T + 1) (Fin.snoc ω' a) *
              F (pathPrefix h (Fin.snoc ω' a)) =
            ctxEXP3PathProb η γ pol x ℓ T ω' * F (pathPrefix hle ω') := fun ω' => by
        have hrew : ∀ a : Fin (k + 1),
            ctxEXP3PathProb η γ pol x ℓ (T + 1) (Fin.snoc ω' a) *
              F (pathPrefix h (Fin.snoc ω' a)) =
              (ctxEXP3PathProb η γ pol x ℓ T ω' * F (pathPrefix hle ω')) *
                ctxEXP3ActionDist η γ pol x ℓ T ω' a := fun a => by
          rw [ctxEXP3PathProb_snoc, pathPrefix_snoc_of_le hle ω' a]
          ring
        simp_rw [hrew, ← Finset.mul_sum,
          ctxEXP3ActionDist_sum_one hη hγ0 hγ1 pol x hℓ T ω', mul_one]
      simp_rw [hinner]
      exact ih hle

/-- **Exact Single-Step Potential Identity for Contextual Harmonic MWU (`ctxEXP3Step_total_eq`)**:
Every policy `π` with `pol π x = a_played` drops by the exact same factor `1 / (1 + X)` where
`X = η * loss_played / p a_played`, so total policy weight drops by
`1 - policyActionMass pol x w a_played * (X / (1 + X))`! -/
theorem ctxEXP3Step_total_eq {η : ℚ} (hη : 0 < η)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : X)
    {p : Fin (k + 1) → ℚ} (a_played : Fin (k + 1)) (hp : 0 < p a_played)
    {loss_played : ℚ} (hloss : 0 ≤ loss_played)
    {w : Fin (M + 1) → ℚ} (hw : ∀ π, 0 < w π) :
    let u := η * iwLoss p a_played loss_played a_played
    ∑ π : Fin (M + 1), ctxEXP3Step η pol x p a_played loss_played w π =
      (∑ j : Fin (M + 1), w j) * (1 - policyActionMass pol x w a_played * (u / (1 + u))) := by
  intro u
  have hZpos : 0 < ∑ j : Fin (M + 1), w j :=
    Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  have hZne : (∑ j : Fin (M + 1), w j) ≠ 0 := ne_of_gt hZpos
  have hu_nn : 0 ≤ u := mul_nonneg hη.le (iwLoss_nonneg hp hloss a_played)
  have h1u : 1 + u ≠ 0 := ne_of_gt (by linarith)
  have hdiff : ∀ π : Fin (M + 1),
      ctxEXP3Step η pol x p a_played loss_played w π =
        w π - if pol π x = a_played then w π * (u / (1 + u)) else 0 := fun π => by
    unfold ctxEXP3Step ctxPolicyEstLoss iwLoss
    by_cases h : pol π x = a_played
    · simp only [h, ↓reduceIte]
      have hu_eq : η * (loss_played / p a_played) = u := by
        dsimp only [u, iwLoss]; simp
      rw [hu_eq]
      field_simp [h1u]
      ring
    · simp [h]
  simp_rw [hdiff]
  rw [Finset.sum_sub_distrib]
  have hmass :
      ∑ π : Fin (M + 1), (if pol π x = a_played then w π * (u / (1 + u)) else 0) =
        (∑ j : Fin (M + 1), w j) * (policyActionMass pol x w a_played * (u / (1 + u))) := by
    unfold policyActionMass polDist normWeights
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs
    · field_simp [hZne]
    · simp
  rw [hmass]
  ring

/-- **PATHWISE `ℚ`-EXACT CONTEXTUAL BANDIT POTENTIAL BOUND (`ctxEXP3_pathwise_regret_bound`)**:
For EVERY trajectory `ω : Fin T → Fin (k + 1)`, EVERY benchmark policy `πStar : Fin (M + 1)`,
EVERY `η > 0`, `γ ∈ (0, 1)`, and `M + 1 ≤ 2 ^ κ`:
`∑_{t < T} Q_t(a_t) * ℓ̂_t(a_t) - ∑_{t < T} ctxEXP3EstLoss_t(πStar) ≤
  (κ + 1) / η + η * ∑_{t < T} Q_t(a_t) * (ℓ̂_t(a_t))^2`! -/
theorem ctxEXP3_pathwise_regret_bound {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {κ : ℕ} (hcard : M + 1 ≤ 2 ^ κ) (T : ℕ) (ω : Fin T → Fin (k + 1)) (πStar : Fin (M + 1)) :
    (∑ t : Fin T,
        policyActionMass pol (x t.1)
          (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
          iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
            (ω t) (ℓ t.1 (ω t)) (ω t)) -
      (∑ t : Fin T, ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar) ≤
      ((κ : ℚ) + 1) / η +
        η * ∑ t : Fin T,
          policyActionMass pol (x t.1)
            (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
            (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
              (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2 := by
  let Q : Fin T → ℚ := fun t =>
    policyActionMass pol (x t.1)
      (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t)
  let U : Fin T → ℚ := fun t =>
    η * iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
      (ω t) (ℓ t.1 (ω t)) (ω t)
  let Y : Fin T → ℚ := fun t => η * ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar
  let d : Fin T → ℚ := fun t => Q t * (U t / (1 + U t))
  have hQ_bounds : ∀ t : Fin T, 0 ≤ Q t ∧ Q t ≤ 1 := fun t =>
    ⟨policyActionMass_nonneg pol (x t.1)
        (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t),
     policyActionMass_le_one pol (x t.1)
        (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t)⟩
  have hU_nn : ∀ t : Fin T, 0 ≤ U t := fun t => by
    dsimp only [U]
    have hp := ctxEXP3ActionDist_pos hη hγ0 hγ1 pol x hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω) (ω t)
    exact mul_nonneg hη.le (iwLoss_nonneg hp (hℓ t.1 (ω t)).1 (ω t))
  have hY_nn : ∀ t : Fin T, 0 ≤ Y t := fun t => by
    dsimp only [Y, ctxEXP3EstLoss, ctxPolicyEstLoss]
    have hp := ctxEXP3ActionDist_pos hη hγ0 hγ1 pol x hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω) (ω t)
    exact mul_nonneg hη.le (iwLoss_nonneg hp (hℓ t.1 (ω t)).1 _)
  have hd_bounds : ∀ t : Fin T, 0 ≤ d t ∧ d t < 1 := fun t => by
    dsimp only [d]
    have h1U : 0 < 1 + U t := by linarith [hU_nn t]
    have hfrac_nn : 0 ≤ U t / (1 + U t) := div_nonneg (hU_nn t) h1U.le
    have hfrac_lt : U t / (1 + U t) < 1 := (div_lt_one h1U).mpr (by linarith)
    refine ⟨mul_nonneg (hQ_bounds t).1 hfrac_nn, ?_⟩
    calc Q t * (U t / (1 + U t))
        ≤ 1 * (U t / (1 + U t)) := mul_le_mul_of_nonneg_right (hQ_bounds t).2 hfrac_nn
      _ = U t / (1 + U t) := one_mul _
      _ < 1 := hfrac_lt
  have hd_quad : ∀ t : Fin T, Q t * U t - Q t * (U t) ^ 2 ≤ d t := fun t => by
    dsimp only [d]
    have h1U : 0 < 1 + U t := by linarith [hU_nn t]
    have hsub : U t / (1 + U t) - (U t - (U t) ^ 2) = (U t) ^ 3 / (1 + U t) := by
      have hne : 1 + U t ≠ 0 := ne_of_gt h1U
      field_simp [hne]; ring
    have hcube : 0 ≤ (U t) ^ 3 / (1 + U t) := div_nonneg (pow_nonneg (hU_nn t) 3) h1U.le
    have hle : U t - (U t) ^ 2 ≤ U t / (1 + U t) := by linarith
    have := mul_le_mul_of_nonneg_left hle (hQ_bounds t).1
    linarith
  -- Step 1: Exact potential product identity
  have hprod_ge : ∀ (r : ℕ) (hr : r ≤ T),
      (∑ π : Fin (M + 1), ctxEXP3Weights η γ pol x ℓ r (pathPrefix hr ω) π) =
        ((M + 1 : ℕ) : ℚ) * ∏ t : Fin r, (1 - d ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩) ∧
      ctxEXP3Weights η γ pol x ℓ r (pathPrefix hr ω) πStar *
        (∏ t : Fin r, (1 + Y ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩)) = 1 := by
    intro r
    induction r with
    | zero =>
      intro _; simp [ctxEXP3Weights]
    | succ r ih =>
      intro hr
      have hle : r ≤ T := Nat.le_of_succ_le hr
      have hlt : r < T := Nat.lt_of_succ_le hr
      have hinit : Fin.init (pathPrefix hr ω) = pathPrefix hle ω := by funext i; rfl
      have hlast : pathPrefix hr ω (Fin.last r) = ω ⟨r, hlt⟩ := rfl
      rcases ih hle with ⟨hZ_ih, hw_ih⟩
      constructor
      · simp_rw [ctxEXP3Weights_succ]
        rw [hinit, hlast,
          ctxEXP3Step_total_eq hη pol (x r) (ω ⟨r, hlt⟩)
            (ctxActionDist_pos pol (x r)
              (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ r (pathPrefix hle ω)) hγ0 hγ1.le
              (ω ⟨r, hlt⟩))
            (hℓ r (ω ⟨r, hlt⟩)).1
            (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ r (pathPrefix hle ω))]
        rw [hZ_ih, Fin.prod_univ_castSucc]
        have hcast : ∀ t : Fin r,
            (⟨(Fin.castSucc t).1, Nat.lt_of_lt_of_le (Fin.castSucc t).2 hr⟩ : Fin T) =
              ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩ := fun _ => rfl
        simp_rw [hcast]
        have hlast_d : d ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 hr⟩ =
            policyActionMass pol (x r) (ctxEXP3Weights η γ pol x ℓ r (pathPrefix hle ω))
              (ω ⟨r, hlt⟩) *
              ((η * iwLoss (ctxEXP3ActionDist η γ pol x ℓ r (pathPrefix hle ω))
                  (ω ⟨r, hlt⟩) (ℓ r (ω ⟨r, hlt⟩)) (ω ⟨r, hlt⟩)) /
                (1 + η * iwLoss (ctxEXP3ActionDist η γ pol x ℓ r (pathPrefix hle ω))
                  (ω ⟨r, hlt⟩) (ℓ r (ω ⟨r, hlt⟩)) (ω ⟨r, hlt⟩))) := rfl
        rw [hlast_d]
        dsimp only [ctxEXP3ActionDist]
        ring
      · rw [ctxEXP3Weights_succ]
        unfold ctxEXP3Step
        rw [hinit, hlast, Fin.prod_univ_castSucc]
        have hcast : ∀ t : Fin r,
            (⟨(Fin.castSucc t).1, Nat.lt_of_lt_of_le (Fin.castSucc t).2 hr⟩ : Fin T) =
              ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩ := fun _ => rfl
        simp_rw [hcast]
        have hlast_Y : Y ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 hr⟩ =
            η * ctxPolicyEstLoss pol (x r)
              (ctxEXP3ActionDist η γ pol x ℓ r (pathPrefix hle ω))
              (ω ⟨r, hlt⟩) (ℓ r (ω ⟨r, hlt⟩)) πStar := rfl
        have h1Y_pos : 0 < 1 + Y ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 hr⟩ := by
          linarith [hY_nn ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 hr⟩]
        change ctxEXP3Weights η γ pol x ℓ r (pathPrefix hle ω) πStar /
            (1 + η * ctxPolicyEstLoss pol (x r)
              (ctxEXP3ActionDist η γ pol x ℓ r (pathPrefix hle ω))
              (ω ⟨r, hlt⟩) (ℓ r (ω ⟨r, hlt⟩)) πStar) *
          ((∏ t : Fin r, (1 + Y ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩)) *
            (1 + Y ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 hr⟩)) = 1
        rw [← hlast_Y]
        have hcancel :
            ctxEXP3Weights η γ pol x ℓ r (pathPrefix hle ω) πStar /
                (1 + Y ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 hr⟩) *
              ((∏ t : Fin r, (1 + Y ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩)) *
                (1 + Y ⟨(Fin.last r).1, Nat.lt_of_lt_of_le (Fin.last r).2 hr⟩)) =
            ctxEXP3Weights η γ pol x ℓ r (pathPrefix hle ω) πStar *
              (∏ t : Fin r, (1 + Y ⟨t.1, Nat.lt_of_lt_of_le t.2 hle⟩)) := by
          field_simp [ne_of_gt h1Y_pos]
        rw [hcancel, hw_ih]
  rcases hprod_ge T (le_refl T) with ⟨hZT, hwT⟩
  have hsingle_le : ctxEXP3Weights η γ pol x ℓ T (pathPrefix (le_refl T) ω) πStar ≤
      ∑ π : Fin (M + 1), ctxEXP3Weights η γ pol x ℓ T (pathPrefix (le_refl T) ω) π :=
    Finset.single_le_sum
      (fun π _ => (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ T (pathPrefix (le_refl T) ω) π).le)
      (Finset.mem_univ πStar)
  have hprod_one :
      (1 : ℚ) ≤ ((M + 1 : ℕ) : ℚ) * ∏ t : Fin T, ((1 + Y t) * (1 - d t)) := by
    have hprodY_nn : 0 ≤ ∏ t : Fin T, (1 + Y t) :=
      Finset.prod_nonneg fun t _ => by linarith [hY_nn t]
    have hmul := mul_le_mul_of_nonneg_right hsingle_le hprodY_nn
    rw [hwT, hZT] at hmul
    have heq : ((M + 1 : ℕ) : ℚ) * (∏ t : Fin T, (1 - d t)) * (∏ t : Fin T, (1 + Y t)) =
        ((M + 1 : ℕ) : ℚ) * ∏ t : Fin T, ((1 + Y t) * (1 - d t)) := by
      rw [Finset.prod_mul_distrib]; ring
    linarith
  -- Step 2: Discretize in `ℚ` with `s = 1 / (2 * (T + 1))` using ONLY Bernoulli & damping!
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
  have hM_pow : ((M + 1 : ℕ) : ℚ) ≤ (1 + s) ^ (κ * n) := by
    have h1 : ((M + 1 : ℕ) : ℚ) ≤ (2 : ℚ) ^ κ := by exact_mod_cast hcard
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
            (((M + 1 : ℕ) : ℚ) * ∏ t : Fin T, ((1 + Y t) * (1 - d t))) :=
          mul_le_mul_of_nonneg_left hprod_one (pow_nonneg h1s_nn _)
      _ = ((M + 1 : ℕ) : ℚ) *
            ((∏ t : Fin T, (1 + s) ^ (v t)) * ∏ t : Fin T, ((1 + Y t) * (1 - d t))) := by
          rw [Finset.prod_pow_eq_pow_sum]; ring
      _ = ((M + 1 : ℕ) : ℚ) *
            ∏ t : Fin T, ((1 + s) ^ (v t) * ((1 + Y t) * (1 - d t))) := by
          rw [← Finset.prod_mul_distrib]
      _ ≤ (1 + s) ^ (κ * n) * ∏ t : Fin T, (1 + s) ^ (u t) :=
          mul_le_mul hM_pow
            (finset_prod_le_prod_nonneg Finset.univ hfactor_nn (fun t _ => hstep_le t))
            (Finset.prod_nonneg hfactor_nn) (pow_nonneg h1s_nn _)
      _ = (1 + s) ^ (κ * n + ∑ t : Fin T, u t) := by
          rw [Finset.prod_pow_eq_pow_sum, pow_add]
  have hexp_le : ∑ t : Fin T, v t ≤ κ * n + ∑ t : Fin T, u t :=
    (pow_le_pow_iff_right₀ h1s_gt).mp hpow_chain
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
      (∑ t : Fin T, Q t * U t) - (∑ t : Fin T, Q t * (U t) ^ 2) ≤ ∑ t : Fin T, d t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun t _ => hd_quad t
  have hη_bound :
      (∑ t : Fin T, Q t * U t) - (∑ t : Fin T, Y t) ≤
        ((κ : ℚ) + 1) + ∑ t : Fin T, Q t * (U t) ^ 2 := by
    linarith
  have hQU : ∑ t : Fin T, Q t * U t =
      η * ∑ t : Fin T, Q t *
        iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
          (ω t) (ℓ t.1 (ω t)) (ω t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by dsimp [U]; ring
  have hYsum : ∑ t : Fin T, Y t =
      η * ∑ t : Fin T, ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar := by
    rw [Finset.mul_sum]
  have hQU2 : ∑ t : Fin T, Q t * (U t) ^ 2 =
      η ^ 2 * ∑ t : Fin T, Q t *
        (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
          (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by dsimp [U]; ring
  rw [hQU, hYsum, hQU2] at hη_bound
  rw [← mul_le_mul_iff_right₀ hη]
  have hrhs : η * (((κ : ℚ) + 1) / η +
      η * ∑ t : Fin T, Q t *
        (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
          (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2) =
      ((κ : ℚ) + 1) +
        η ^ 2 * ∑ t : Fin T, Q t *
          (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
            (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2 := by
    field_simp [ne_of_gt hη]
  linarith

/-- Exact `ℚ`-expected cumulative loss of `contextualRatEXP3` over horizon `T`. -/
def ctxExpectedLoss (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ) (T : ℕ) : ℚ :=
  ∑ ω : Fin T → Fin (k + 1),
    ctxEXP3PathProb η γ pol x ℓ T ω * (∑ t : Fin T, ℓ t.1 (ω t))

/-- Exact `ℚ`-expected contextual bandit regret of `contextualRatEXP3` against benchmark policy
`πStar : Fin (M + 1)`. -/
def ctxExpectedRegret (η γ : ℚ) (pol : Fin (M + 1) → X → Fin (k + 1))
    (x : ℕ → X) (ℓ : ℕ → Fin (k + 1) → ℚ) (T : ℕ) (πStar : Fin (M + 1)) : ℚ :=
  ctxExpectedLoss η γ pol x ℓ T - ∑ t : Fin T, ℓ t.1 (pol πStar (x t.1))

/-- **FLAGSHIP `ℚ`-EXACT CONTEXTUAL BANDIT REGRET THEOREM
(`contextualRatEXP3_expected_regret_bound_rat`)**:
For ANY context sequence `x : ℕ → X`, ANY oblivious `[0, 1]` losses `ℓ`, ANY `η > 0`,
`γ ∈ (0, 1)`, `M + 1 ≤ 2 ^ κ`, horizon `T`, and benchmark policy `πStar : Fin (M + 1)`:
`ctxExpectedRegret η γ pol x ℓ T πStar ≤ γ * T + (κ + 1) / η + (η * (k + 1) / (1 - γ)) * T`!
Notice the variance scales with `k + 1` (number of actions) and only logarithmically (`κ + 1`)
with policy class size `M + 1` — completely `ℝ`-free over `ℚ`! -/
theorem contextualRatEXP3_expected_regret_bound_rat
    {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {κ : ℕ} (hcard : M + 1 ≤ 2 ^ κ) (T : ℕ) (πStar : Fin (M + 1)) :
    ctxExpectedRegret η γ pol x ℓ T πStar ≤
      γ * (T : ℚ) + ((κ : ℚ) + 1) / η + (η * ((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
  -- Round-`t` expectation helper via `ctxEXP3_expect_prefix`
  have hround_expect : ∀ (t : Fin T) (G : (Fin t.1 → Fin (k + 1)) → Fin (k + 1) → ℚ),
      ∑ ω : Fin T → Fin (k + 1),
        ctxEXP3PathProb η γ pol x ℓ T ω * G (pathPrefix (Nat.le_of_lt t.2) ω) (ω t) =
      ∑ ω₀ : Fin t.1 → Fin (k + 1),
        ctxEXP3PathProb η γ pol x ℓ t.1 ω₀ *
          (∑ a : Fin (k + 1), ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀ a * G ω₀ a) := by
    intro t G
    let F : (Fin (t.1 + 1) → Fin (k + 1)) → ℚ := fun ω' => G (Fin.init ω') (ω' (Fin.last t.1))
    have hF_eq : ∀ ω : Fin T → Fin (k + 1),
        G (pathPrefix (Nat.le_of_lt t.2) ω) (ω t) = F (pathPrefix t.2 ω) := fun ω => by
      dsimp only [F]
      have h1 : Fin.init (pathPrefix t.2 ω) = pathPrefix (Nat.le_of_lt t.2) ω := by funext i; rfl
      have h2 : pathPrefix t.2 ω (Fin.last t.1) = ω t := rfl
      rw [h1, h2]
    simp_rw [hF_eq]
    rw [ctxEXP3_expect_prefix hη hγ0 hγ1 pol x hℓ t.2 F, sum_fin_succ_eq_sum_snoc]
    refine Finset.sum_congr rfl fun ω₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [F]
    rw [ctxEXP3PathProb_snoc, Fin.init_snoc, Fin.snoc_last]
    ring
  -- (1) Exact unbiasedness of comparator policy estimated loss
  have hE_πStar :
      ∑ ω : Fin T → Fin (k + 1),
        ctxEXP3PathProb η γ pol x ℓ T ω *
          (∑ t : Fin T, ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar) =
      ∑ t : Fin T, ℓ t.1 (pol πStar (x t.1)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold ctxEXP3EstLoss
    rw [hround_expect t (fun ω₀ a =>
      ctxPolicyEstLoss pol (x t.1) (ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀) a (ℓ t.1 a) πStar)]
    have hinner : ∀ ω₀ : Fin t.1 → Fin (k + 1),
        ∑ a : Fin (k + 1),
          ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀ a *
            ctxPolicyEstLoss pol (x t.1) (ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀) a (ℓ t.1 a)
              πStar =
          ℓ t.1 (pol πStar (x t.1)) := fun ω₀ =>
      ctxPolicyEstLoss_unbiased pol (x t.1)
        (fun a => ne_of_gt (ctxEXP3ActionDist_pos hη hγ0 hγ1 pol x hℓ t.1 ω₀ a)) (ℓ t.1) πStar
    simp_rw [hinner, ← Finset.sum_mul, ctxEXP3PathProb_sum_one hη hγ0 hγ1 pol x hℓ t.1, one_mul]
  -- (2) Expected learner loss ≤ E[∑ Q_t(a_t) * ℓ̂_t(a_t)] + γ * T
  have hE_play_le :
      ctxExpectedLoss η γ pol x ℓ T ≤
        (∑ ω : Fin T → Fin (k + 1),
          ctxEXP3PathProb η γ pol x ℓ T ω *
            ∑ t : Fin T,
              policyActionMass pol (x t.1)
                (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                  (ω t) (ℓ t.1 (ω t)) (ω t)) +
          γ * (T : ℚ) := by
    unfold ctxExpectedLoss
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    have hγT : γ * (T : ℚ) = ∑ _t : Fin T, γ := by simp [mul_comm]
    rw [hγT, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hL := hround_expect t (fun _ a => ℓ t.1 a)
    have hR := hround_expect t (fun ω₀ a =>
      policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a *
        iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀) a (ℓ t.1 a) a)
    rw [hL, hR]
    have hγ_rew : γ =
        ∑ ω₀ : Fin t.1 → Fin (k + 1), ctxEXP3PathProb η γ pol x ℓ t.1 ω₀ * γ := by
      rw [← Finset.sum_mul, ctxEXP3PathProb_sum_one hη hγ0 hγ1 pol x hℓ t.1, one_mul]
    conv_rhs => arg 2; rw [hγ_rew]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω₀ _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_
      (ctxEXP3PathProb_pos hη hγ0 hγ1 pol x hℓ t.1 ω₀).le
    have hR_eq :
        ∑ a : Fin (k + 1),
          ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀ a *
            (policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a *
              iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀) a (ℓ t.1 a) a) =
        ∑ a : Fin (k + 1),
          policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a * ℓ t.1 a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold iwLoss
      simp only [↓reduceIte]
      have hpne := ne_of_gt (ctxEXP3ActionDist_pos hη hγ0 hγ1 pol x hℓ t.1 ω₀ a)
      field_simp [hpne]
    rw [hR_eq]
    have hQ_ell_nn : 0 ≤ ∑ a : Fin (k + 1),
        policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a * ℓ t.1 a :=
      Finset.sum_nonneg fun a _ =>
        mul_nonneg
          (policyActionMass_nonneg pol (x t.1)
            (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ t.1 ω₀) a)
          (hℓ t.1 a).1
    have hKpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hexp_split :
        ∑ a : Fin (k + 1), ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀ a * ℓ t.1 a =
        (1 - γ) * (∑ a : Fin (k + 1),
            policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a * ℓ t.1 a) +
          (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), ℓ t.1 a := by
      unfold ctxEXP3ActionDist ctxActionDist
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_ell_le : ∑ a : Fin (k + 1), ℓ t.1 a ≤ ((k + 1 : ℕ) : ℚ) := by
      calc ∑ a : Fin (k + 1), ℓ t.1 a
          ≤ ∑ _a : Fin (k + 1), (1 : ℚ) := Finset.sum_le_sum fun a _ => (hℓ t.1 a).2
        _ = ((k + 1 : ℕ) : ℚ) := by simp
    have hterm2 : (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), ℓ t.1 a ≤ γ := by
      calc (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), ℓ t.1 a
          ≤ (γ / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hsum_ell_le (div_nonneg hγ0.le hKpos.le)
        _ = γ := div_mul_cancel₀ γ (ne_of_gt hKpos)
    have hterm1 :
        (1 - γ) * (∑ a : Fin (k + 1),
            policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a * ℓ t.1 a) ≤
        ∑ a : Fin (k + 1),
          policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a * ℓ t.1 a := by
      nlinarith
    linarith
  -- (3) Expected variance term ≤ ((k + 1) / (1 - γ)) * T via `K`-variance cancellation!
  have hE_var_le :
      ∑ ω : Fin T → Fin (k + 1),
        ctxEXP3PathProb η γ pol x ℓ T ω *
          (∑ t : Fin T,
            policyActionMass pol (x t.1)
              (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2) ≤
      (((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ t : Fin T, ∑ ω : Fin T → Fin (k + 1),
          ctxEXP3PathProb η γ pol x ℓ T ω *
            (policyActionMass pol (x t.1)
              (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2)
        ≤ ∑ _t : Fin T, ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [hround_expect t (fun ω₀ a =>
            policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a *
              (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀) a (ℓ t.1 a) a) ^ 2)]
          have hstep : ∀ ω₀ : Fin t.1 → Fin (k + 1),
              ∑ a : Fin (k + 1),
                ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀ a *
                  (policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a *
                    (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀) a (ℓ t.1 a) a) ^ 2) ≤
              ((k + 1 : ℕ) : ℚ) / (1 - γ) := fun ω₀ => by
            let w₀ := ctxEXP3Weights η γ pol x ℓ t.1 ω₀
            let p₀ := ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀
            have hid :
                ∑ a : Fin (k + 1),
                  p₀ a * (policyActionMass pol (x t.1) w₀ a * (iwLoss p₀ a (ℓ t.1 a) a) ^ 2) =
                ∑ π : Fin (M + 1),
                  polDist w₀ π *
                    (∑ a_played : Fin (k + 1),
                      p₀ a_played *
                        (ctxPolicyEstLoss pol (x t.1) p₀ a_played (ℓ t.1 a_played) π) ^ 2) := by
              have hinner_eq : ∀ π : Fin (M + 1),
                  ∑ a_played : Fin (k + 1),
                    p₀ a_played *
                      (ctxPolicyEstLoss pol (x t.1) p₀ a_played (ℓ t.1 a_played) π) ^ 2 =
                  p₀ (pol π (x t.1)) *
                    (iwLoss p₀ (pol π (x t.1)) (ℓ t.1 (pol π (x t.1))) (pol π (x t.1))) ^ 2 := by
                intro π
                have hrew : ∀ a_played : Fin (k + 1),
                    p₀ a_played *
                      (ctxPolicyEstLoss pol (x t.1) p₀ a_played (ℓ t.1 a_played) π) ^ 2 =
                      if a_played = pol π (x t.1) then
                        p₀ a_played * (iwLoss p₀ a_played (ℓ t.1 a_played) a_played) ^ 2
                      else 0 := fun a_played => by
                  unfold ctxPolicyEstLoss iwLoss
                  by_cases h : a_played = pol π (x t.1)
                  · subst h; simp
                  · have h' : pol π (x t.1) ≠ a_played := Ne.symm h
                    simp [h, h']
                simp_rw [hrew]
                rw [Finset.sum_ite_eq' Finset.univ (pol π (x t.1))]
                simp
              simp_rw [hinner_eq]
              rw [sum_polDist_mul_eq_sum_actionMass pol (x t.1) w₀
                (fun a => p₀ a * (iwLoss p₀ a (ℓ t.1 a) a) ^ 2)]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [hid]
            exact ctxPolicyEstLoss_weighted_second_moment_le pol (x t.1)
              (ctxEXP3Weights_pos hη hγ0 hγ1 pol x hℓ t.1 ω₀) hγ0 hγ1 (hℓ t.1)
          calc ∑ ω₀ : Fin t.1 → Fin (k + 1),
                ctxEXP3PathProb η γ pol x ℓ t.1 ω₀ *
                  (∑ a : Fin (k + 1),
                    ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀ a *
                      (policyActionMass pol (x t.1) (ctxEXP3Weights η γ pol x ℓ t.1 ω₀) a *
                        (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 ω₀) a (ℓ t.1 a) a) ^ 2))
              ≤ ∑ ω₀ : Fin t.1 → Fin (k + 1),
                  ctxEXP3PathProb η γ pol x ℓ t.1 ω₀ * (((k + 1 : ℕ) : ℚ) / (1 - γ)) :=
                Finset.sum_le_sum fun ω₀ _ =>
                  mul_le_mul_of_nonneg_left (hstep ω₀)
                    (ctxEXP3PathProb_pos hη hγ0 hγ1 pol x hℓ t.1 ω₀).le
            _ = ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
                rw [← Finset.sum_mul, ctxEXP3PathProb_sum_one hη hγ0 hγ1 pol x hℓ t.1, one_mul]
      _ = (((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  -- (4) Average the pathwise potential bound over `ctxEXP3PathProb`!
  have hE_path :
      (∑ ω : Fin T → Fin (k + 1),
        ctxEXP3PathProb η γ pol x ℓ T ω *
          ∑ t : Fin T,
            policyActionMass pol (x t.1)
              (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                (ω t) (ℓ t.1 (ω t)) (ω t)) -
      (∑ ω : Fin T → Fin (k + 1),
        ctxEXP3PathProb η γ pol x ℓ T ω *
          ∑ t : Fin T, ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar) ≤
      ((κ : ℚ) + 1) / η +
        η * ∑ ω : Fin T → Fin (k + 1),
          ctxEXP3PathProb η γ pol x ℓ T ω *
            ∑ t : Fin T,
              policyActionMass pol (x t.1)
                (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                  (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hsum1 :
        ∑ ω : Fin T → Fin (k + 1),
          ctxEXP3PathProb η γ pol x ℓ T ω *
            ((∑ t : Fin T,
                policyActionMass pol (x t.1)
                  (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                    (ω t) (ℓ t.1 (ω t)) (ω t)) -
              ∑ t : Fin T, ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar) ≤
        ∑ ω : Fin T → Fin (k + 1),
          ctxEXP3PathProb η γ pol x ℓ T ω *
            (((κ : ℚ) + 1) / η +
              η * ∑ t : Fin T,
                policyActionMass pol (x t.1)
                  (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                    (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2) :=
      Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left
          (ctxEXP3_pathwise_regret_bound hη hγ0 hγ1 pol x hℓ hcard T ω πStar)
          (ctxEXP3PathProb_pos hη hγ0 hγ1 pol x hℓ T ω).le
    have hLrew :
        ∑ ω : Fin T → Fin (k + 1),
          (ctxEXP3PathProb η γ pol x ℓ T ω *
              ∑ t : Fin T,
                policyActionMass pol (x t.1)
                  (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                    (ω t) (ℓ t.1 (ω t)) (ω t) -
            ctxEXP3PathProb η γ pol x ℓ T ω *
              ∑ t : Fin T, ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar) =
        ∑ ω : Fin T → Fin (k + 1),
          ctxEXP3PathProb η γ pol x ℓ T ω *
            ((∑ t : Fin T,
                policyActionMass pol (x t.1)
                  (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                    (ω t) (ℓ t.1 (ω t)) (ω t)) -
              ∑ t : Fin T, ctxEXP3EstLoss η γ pol x ℓ ω t.1 t.2 πStar) :=
      Finset.sum_congr rfl fun ω _ => by ring
    have hRrew :
        ∑ ω : Fin T → Fin (k + 1),
          ctxEXP3PathProb η γ pol x ℓ T ω *
            (((κ : ℚ) + 1) / η +
              η * ∑ t : Fin T,
                policyActionMass pol (x t.1)
                  (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                    (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2) =
        ((κ : ℚ) + 1) / η +
          η * ∑ ω : Fin T → Fin (k + 1),
            ctxEXP3PathProb η γ pol x ℓ T ω *
              ∑ t : Fin T,
                policyActionMass pol (x t.1)
                  (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
                  (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                    (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        ctxEXP3PathProb_sum_one hη hγ0 hγ1 pol x hℓ T, one_mul]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    linarith
  have hmul_var :
      η * (∑ ω : Fin T → Fin (k + 1),
        ctxEXP3PathProb η γ pol x ℓ T ω *
          ∑ t : Fin T,
            policyActionMass pol (x t.1)
              (ctxEXP3Weights η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω)) (ω t) *
              (iwLoss (ctxEXP3ActionDist η γ pol x ℓ t.1 (pathPrefix (Nat.le_of_lt t.2) ω))
                (ω t) (ℓ t.1 (ω t)) (ω t)) ^ 2) ≤
      (η * ((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
    have h := mul_le_mul_of_nonneg_left hE_var_le hη.le
    have heq : η * ((((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ)) =
        (η * ((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by ring
    linarith
  unfold ctxExpectedRegret
  linarith

/-- **EXPLICIT MINIMAX-OPTIMAL `O(√(K * T * log₂ |Π|))` TUNED CONTEXTUAL BANDIT REGRET
(`contextualRatEXP3_sqrt_regret_rat`)**:
With purely rational parameters `γ = 1 / (2 * (Nat.sqrt T + 1))` and
`η = (Nat.sqrt (κ + 1) + 1) / (Nat.sqrt ((k + 1) * T) + 1)`, `contextualRatEXP3` achieves
`ctxExpectedRegret ≤ (7 / 2) * (√(κ + 1) + 1) * (√((k + 1) * T) + 1)` — completely `ℝ`-free! -/
theorem contextualRatEXP3_sqrt_regret_rat
    (pol : Fin (M + 1) → X → Fin (k + 1)) (x : ℕ → X)
    {ℓ : ℕ → Fin (k + 1) → ℚ} (hℓ : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1)
    {κ : ℕ} (hcard : M + 1 ≤ 2 ^ κ) (T : ℕ) (πStar : Fin (M + 1)) :
    let γ : ℚ := 1 / (2 * ((Nat.sqrt T : ℚ) + 1))
    let η : ℚ := ((Nat.sqrt (κ + 1) : ℚ) + 1) / ((Nat.sqrt ((k + 1) * T) : ℚ) + 1)
    ctxExpectedRegret η γ pol x ℓ T πStar ≤
      (7 / 2 : ℚ) * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((k + 1) * T) : ℚ) + 1) := by
  intro γ η
  have hsqT_pos : (0 : ℚ) < (Nat.sqrt T : ℚ) + 1 := by positivity
  have hsqKT_pos : (0 : ℚ) < (Nat.sqrt ((k + 1) * T) : ℚ) + 1 := by positivity
  have hsqK_pos : (0 : ℚ) < (Nat.sqrt (κ + 1) : ℚ) + 1 := by positivity
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ_half : γ ≤ 1 / 2 := by
    dsimp [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℚ) (Nat.sqrt T)]
  have hγ1 : γ < 1 := lt_of_le_of_lt hγ_half (by norm_num)
  have hη : 0 < η := div_pos hsqK_pos hsqKT_pos
  have hbase := contextualRatEXP3_expected_regret_bound_rat hη hγ0 hγ1 pol x hℓ hcard T πStar
  have hT_le_sq : (T : ℚ) ≤ ((Nat.sqrt T : ℚ) + 1) ^ 2 := by
    have h : T ≤ (Nat.sqrt T + 1) * (Nat.sqrt T + 1) := le_of_lt (Nat.lt_succ_sqrt T)
    have hq : (T : ℚ) ≤ ((Nat.sqrt T + 1 : ℕ) : ℚ) * ((Nat.sqrt T + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith [sq ((Nat.sqrt T : ℚ) + 1)]
  have hKT_le_sq : ((k + 1 : ℕ) : ℚ) * (T : ℚ) ≤ ((Nat.sqrt ((k + 1) * T) : ℚ) + 1) ^ 2 := by
    have h : (k + 1) * T ≤ (Nat.sqrt ((k + 1) * T) + 1) * (Nat.sqrt ((k + 1) * T) + 1) :=
      le_of_lt (Nat.lt_succ_sqrt ((k + 1) * T))
    have hq : (((k + 1) * T : ℕ) : ℚ) ≤
        ((Nat.sqrt ((k + 1) * T) + 1 : ℕ) : ℚ) * ((Nat.sqrt ((k + 1) * T) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq ⊢
    linarith [sq ((Nat.sqrt ((k + 1) * T) : ℚ) + 1)]
  have hκ_le_sq : (κ : ℚ) + 1 ≤ ((Nat.sqrt (κ + 1) : ℚ) + 1) ^ 2 := by
    have h : κ + 1 ≤ (Nat.sqrt (κ + 1) + 1) * (Nat.sqrt (κ + 1) + 1) :=
      le_of_lt (Nat.lt_succ_sqrt (κ + 1))
    have hq : ((κ + 1 : ℕ) : ℚ) ≤
        ((Nat.sqrt (κ + 1) + 1 : ℕ) : ℚ) * ((Nat.sqrt (κ + 1) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith [sq ((Nat.sqrt (κ + 1) : ℚ) + 1)]
  have hsqT_le_sqKT : (Nat.sqrt T : ℚ) + 1 ≤ (Nat.sqrt ((k + 1) * T) : ℚ) + 1 := by
    have h : T ≤ (k + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos k)
    have h2 : Nat.sqrt T ≤ Nat.sqrt ((k + 1) * T) := Nat.sqrt_le_sqrt h
    have hq : (Nat.sqrt T : ℚ) ≤ (Nat.sqrt ((k + 1) * T) : ℚ) := by exact_mod_cast h2
    linarith
  have hterm1 : γ * (T : ℚ) ≤
      (1 / 2 : ℚ) * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((k + 1) * T) : ℚ) + 1) := by
    have h1 : γ * (T : ℚ) ≤ (1 / 2 : ℚ) * ((Nat.sqrt T : ℚ) + 1) := by
      dsimp [γ]
      have hden : (0 : ℚ) < 2 * ((Nat.sqrt T : ℚ) + 1) := by positivity
      rw [one_div_mul_eq_div, div_le_iff₀ hden]
      nlinarith
    have h1K : (1 : ℚ) ≤ (Nat.sqrt (κ + 1) : ℚ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℚ) (Nat.sqrt (κ + 1))]
    nlinarith
  have hterm2 : ((κ : ℚ) + 1) / η ≤
      ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((k + 1) * T) : ℚ) + 1) := by
    dsimp [η]
    rw [div_div_eq_mul_div, div_le_iff₀ hsqK_pos]
    nlinarith
  have hterm3 : (η * ((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) ≤
      2 * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((k + 1) * T) : ℚ) + 1) := by
    have h1γ_ge : (1 / 2 : ℚ) ≤ 1 - γ := by linarith
    have hinv_le : 1 / (1 - γ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℚ) < 1 - γ)]
      linarith
    have hrew : (η * ((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) =
        (1 / (1 - γ)) * (η * (((k + 1 : ℕ) : ℚ) * (T : ℚ))) := by ring
    rw [hrew]
    have hηKT : η * (((k + 1 : ℕ) : ℚ) * (T : ℚ)) ≤
        ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((k + 1) * T) : ℚ) + 1) := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ hsqKT_pos]
      nlinarith
    have hηKT_nn : 0 ≤ η * (((k + 1 : ℕ) : ℚ) * (T : ℚ)) := by positivity
    calc (1 / (1 - γ)) * (η * (((k + 1 : ℕ) : ℚ) * (T : ℚ)))
        ≤ 2 * (η * (((k + 1 : ℕ) : ℚ) * (T : ℚ))) :=
          mul_le_mul_of_nonneg_right hinv_le hηKT_nn
      _ ≤ 2 * (((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((k + 1) * T) : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left hηKT (by norm_num)
      _ = 2 * ((Nat.sqrt (κ + 1) : ℚ) + 1) * ((Nat.sqrt ((k + 1) * T) : ℚ) + 1) := by ring
  linarith

end ContextualBandits

/-! ## §2 High-Probability Adaptive-Adversary Bandit Regret Purely over `ℚ` -/

section AdaptiveAdversaryBandit

variable {k : ℕ}

/-- Harmonic `ratEXP3` weight vector interacting with a **fully adaptive adversary**
`adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ` whose round-`t` losses depend
arbitrarily on the complete past action history `hist : Fin t → Fin (k + 1)`! -/
def adaptWeights (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ) :
    (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ
  | 0, _ => fun _ => 1
  | t + 1, hist =>
    let w := adaptWeights η γ adaptLoss t (Fin.init hist)
    let a := hist (Fin.last t)
    ratEXP3Step η γ w a (adaptLoss t (Fin.init hist) a)

theorem adaptWeights_succ (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist : Fin (t + 1) → Fin (k + 1)) :
    adaptWeights η γ adaptLoss (t + 1) hist =
      ratEXP3Step η γ (adaptWeights η γ adaptLoss t (Fin.init hist))
        (hist (Fin.last t)) (adaptLoss t (Fin.init hist) (hist (Fin.last t))) :=
  rfl

/-- Adaptive-adversary `ratEXP3` play distribution at round `t` given history `hist`. -/
def adaptDist (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) : Fin (k + 1) → ℚ :=
  exp3Dist (adaptWeights η γ adaptLoss t hist) γ

/-- Exact finite-horizon trajectory probability distribution `adaptPathProb` induced by `ratEXP3`
interacting with adaptive adversary `adaptLoss`. -/
def adaptPathProb (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ) :
    (T : ℕ) → (Fin T → Fin (k + 1)) → ℚ
  | 0, _ => 1
  | T + 1, hist =>
    adaptPathProb η γ adaptLoss T (Fin.init hist) *
      adaptDist η γ adaptLoss T (Fin.init hist) (hist (Fin.last T))

theorem adaptPathProb_snoc (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist₀ : Fin T → Fin (k + 1)) (a : Fin (k + 1)) :
    adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) =
      adaptPathProb η γ adaptLoss T hist₀ * adaptDist η γ adaptLoss T hist₀ a := by
  conv_lhs => unfold adaptPathProb
  simp only [Fin.init_snoc, Fin.snoc_last]

/-- Realized importance-weighted loss estimator at round `t < T` along trajectory `hist`. -/
def adaptEstLoss (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    {T : ℕ} (hist : Fin T → Fin (k + 1)) (t : ℕ) (ht : t < T) : Fin (k + 1) → ℚ :=
  let pref := pathPrefix (Nat.le_of_lt ht) hist
  let a := hist ⟨t, ht⟩
  iwLoss (adaptDist η γ adaptLoss t pref) a (adaptLoss t pref a)

/-- Realized pathwise regret of trajectory `hist` against fixed benchmark arm `aStar` under
adaptive adversary `adaptLoss`. -/
def adaptRealizedRegret
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) (aStar : Fin (k + 1)) : ℚ :=
  (∑ t : Fin T, adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)) -
    ∑ t : Fin T, adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) aStar

theorem adaptWeights_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) (a : Fin (k + 1)) :
    0 < adaptWeights η γ adaptLoss t hist a := by
  induction t generalizing a with
  | zero => exact zero_lt_one
  | succ t ih =>
    rw [adaptWeights_succ]
    unfold ratEXP3Step
    have hp : 0 < exp3Dist (adaptWeights η γ adaptLoss t (Fin.init hist)) γ (hist (Fin.last t)) :=
      exp3Dist_pos (ih (Fin.init hist)) hγ0 hγ1 _
    have hiw : 0 ≤ iwLoss (exp3Dist (adaptWeights η γ adaptLoss t (Fin.init hist)) γ)
        (hist (Fin.last t)) (adaptLoss t (Fin.init hist) (hist (Fin.last t))) a :=
      iwLoss_nonneg hp (hℓ t (Fin.init hist) _).1 a
    exact div_pos (ih (Fin.init hist) a) (by nlinarith)

theorem adaptDist_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) (a : Fin (k + 1)) :
    0 < adaptDist η γ adaptLoss t hist a :=
  exp3Dist_pos (adaptWeights_pos hη hγ0 hγ1 hℓ t hist) hγ0 hγ1 a

theorem adaptDist_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (t : ℕ) (hist : Fin t → Fin (k + 1)) :
    ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t hist a = 1 :=
  (exp3Dist_bounds (adaptWeights_pos hη hγ0 hγ1 hℓ t hist) hγ0 hγ1.le).2.2

theorem adaptPathProb_pos {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) :
    0 < adaptPathProb η γ adaptLoss T hist := by
  induction T with
  | zero => exact zero_lt_one
  | succ T ih =>
    unfold adaptPathProb
    exact mul_pos (ih (Fin.init hist)) (adaptDist_pos hη hγ0 hγ1 hℓ T (Fin.init hist) _)

theorem adaptPathProb_sum_one {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1), adaptPathProb η γ adaptLoss T hist = 1 := by
  induction T with
  | zero => simp [adaptPathProb]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1), adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) =
          adaptPathProb η γ adaptLoss T hist₀ := fun hist₀ => by
      simp_rw [adaptPathProb_snoc, ← Finset.mul_sum,
        adaptDist_sum_one hη hγ0 hγ1 hℓ T hist₀, mul_one]
    simp_rw [hstep]
    exact ih

/-! ### §2.1 General Adaptive Martingale-Difference `L²` Concentration Engine -/

/-- Cumulative martingale sum `∑_{t < T} D t (pathPrefix hist) (hist t)` for an adaptive
round-`t` increment `D`. -/
def adaptMartSum (D : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  ∑ t : Fin T, D t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)

theorem adaptMartSum_snoc (D : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist₀ : Fin T → Fin (k + 1)) (a : Fin (k + 1)) :
    adaptMartSum D (T + 1) (Fin.snoc hist₀ a) =
      adaptMartSum D T hist₀ + D T hist₀ a := by
  unfold adaptMartSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hpref :
        pathPrefix (Nat.le_of_lt (Fin.castSucc t).2) (Fin.snoc hist₀ a) =
          pathPrefix (Nat.le_of_lt t.2) hist₀ :=
      pathPrefix_snoc_of_le (Nat.le_of_lt t.2) hist₀ a
    rw [hpref, Fin.snoc_castSucc]; rfl
  · have hpref :
        pathPrefix (Nat.le_of_lt (Fin.last T).2) (Fin.snoc hist₀ a) = hist₀ := by
      have h := pathPrefix_snoc_of_le (le_refl T) hist₀ a
      rwa [pathPrefix_refl] at h
    rw [hpref, Fin.snoc_last]; rfl

/-- **Adaptive Martingale Exact Zero Mean (`adapt_martingale_mean_zero`)**:
If `D` is a martingale difference sequence (`E[D_t | hist_t] = 0` for all `t` and `hist_t`), then
`E_{hist}[∑_{t < T} D_t] = 0` even against a fully adaptive adversary! -/
theorem adapt_martingale_mean_zero {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {D : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hmean : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t hist₀ a * D t hist₀ a = 0)
    (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * adaptMartSum D T hist = 0 := by
  induction T with
  | zero =>
    simp [adaptMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1),
          adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptMartSum D (T + 1) (Fin.snoc hist₀ a) =
        adaptPathProb η γ adaptLoss T hist₀ * adaptMartSum D T hist₀ := fun hist₀ => by
      have hrew : ∀ a : Fin (k + 1),
          adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptMartSum D (T + 1) (Fin.snoc hist₀ a) =
          (adaptPathProb η γ adaptLoss T hist₀ * adaptMartSum D T hist₀) *
              adaptDist η γ adaptLoss T hist₀ a +
            adaptPathProb η γ adaptLoss T hist₀ *
              (adaptDist η γ adaptLoss T hist₀ a * D T hist₀ a) := fun a => by
        rw [adaptPathProb_snoc, adaptMartSum_snoc]
        ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        adaptDist_sum_one hη hγ0 hγ1 hℓ T hist₀, hmean T hist₀]
      ring
    simp_rw [hstep]
    exact ih

/-- **Adaptive Martingale Exact Orthogonality & `L²` Bound (`adapt_martingale_second_moment_le`)**:
Because `E[D_t * S_t] = 0` at every step against an adaptive adversary, the second moment of
`∑_{t < T} D_t` adds without cross terms:
`E_{hist}[(∑_{t < T} D_t)^2] ≤ σSq * T`! -/
theorem adapt_martingale_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {D : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hmean : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t hist₀ a * D t hist₀ a = 0)
    {σSq : ℚ}
    (hvar : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t hist₀ a * (D t hist₀ a) ^ 2 ≤ σSq)
    (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * (adaptMartSum D T hist) ^ 2 ≤
      σSq * (T : ℚ) := by
  induction T with
  | zero =>
    simp [adaptMartSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1),
          adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            (adaptMartSum D (T + 1) (Fin.snoc hist₀ a)) ^ 2 =
        adaptPathProb η γ adaptLoss T hist₀ * (adaptMartSum D T hist₀) ^ 2 +
          adaptPathProb η γ adaptLoss T hist₀ *
            (∑ a : Fin (k + 1), adaptDist η γ adaptLoss T hist₀ a * (D T hist₀ a) ^ 2) := by
      intro hist₀
      have hrew : ∀ a : Fin (k + 1),
          adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            (adaptMartSum D (T + 1) (Fin.snoc hist₀ a)) ^ 2 =
          (adaptPathProb η γ adaptLoss T hist₀ * (adaptMartSum D T hist₀) ^ 2) *
              adaptDist η γ adaptLoss T hist₀ a +
            (2 * adaptPathProb η γ adaptLoss T hist₀ * adaptMartSum D T hist₀) *
              (adaptDist η γ adaptLoss T hist₀ a * D T hist₀ a) +
            adaptPathProb η γ adaptLoss T hist₀ *
              (adaptDist η γ adaptLoss T hist₀ a * (D T hist₀ a) ^ 2) := fun a => by
        rw [adaptPathProb_snoc, adaptMartSum_snoc]
        ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        adaptDist_sum_one hη hγ0 hγ1 hℓ T hist₀, hmean T hist₀]
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    have hterm2 :
        ∑ hist₀ : Fin T → Fin (k + 1),
          adaptPathProb η γ adaptLoss T hist₀ *
            (∑ a : Fin (k + 1), adaptDist η γ adaptLoss T hist₀ a * (D T hist₀ a) ^ 2) ≤ σSq := by
      calc ∑ hist₀ : Fin T → Fin (k + 1),
            adaptPathProb η γ adaptLoss T hist₀ *
              (∑ a : Fin (k + 1), adaptDist η γ adaptLoss T hist₀ a * (D T hist₀ a) ^ 2)
          ≤ ∑ hist₀ : Fin T → Fin (k + 1), adaptPathProb η γ adaptLoss T hist₀ * σSq :=
            Finset.sum_le_sum fun hist₀ _ =>
              mul_le_mul_of_nonneg_left (hvar T hist₀)
                (adaptPathProb_pos hη hγ0 hγ1 hℓ T hist₀).le
        _ = σSq := by
            rw [← Finset.sum_mul, adaptPathProb_sum_one hη hγ0 hγ1 hℓ T, one_mul]
    push_cast
    linarith

/-- **General Adaptive Martingale Chebyshev Concentration (`adapt_martingale_chebyshev_rat`)**. -/
theorem adapt_martingale_chebyshev_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {D : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hmean : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t hist₀ a * D t hist₀ a = 0)
    {σSq : ℚ}
    (hvar : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t hist₀ a * (D t hist₀ a) ^ 2 ≤ σSq)
    (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter (fun hist : Fin T → Fin (k + 1) => lam ≤ |adaptMartSum D T hist|),
      adaptPathProb η γ adaptLoss T hist ≤
      (σSq * (T : ℚ)) / lam ^ 2 := by
  calc ∑ hist ∈ Finset.univ.filter
          (fun hist : Fin T → Fin (k + 1) => lam ≤ |adaptMartSum D T hist|),
        adaptPathProb η γ adaptLoss T hist
      ≤ (∑ hist : Fin T → Fin (k + 1),
          adaptPathProb η γ adaptLoss T hist * (adaptMartSum D T hist) ^ 2) / lam ^ 2 :=
        rat_chebyshev_ineq (fun hist => (adaptPathProb_pos hη hγ0 hγ1 hℓ T hist).le)
          (adaptMartSum D T) hlam
    _ ≤ (σSq * (T : ℚ)) / lam ^ 2 :=
        div_le_div_of_nonneg_right
          (adapt_martingale_second_moment_le hη hγ0 hγ1 hℓ hmean hvar T)
          (sq_nonneg lam)

/-! ### §2.2 Comparator Error `estErr`, Learner Error `playErr`, `qEstErr`, & `varSum` -/

/-- Round-`t` martingale difference for the comparator importance-weighted estimation error:
`estErrDiff_t(a) = iwLoss(p_t, a, ℓ_t(a), aStar) - ℓ_t(aStar)`. -/
def estErrDiff (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (aStar : Fin (k + 1)) (t : ℕ) (hist₀ : Fin t → Fin (k + 1)) (a : Fin (k + 1)) : ℚ :=
  iwLoss (adaptDist η γ adaptLoss t hist₀) a (adaptLoss t hist₀ a) aStar -
    adaptLoss t hist₀ aStar

/-- Cumulative comparator estimation error along trajectory `hist`:
`estErr η γ adaptLoss aStar T hist = ∑_{t < T} (iwLoss_t(aStar) - adaptLoss_t(aStar))`. -/
def estErr (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (aStar : Fin (k + 1)) (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  adaptMartSum (estErrDiff η γ adaptLoss aStar) T hist

theorem estErr_eq_sum (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (aStar : Fin (k + 1)) (T : ℕ) (hist : Fin T → Fin (k + 1)) :
    estErr η γ adaptLoss aStar T hist =
      (∑ t : Fin T, adaptEstLoss η γ adaptLoss hist t.1 t.2 aStar) -
        ∑ t : Fin T, adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) aStar := by
  unfold estErr adaptMartSum estErrDiff adaptEstLoss
  rw [Finset.sum_sub_distrib]

/-- **Exact Martingale Zero-Mean for Comparator Error Against Adaptive Adversaries
(`adapt_estErr_mean_zero`)**: `E_{hist}[estErr T hist] = 0`! -/
theorem adapt_estErr_mean_zero {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (aStar : Fin (k + 1)) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * estErr η γ adaptLoss aStar T hist = 0 := by
  apply adapt_martingale_mean_zero hη hγ0 hγ1 hℓ
  intro t hist₀
  unfold estErrDiff
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,
    iwLoss_unbiased (fun a => ne_of_gt (adaptDist_pos hη hγ0 hγ1 hℓ t hist₀ a))
      (adaptLoss t hist₀) aStar,
    ← Finset.sum_mul, adaptDist_sum_one hη hγ0 hγ1 hℓ t hist₀, one_mul, sub_self]

/-- **Exact `L²` Second Moment Bound for Comparator Error Against Adaptive Adversaries
(`adapt_estErr_second_moment_le`)**:
`E_{hist}[(estErr T hist)^2] ≤ ((k + 1) / γ) * T`! -/
theorem adapt_estErr_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (aStar : Fin (k + 1)) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * (estErr η γ adaptLoss aStar T hist) ^ 2 ≤
      (((k + 1 : ℕ) : ℚ) / γ) * (T : ℚ) := by
  apply adapt_martingale_second_moment_le hη hγ0.le hγ1 hℓ
  · intro t hist₀
    unfold estErrDiff
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,
      iwLoss_unbiased (fun a => ne_of_gt (adaptDist_pos hη hγ0.le hγ1 hℓ t hist₀ a))
        (adaptLoss t hist₀) aStar,
      ← Finset.sum_mul, adaptDist_sum_one hη hγ0.le hγ1 hℓ t hist₀, one_mul, sub_self]
  · intro t hist₀
    let p := adaptDist η γ adaptLoss t hist₀
    have hp_pos : ∀ a, 0 < p a := adaptDist_pos hη hγ0.le hγ1 hℓ t hist₀
    have hp1 : ∑ a : Fin (k + 1), p a = 1 := adaptDist_sum_one hη hγ0.le hγ1 hℓ t hist₀
    have hμ : ∑ a : Fin (k + 1), p a * iwLoss p a (adaptLoss t hist₀ a) aStar =
        adaptLoss t hist₀ aStar :=
      iwLoss_unbiased (fun a => ne_of_gt (hp_pos a)) (adaptLoss t hist₀) aStar
    have hvar_le :
        ∑ a : Fin (k + 1), p a * (estErrDiff η γ adaptLoss aStar t hist₀ a) ^ 2 ≤
          ∑ a : Fin (k + 1), p a * (iwLoss p a (adaptLoss t hist₀ a) aStar) ^ 2 := by
      have h := rat_var_le_second_moment hp1 (fun a => iwLoss p a (adaptLoss t hist₀ a) aStar)
      dsimp only at h
      rw [hμ] at h
      exact h
    have hfloor : γ / ((k + 1 : ℕ) : ℚ) ≤ p aStar :=
      (exp3Dist_bounds (adaptWeights_pos hη hγ0.le hγ1 hℓ t hist₀) hγ0.le hγ1.le).1 aStar
    have hinv : 1 / p aStar ≤ ((k + 1 : ℕ) : ℚ) / γ := by
      have hKpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [div_le_div_iff₀ (hp_pos aStar) hγ0]
      have h1 := (div_le_iff₀ hKpos).mp hfloor
      linarith
    exact le_trans hvar_le (le_trans (iwLoss_second_moment_le hp_pos (hℓ t hist₀) aStar) hinv)

/-- **`ℚ`-Exact Chebyshev Tail Bound for Adaptive Comparator Error (`adapt_estErr_chebyshev_rat`)**:
For EVERY `λ > 0`:
`P_{hist}(|estErr T hist| ≥ λ) ≤ ((k + 1) * T) / (γ * λ^2)`! -/
theorem adapt_estErr_chebyshev_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (aStar : Fin (k + 1)) (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) => lam ≤ |estErr η γ adaptLoss aStar T hist|),
      adaptPathProb η γ adaptLoss T hist ≤
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (γ * lam ^ 2) := by
  have h1 :=
    rat_chebyshev_ineq (fun hist => (adaptPathProb_pos hη hγ0.le hγ1 hℓ T hist).le)
      (estErr η γ adaptLoss aStar T) hlam
  have h2 := adapt_estErr_second_moment_le hη hγ0 hγ1 hℓ aStar T
  have h3 := le_trans h1 (div_le_div_of_nonneg_right h2 (sq_nonneg lam))
  have hrew : ((((k + 1 : ℕ) : ℚ) / γ) * (T : ℚ)) / lam ^ 2 =
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (γ * lam ^ 2) := by ring
  linarith

/-- Round-`t` martingale difference for realized vs expected learner loss:
`playErrDiff_t(a) = ℓ_t(a) - ∑ b, p_t(b) * ℓ_t(b)`. -/
def playErrDiff (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist₀ : Fin t → Fin (k + 1)) (a : Fin (k + 1)) : ℚ :=
  adaptLoss t hist₀ a -
    ∑ b : Fin (k + 1), adaptDist η γ adaptLoss t hist₀ b * adaptLoss t hist₀ b

/-- Cumulative realized-vs-expected learner loss deviation along `hist`:
`playErr T hist = ∑_{t < T} (ℓ_t(a_t) - ∑ b, p_t(b) * ℓ_t(b))`. -/
def playErr (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  adaptMartSum (playErrDiff η γ adaptLoss) T hist

theorem adapt_playErr_mean_zero {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * playErr η γ adaptLoss T hist = 0 := by
  apply adapt_martingale_mean_zero hη hγ0 hγ1 hℓ
  intro t hist₀
  unfold playErrDiff
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
    adaptDist_sum_one hη hγ0 hγ1 hℓ t hist₀, one_mul, sub_self]

theorem adapt_playErr_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * (playErr η γ adaptLoss T hist) ^ 2 ≤ (T : ℚ) := by
  have h := adapt_martingale_second_moment_le (σSq := 1) hη hγ0 hγ1 hℓ
    (D := playErrDiff η γ adaptLoss)
    (fun t hist₀ => by
      unfold playErrDiff
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        adaptDist_sum_one hη hγ0 hγ1 hℓ t hist₀, one_mul, sub_self])
    (fun t hist₀ => by
      have hp1 := adaptDist_sum_one hη hγ0 hγ1 hℓ t hist₀
      have hvar := rat_var_le_second_moment hp1 (adaptLoss t hist₀)
      calc ∑ a : Fin (k + 1),
            adaptDist η γ adaptLoss t hist₀ a * (playErrDiff η γ adaptLoss t hist₀ a) ^ 2
          ≤ ∑ a : Fin (k + 1),
              adaptDist η γ adaptLoss t hist₀ a * (adaptLoss t hist₀ a) ^ 2 := hvar
        _ ≤ ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t hist₀ a * 1 := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left
                (by nlinarith [(hℓ t hist₀ a).1, (hℓ t hist₀ a).2])
                (adaptDist_pos hη hγ0 hγ1 hℓ t hist₀ a).le
        _ = 1 := by simp [hp1])
    T
  unfold playErr
  linarith

theorem adapt_playErr_chebyshev_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) => lam ≤ |playErr η γ adaptLoss T hist|),
      adaptPathProb η γ adaptLoss T hist ≤ (T : ℚ) / lam ^ 2 :=
  le_trans
    (rat_chebyshev_ineq (fun hist => (adaptPathProb_pos hη hγ0 hγ1 hℓ T hist).le)
      (playErr η γ adaptLoss T) hlam)
    (div_le_div_of_nonneg_right (adapt_playErr_second_moment_le hη hγ0 hγ1 hℓ T) (sq_nonneg lam))

/-- Round-`t` martingale difference for MWU-weighted estimated loss:
`qEstErrDiff_t(a) = (∑ b, q_t(b) * ℓ_t(b)) - q_t(a) * iwLoss(p_t, a, ℓ_t(a), a)`. -/
def qEstErrDiff (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (t : ℕ) (hist₀ : Fin t → Fin (k + 1)) (a : Fin (k + 1)) : ℚ :=
  (∑ b : Fin (k + 1), normWeights (adaptWeights η γ adaptLoss t hist₀) b * adaptLoss t hist₀ b) -
    normWeights (adaptWeights η γ adaptLoss t hist₀) a *
      iwLoss (adaptDist η γ adaptLoss t hist₀) a (adaptLoss t hist₀ a) a

/-- Cumulative MWU-weighted estimated-loss deviation along `hist`. -/
def qEstErr (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  adaptMartSum (qEstErrDiff η γ adaptLoss) T hist

theorem adapt_qEstErr_second_moment_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * (qEstErr η γ adaptLoss T hist) ^ 2 ≤
      (1 / (1 - γ)) * (T : ℚ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hmean_eq : ∀ t (hist₀ : Fin t → Fin (k + 1)),
      ∑ a : Fin (k + 1),
        adaptDist η γ adaptLoss t hist₀ a *
          (normWeights (adaptWeights η γ adaptLoss t hist₀) a *
            iwLoss (adaptDist η γ adaptLoss t hist₀) a (adaptLoss t hist₀ a) a) =
      ∑ b : Fin (k + 1),
        normWeights (adaptWeights η γ adaptLoss t hist₀) b * adaptLoss t hist₀ b := by
    intro t hist₀
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold iwLoss
    simp only [↓reduceIte]
    have hpne := ne_of_gt (adaptDist_pos hη hγ0 hγ1 hℓ t hist₀ a)
    field_simp [hpne]
  apply adapt_martingale_second_moment_le hη hγ0 hγ1 hℓ
  · intro t hist₀
    unfold qEstErrDiff
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      adaptDist_sum_one hη hγ0 hγ1 hℓ t hist₀, one_mul, hmean_eq t hist₀, sub_self]
  · intro t hist₀
    let p := adaptDist η γ adaptLoss t hist₀
    let q := normWeights (adaptWeights η γ adaptLoss t hist₀)
    let Z : Fin (k + 1) → ℚ := fun a => q a * iwLoss p a (adaptLoss t hist₀ a) a
    have hp_pos : ∀ a, 0 < p a := adaptDist_pos hη hγ0 hγ1 hℓ t hist₀
    have hp1 : ∑ a : Fin (k + 1), p a = 1 := adaptDist_sum_one hη hγ0 hγ1 hℓ t hist₀
    have hw_pos : ∀ a, 0 < adaptWeights η γ adaptLoss t hist₀ a :=
      adaptWeights_pos hη hγ0 hγ1 hℓ t hist₀
    have hZpos : 0 < ∑ b : Fin (k + 1), adaptWeights η γ adaptLoss t hist₀ b :=
      Finset.sum_pos (fun b _ => hw_pos b) Finset.univ_nonempty
    have hq_nn : ∀ a, 0 ≤ q a := fun a => div_nonneg (hw_pos a).le hZpos.le
    have hq_sum : ∑ a : Fin (k + 1), q a = 1 := by
      dsimp only [q]; unfold normWeights
      rw [← Finset.sum_div]; exact div_self (ne_of_gt hZpos)
    have hsq_symm : ∀ a : Fin (k + 1),
        (qEstErrDiff η γ adaptLoss t hist₀ a) ^ 2 = (Z a - ∑ b : Fin (k + 1), p b * Z b) ^ 2 := by
      intro a
      unfold qEstErrDiff
      have hμ : ∑ b : Fin (k + 1), p b * Z b = ∑ b : Fin (k + 1), q b * adaptLoss t hist₀ b :=
        hmean_eq t hist₀
      rw [hμ]
      ring
    simp_rw [hsq_symm]
    calc ∑ a : Fin (k + 1), p a * (Z a - ∑ b : Fin (k + 1), p b * Z b) ^ 2
        ≤ ∑ a : Fin (k + 1), p a * (Z a) ^ 2 := rat_var_le_second_moment hp1 Z
      _ ≤ ∑ a : Fin (k + 1), q a * (1 / (1 - γ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          dsimp only [Z]
          unfold iwLoss
          simp only [↓reduceIte]
          have hpne := ne_of_gt (hp_pos a)
          have hqp : (1 - γ) * q a ≤ p a :=
            (exp3Dist_bounds hw_pos hγ0 hγ1.le).2.1 a
          have hq_div_p : q a / p a ≤ 1 / (1 - γ) := by
            rw [div_le_div_iff₀ (hp_pos a) h1γ]
            linarith
          have hsimp : p a * (q a * (adaptLoss t hist₀ a / p a)) ^ 2 =
              q a * ((q a / p a) * (adaptLoss t hist₀ a) ^ 2) := by
            field_simp [hpne]
          rw [hsimp]
          have hℓ2 : (adaptLoss t hist₀ a) ^ 2 ≤ 1 := by
            nlinarith [(hℓ t hist₀ a).1, (hℓ t hist₀ a).2]
          have hinner : (q a / p a) * (adaptLoss t hist₀ a) ^ 2 ≤ 1 / (1 - γ) := by
            calc (q a / p a) * (adaptLoss t hist₀ a) ^ 2
                ≤ (q a / p a) * 1 :=
                  mul_le_mul_of_nonneg_left hℓ2 (div_nonneg (hq_nn a) (hp_pos a).le)
              _ = q a / p a := mul_one _
              _ ≤ 1 / (1 - γ) := hq_div_p
          exact mul_le_mul_of_nonneg_left hinner (hq_nn a)
      _ = 1 / (1 - γ) := by
          rw [← Finset.sum_mul, hq_sum, one_mul]

theorem adapt_qEstErr_chebyshev_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) => lam ≤ |qEstErr η γ adaptLoss T hist|),
      adaptPathProb η γ adaptLoss T hist ≤ (T : ℚ) / ((1 - γ) * lam ^ 2) := by
  have h1 :=
    rat_chebyshev_ineq (fun hist => (adaptPathProb_pos hη hγ0 hγ1 hℓ T hist).le)
      (qEstErr η γ adaptLoss T) hlam
  have h2 := adapt_qEstErr_second_moment_le hη hγ0 hγ1 hℓ T
  have h3 := le_trans h1 (div_le_div_of_nonneg_right h2 (sq_nonneg lam))
  have h1γ : 0 < 1 - γ := by linarith
  have hrew : ((1 / (1 - γ)) * (T : ℚ)) / lam ^ 2 = (T : ℚ) / ((1 - γ) * lam ^ 2) := by
    field_simp [ne_of_gt h1γ, ne_of_gt hlam]
  linarith

/-- Cumulative pathwise potential variance sum `∑_{t < T} q_t(a_t) * (ℓ̂_t(a_t))^2`. -/
def adaptVarSum (η γ : ℚ)
    (adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) : ℚ :=
  ∑ t : Fin T,
    normWeights (adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist)) (hist t) *
      (adaptEstLoss η γ adaptLoss hist t.1 t.2 (hist t)) ^ 2

theorem adaptVarSum_nonneg {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) (hist : Fin T → Fin (k + 1)) :
    0 ≤ adaptVarSum η γ adaptLoss T hist := by
  unfold adaptVarSum
  refine Finset.sum_nonneg fun t _ => ?_
  have hw := adaptWeights_pos hη hγ0 hγ1 hℓ t.1 (pathPrefix (Nat.le_of_lt t.2) hist)
  have hZpos : 0 < ∑ b : Fin (k + 1),
      adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) b :=
    Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty
  exact mul_nonneg (div_nonneg (hw (hist t)).le hZpos.le) (sq_nonneg _)

/-- Exact `K`-variance cancellation bound on `E[adaptVarSum]` against ANY adaptive adversary! -/
theorem adapt_varSum_expect_le {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1) (T : ℕ) :
    ∑ hist : Fin T → Fin (k + 1),
      adaptPathProb η γ adaptLoss T hist * adaptVarSum η γ adaptLoss T hist ≤
      (((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ) := by
  have h1γ : 0 < 1 - γ := by linarith
  induction T with
  | zero =>
    simp [adaptVarSum]
  | succ T ih =>
    rw [sum_fin_succ_eq_sum_snoc]
    have hsnoc : ∀ (hist₀ : Fin T → Fin (k + 1)) (a : Fin (k + 1)),
        adaptVarSum η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) =
          adaptVarSum η γ adaptLoss T hist₀ +
            normWeights (adaptWeights η γ adaptLoss T hist₀) a *
              (iwLoss (adaptDist η γ adaptLoss T hist₀) a (adaptLoss T hist₀ a) a) ^ 2 := by
      intro hist₀ a
      unfold adaptVarSum adaptEstLoss
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hpref := pathPrefix_snoc_of_le (Nat.le_of_lt t.2) hist₀ a
        rw [hpref, Fin.snoc_castSucc]; rfl
      · have hpref : pathPrefix (Nat.le_of_lt (Fin.last T).2) (Fin.snoc hist₀ a) = hist₀ := by
          have h := pathPrefix_snoc_of_le (le_refl T) hist₀ a
          rwa [pathPrefix_refl] at h
        rw [hpref, Fin.snoc_last]; rfl
    have hstep : ∀ hist₀ : Fin T → Fin (k + 1),
        ∑ a : Fin (k + 1),
          adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptVarSum η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) ≤
        adaptPathProb η γ adaptLoss T hist₀ * adaptVarSum η γ adaptLoss T hist₀ +
          adaptPathProb η γ adaptLoss T hist₀ * (((k + 1 : ℕ) : ℚ) / (1 - γ)) := by
      intro hist₀
      have hrew : ∀ a : Fin (k + 1),
          adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) *
            adaptVarSum η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) =
          (adaptPathProb η γ adaptLoss T hist₀ * adaptVarSum η γ adaptLoss T hist₀) *
              adaptDist η γ adaptLoss T hist₀ a +
            adaptPathProb η γ adaptLoss T hist₀ *
              (adaptDist η γ adaptLoss T hist₀ a *
                (normWeights (adaptWeights η γ adaptLoss T hist₀) a *
                  (iwLoss (adaptDist η γ adaptLoss T hist₀) a (adaptLoss T hist₀ a) a) ^ 2)) :=
        fun a => by rw [adaptPathProb_snoc, hsnoc]; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        adaptDist_sum_one hη hγ0 hγ1 hℓ T hist₀, mul_one]
      have hK_step :
          ∑ a : Fin (k + 1),
            adaptDist η γ adaptLoss T hist₀ a *
              (normWeights (adaptWeights η γ adaptLoss T hist₀) a *
                (iwLoss (adaptDist η γ adaptLoss T hist₀) a (adaptLoss T hist₀ a) a) ^ 2) ≤
          ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
        calc ∑ a : Fin (k + 1),
              adaptDist η γ adaptLoss T hist₀ a *
                (normWeights (adaptWeights η γ adaptLoss T hist₀) a *
                  (iwLoss (adaptDist η γ adaptLoss T hist₀) a (adaptLoss T hist₀ a) a) ^ 2)
            ≤ ∑ _a : Fin (k + 1), (1 : ℚ) / (1 - γ) := by
              refine Finset.sum_le_sum fun a _ => ?_
              unfold iwLoss
              simp only [↓reduceIte]
              have hp_pos := adaptDist_pos hη hγ0 hγ1 hℓ T hist₀ a
              have hp_ne := ne_of_gt hp_pos
              have hw_pos := adaptWeights_pos hη hγ0 hγ1 hℓ T hist₀
              have hqp : (1 - γ) * normWeights (adaptWeights η γ adaptLoss T hist₀) a ≤
                  adaptDist η γ adaptLoss T hist₀ a :=
                (exp3Dist_bounds hw_pos hγ0 hγ1.le).2.1 a
              have hq_div_p :
                  normWeights (adaptWeights η γ adaptLoss T hist₀) a /
                    adaptDist η γ adaptLoss T hist₀ a ≤ 1 / (1 - γ) := by
                rw [div_le_div_iff₀ hp_pos h1γ]; linarith
              have hsimp :
                  adaptDist η γ adaptLoss T hist₀ a *
                    (normWeights (adaptWeights η γ adaptLoss T hist₀) a *
                      (adaptLoss T hist₀ a / adaptDist η γ adaptLoss T hist₀ a) ^ 2) =
                  (normWeights (adaptWeights η γ adaptLoss T hist₀) a /
                    adaptDist η γ adaptLoss T hist₀ a) * (adaptLoss T hist₀ a) ^ 2 := by
                field_simp [hp_ne]
              rw [hsimp]
              have hℓ2 : (adaptLoss T hist₀ a) ^ 2 ≤ 1 := by
                nlinarith [(hℓ T hist₀ a).1, (hℓ T hist₀ a).2]
              have hq_div_nn : 0 ≤ normWeights (adaptWeights η γ adaptLoss T hist₀) a /
                  adaptDist η γ adaptLoss T hist₀ a :=
                div_nonneg
                  (div_nonneg (hw_pos a).le
                    (Finset.sum_pos (fun b _ => hw_pos b) Finset.univ_nonempty).le)
                  hp_pos.le
              calc (normWeights (adaptWeights η γ adaptLoss T hist₀) a /
                      adaptDist η γ adaptLoss T hist₀ a) * (adaptLoss T hist₀ a) ^ 2
                  ≤ (normWeights (adaptWeights η γ adaptLoss T hist₀) a /
                      adaptDist η γ adaptLoss T hist₀ a) * 1 :=
                    mul_le_mul_of_nonneg_left hℓ2 hq_div_nn
                _ = normWeights (adaptWeights η γ adaptLoss T hist₀) a /
                      adaptDist η γ adaptLoss T hist₀ a := mul_one _
                _ ≤ 1 / (1 - γ) := hq_div_p
          _ = ((k + 1 : ℕ) : ℚ) / (1 - γ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      linarith [mul_le_mul_of_nonneg_left hK_step (adaptPathProb_pos hη hγ0 hγ1 hℓ T hist₀).le]
    calc ∑ hist₀ : Fin T → Fin (k + 1),
          ∑ a : Fin (k + 1),
            adaptPathProb η γ adaptLoss (T + 1) (Fin.snoc hist₀ a) *
              adaptVarSum η γ adaptLoss (T + 1) (Fin.snoc hist₀ a)
        ≤ ∑ hist₀ : Fin T → Fin (k + 1),
            (adaptPathProb η γ adaptLoss T hist₀ * adaptVarSum η γ adaptLoss T hist₀ +
              adaptPathProb η γ adaptLoss T hist₀ * (((k + 1 : ℕ) : ℚ) / (1 - γ))) :=
          Finset.sum_le_sum fun hist₀ _ => hstep hist₀
      _ = (∑ hist₀ : Fin T → Fin (k + 1),
            adaptPathProb η γ adaptLoss T hist₀ * adaptVarSum η γ adaptLoss T hist₀) +
          (((k + 1 : ℕ) : ℚ) / (1 - γ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            adaptPathProb_sum_one hη hγ0 hγ1 hℓ T, one_mul]
      _ ≤ (((k + 1 : ℕ) : ℚ) / (1 - γ)) * ((T + 1 : ℕ) : ℚ) := by
          push_cast at ih ⊢; linarith

/-- Markov tail bound for `adaptVarSum` against ANY adaptive adversary. -/
theorem adapt_varSum_markov_rat {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    (T : ℕ) {lam : ℚ} (hlam : 0 < lam) :
    ∑ hist ∈ Finset.univ.filter
        (fun hist : Fin T → Fin (k + 1) => lam ≤ adaptVarSum η γ adaptLoss T hist),
      adaptPathProb η γ adaptLoss T hist ≤
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / ((1 - γ) * lam) := by
  have h1 :=
    rat_markov_ineq (fun hist => (adaptPathProb_pos hη hγ0 hγ1 hℓ T hist).le)
      (adaptVarSum_nonneg hη hγ0 hγ1 hℓ T) hlam
  have h2 := adapt_varSum_expect_le hη hγ0 hγ1 hℓ T
  have h3 := le_trans h1 (div_le_div_of_nonneg_right h2 hlam.le)
  have h1γ : 0 < 1 - γ := by linarith
  have hrew : ((((k + 1 : ℕ) : ℚ) / (1 - γ)) * (T : ℚ)) / lam =
      (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / ((1 - γ) * lam) := by
    field_simp [ne_of_gt h1γ, ne_of_gt hlam]
  linarith

/-! ### §2.3 Pathwise Adaptive Reduction & Flagship `1 - δ` High-Probability Regret Theorem -/

/-- **Pathwise Potential Bound Against Adaptive Adversaries (`adapt_pathwise_regret_bound`)**:
Along any fixed trajectory `hist : Fin T → Fin (k + 1)`, freezing the adversary's realized
losses into an oblivious sequence `ℓ_hist` identifies `adaptWeights` with `ratEXP3Weights`,
yielding the exact pathwise bound via `BanditDefensiveLI.ratEXP3_pathwise_regret_bound`! -/
theorem adapt_pathwise_regret_bound {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : k + 1 ≤ 2 ^ κ) (T : ℕ)
    (hist : Fin T → Fin (k + 1)) (aStar : Fin (k + 1)) :
    (∑ t : Fin T,
        normWeights (adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
          (hist t) * adaptEstLoss η γ adaptLoss hist t.1 t.2 (hist t)) -
      (∑ t : Fin T, adaptEstLoss η γ adaptLoss hist t.1 t.2 aStar) ≤
      ((κ : ℚ) + 1) / η + η * adaptVarSum η γ adaptLoss T hist := by
  let ℓ_hist : ℕ → Fin (k + 1) → ℚ := fun t a =>
    if ht : t < T then adaptLoss t (pathPrefix (Nat.le_of_lt ht) hist) a else 0
  have hℓ_hist : ∀ t a, 0 ≤ ℓ_hist t a ∧ ℓ_hist t a ≤ 1 := fun t a => by
    dsimp only [ℓ_hist]
    split_ifs with ht
    · exact hℓ t (pathPrefix (Nat.le_of_lt ht) hist) a
    · exact ⟨le_rfl, zero_le_one⟩
  have hweights_eq : ∀ (r : ℕ) (hr : r ≤ T),
      adaptWeights η γ adaptLoss r (pathPrefix hr hist) =
        ratEXP3Weights η γ ℓ_hist r (pathPrefix hr hist) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hlt : r < T := Nat.lt_of_succ_le hr
      have hle : r ≤ T := Nat.le_of_lt hlt
      have hinit : Fin.init (pathPrefix hr hist) = pathPrefix hle hist := by funext i; rfl
      have hlast : pathPrefix hr hist (Fin.last r) = hist ⟨r, hlt⟩ := rfl
      rw [adaptWeights_succ, ratEXP3Weights_succ, hinit, hlast, ih hle]
      dsimp only [ℓ_hist]
      simp only [hlt, ↓reduceDIte]
  have hest_eq : ∀ (t : Fin T) (a : Fin (k + 1)),
      adaptEstLoss η γ adaptLoss hist t.1 t.2 a =
        ratEXP3EstLoss η γ ℓ_hist hist t.1 t.2 a := fun t a => by
    unfold adaptEstLoss ratEXP3EstLoss adaptDist ratEXP3Dist
    rw [hweights_eq t.1 (Nat.le_of_lt t.2)]
    dsimp only [ℓ_hist]
    simp only [t.2, ↓reduceDIte]
  have hbase := ratEXP3_pathwise_regret_bound hη hγ0 hγ1 hℓ_hist hcard T hist aStar
  unfold adaptVarSum
  have h1 :
      (∑ t : Fin T,
        normWeights (adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist)) (hist t) *
          adaptEstLoss η γ adaptLoss hist t.1 t.2 (hist t)) =
      (∑ t : Fin T,
        normWeights (ratEXP3Weights η γ ℓ_hist t.1 (pathPrefix (Nat.le_of_lt t.2) hist)) (hist t) *
          ratEXP3EstLoss η γ ℓ_hist hist t.1 t.2 (hist t)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hweights_eq t.1 (Nat.le_of_lt t.2), hest_eq t (hist t)]
  have h2 :
      (∑ t : Fin T, adaptEstLoss η γ adaptLoss hist t.1 t.2 aStar) =
      (∑ t : Fin T, ratEXP3EstLoss η γ ℓ_hist hist t.1 t.2 aStar) :=
    Finset.sum_congr rfl fun t _ => hest_eq t aStar
  have h3 :
      (∑ t : Fin T,
        normWeights (adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist)) (hist t) *
          (adaptEstLoss η γ adaptLoss hist t.1 t.2 (hist t)) ^ 2) =
      (∑ t : Fin T,
        normWeights (ratEXP3Weights η γ ℓ_hist t.1 (pathPrefix (Nat.le_of_lt t.2) hist)) (hist t) *
          (ratEXP3EstLoss η γ ℓ_hist hist t.1 t.2 (hist t)) ^ 2) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hweights_eq t.1 (Nat.le_of_lt t.2), hest_eq t (hist t)]
  rw [h1, h2, h3]
  exact hbase

/-- **Deterministic Pathwise Decomposition of Adaptive Realized Regret**:
For EVERY trajectory `hist`,
`adaptRealizedRegret ≤ γ * T + (κ + 1) / η + η * adaptVarSum + estErr + playErr + qEstErr`! -/
theorem adapt_realized_regret_decomp {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : k + 1 ≤ 2 ^ κ) (T : ℕ)
    (hist : Fin T → Fin (k + 1)) (aStar : Fin (k + 1)) :
    adaptRealizedRegret adaptLoss T hist aStar ≤
      γ * (T : ℚ) + ((κ : ℚ) + 1) / η + η * adaptVarSum η γ adaptLoss T hist +
        estErr η γ adaptLoss aStar T hist +
        playErr η γ adaptLoss T hist +
        qEstErr η γ adaptLoss T hist := by
  have hpath := adapt_pathwise_regret_bound hη hγ0 hγ1 hℓ hcard T hist aStar
  have hexplore :
      (∑ t : Fin T,
          ∑ a : Fin (k + 1),
            adaptDist η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a *
              adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a) -
        (∑ t : Fin T,
          ∑ a : Fin (k + 1),
            normWeights (adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist)) a *
              adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a) ≤
      γ * (T : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    have hγT : γ * (T : ℚ) = ∑ _t : Fin T, γ := by simp [mul_comm]
    rw [hγT]
    refine Finset.sum_le_sum fun t _ => ?_
    let pref := pathPrefix (Nat.le_of_lt t.2) hist
    have hw := adaptWeights_pos hη hγ0 hγ1 hℓ t.1 pref
    have hZpos : 0 < ∑ b : Fin (k + 1), adaptWeights η γ adaptLoss t.1 pref b :=
      Finset.sum_pos (fun b _ => hw b) Finset.univ_nonempty
    have hq_ell_nn : 0 ≤ ∑ a : Fin (k + 1),
        normWeights (adaptWeights η γ adaptLoss t.1 pref) a * adaptLoss t.1 pref a :=
      Finset.sum_nonneg fun a _ =>
        mul_nonneg (div_nonneg (hw a).le hZpos.le) (hℓ t.1 pref a).1
    have hKpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hsplit :
        ∑ a : Fin (k + 1), adaptDist η γ adaptLoss t.1 pref a * adaptLoss t.1 pref a =
        (1 - γ) * (∑ a : Fin (k + 1),
            normWeights (adaptWeights η γ adaptLoss t.1 pref) a * adaptLoss t.1 pref a) +
          (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), adaptLoss t.1 pref a := by
      unfold adaptDist exp3Dist
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_le : ∑ a : Fin (k + 1), adaptLoss t.1 pref a ≤ ((k + 1 : ℕ) : ℚ) := by
      calc ∑ a : Fin (k + 1), adaptLoss t.1 pref a
          ≤ ∑ _a : Fin (k + 1), (1 : ℚ) := Finset.sum_le_sum fun a _ => (hℓ t.1 pref a).2
        _ = ((k + 1 : ℕ) : ℚ) := by simp
    have hterm2 : (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), adaptLoss t.1 pref a ≤ γ := by
      calc (γ / ((k + 1 : ℕ) : ℚ)) * ∑ a : Fin (k + 1), adaptLoss t.1 pref a
          ≤ (γ / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg hγ0 hKpos.le)
        _ = γ := div_mul_cancel₀ γ (ne_of_gt hKpos)
    nlinarith
  have hest := estErr_eq_sum η γ adaptLoss aStar T hist
  have hplay :
      playErr η γ adaptLoss T hist =
        (∑ t : Fin T, adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) (hist t)) -
          ∑ t : Fin T,
            ∑ a : Fin (k + 1),
              adaptDist η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a *
                adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a := by
    unfold playErr adaptMartSum playErrDiff
    rw [Finset.sum_sub_distrib]
  have hqest :
      qEstErr η γ adaptLoss T hist =
        (∑ t : Fin T,
          ∑ a : Fin (k + 1),
            normWeights (adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist)) a *
              adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist) a) -
        ∑ t : Fin T,
          normWeights (adaptWeights η γ adaptLoss t.1 (pathPrefix (Nat.le_of_lt t.2) hist))
            (hist t) * adaptEstLoss η γ adaptLoss hist t.1 t.2 (hist t) := by
    unfold qEstErr adaptMartSum qEstErrDiff adaptEstLoss
    rw [Finset.sum_sub_distrib]
  unfold adaptRealizedRegret
  linarith

/-- **Parametric High-Probability Adaptive-Adversary Bandit Regret Bound
(`adapt_bandit_high_prob_regret_general_rat`)**:
For ANY positive rational thresholds `lam₁, lam₂, lam₃, lam₄ > 0` and ANY adaptive adversary
`adaptLoss`, the probability that realized regret satisfies
`adaptRealizedRegret ≤ γ * T + (κ + 1) / η + η * lam₄ + lam₁ + lam₂ + lam₃` is at least
`1 - ((k + 1) * T / (γ * lam₁^2) + T / lam₂^2 + T / ((1 - γ) * lam₃^2)`
`  + (k + 1) * T / ((1 - γ) * lam₄))`! -/
theorem adapt_bandit_high_prob_regret_general_rat
    {η γ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : k + 1 ≤ 2 ^ κ) (T : ℕ) (aStar : Fin (k + 1))
    {lam₁ lam₂ lam₃ lam₄ : ℚ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) (hlam₄ : 0 < lam₄) :
    let bound : ℚ := γ * (T : ℚ) + ((κ : ℚ) + 1) / η + η * lam₄ + lam₁ + lam₂ + lam₃
    1 - ((((k + 1 : ℕ) : ℚ) * (T : ℚ)) / (γ * lam₁ ^ 2) +
          (T : ℚ) / lam₂ ^ 2 +
          (T : ℚ) / ((1 - γ) * lam₃ ^ 2) +
          (((k + 1 : ℕ) : ℚ) * (T : ℚ)) / ((1 - γ) * lam₄)) ≤
      ∑ hist ∈ Finset.univ.filter
          (fun hist : Fin T → Fin (k + 1) => adaptRealizedRegret adaptLoss T hist aStar ≤ bound),
        adaptPathProb η γ adaptLoss T hist := by
  intro bound
  let P := adaptPathProb η γ adaptLoss T
  have hP_nn : ∀ hist, 0 ≤ P hist := fun hist => (adaptPathProb_pos hη hγ0.le hγ1 hℓ T hist).le
  have hP1 : ∑ hist : Fin T → Fin (k + 1), P hist = 1 :=
    adaptPathProb_sum_one hη hγ0.le hγ1 hℓ T
  let B₁ : (Fin T → Fin (k + 1)) → Prop := fun hist => lam₁ ≤ |estErr η γ adaptLoss aStar T hist|
  let B₂ : (Fin T → Fin (k + 1)) → Prop := fun hist => lam₂ ≤ |playErr η γ adaptLoss T hist|
  let B₃ : (Fin T → Fin (k + 1)) → Prop := fun hist => lam₃ ≤ |qEstErr η γ adaptLoss T hist|
  let B₄ : (Fin T → Fin (k + 1)) → Prop := fun hist => lam₄ ≤ adaptVarSum η γ adaptLoss T hist
  let G : (Fin T → Fin (k + 1)) → Prop :=
    fun hist => adaptRealizedRegret adaptLoss T hist aStar ≤ bound
  -- Failure event `¬ G hist` implies `B₁ hist ∨ B₂ hist ∨ B₃ hist ∨ B₄ hist`!
  have hsub :
      Finset.univ.filter (fun hist => ¬ G hist) ⊆
        Finset.univ.filter (fun hist => (B₁ hist ∨ B₂ hist) ∨ (B₃ hist ∨ B₄ hist)) := by
    intro hist hhist
    have hnotG : ¬ G hist := (Finset.mem_filter.mp hhist).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ hist, ?_⟩
    by_contra hnotB
    push Not at hnotB
    rcases hnotB with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have h1' : estErr η γ adaptLoss aStar T hist < lam₁ :=
      lt_of_le_of_lt (le_abs_self _) (not_le.mp h1)
    have h2' : playErr η γ adaptLoss T hist < lam₂ :=
      lt_of_le_of_lt (le_abs_self _) (not_le.mp h2)
    have h3' : qEstErr η γ adaptLoss T hist < lam₃ :=
      lt_of_le_of_lt (le_abs_self _) (not_le.mp h3)
    have h4' : adaptVarSum η γ adaptLoss T hist < lam₄ := not_le.mp h4
    have hη4 : η * adaptVarSum η γ adaptLoss T hist ≤ η * lam₄ :=
      mul_le_mul_of_nonneg_left h4'.le hη.le
    have hdecomp := adapt_realized_regret_decomp hη hγ0.le hγ1 hℓ hcard T hist aStar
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
  have hb1 := adapt_estErr_chebyshev_rat hη hγ0 hγ1 hℓ aStar T hlam₁
  have hb2 := adapt_playErr_chebyshev_rat hη hγ0.le hγ1 hℓ T hlam₂
  have hb3 := adapt_qEstErr_chebyshev_rat hη hγ0.le hγ1 hℓ T hlam₃
  have hb4 := adapt_varSum_markov_rat hη hγ0.le hγ1 hℓ T hlam₄
  have hcomp := rat_complement_prob hP1 G
  linarith

/-- **FLAGSHIP `1 - δ` HIGH-PROBABILITY ADAPTIVE-ADVERSARY BANDIT REGRET THEOREM
(`adapt_bandit_high_prob_regret_rat`)**:
Against **ANY adaptive adversary** `adaptLoss`, for **ANY** failure probability `δ > 0`,
**ANY** `η > 0`, **ANY** exploration floor `γ ∈ (0, 1)`, `k + 1 ≤ 2 ^ κ`, **ANY** horizon `T`,
and **ANY** comparator arm `aStar : Fin (k + 1)`, with probability **at least `1 - δ`** purely
over `ℚ` (ZERO `ℝ`, ZERO `exp`, ZERO `Real.sqrt`!):
`adaptRealizedRegret adaptLoss T hist aStar ≤`
`  γ * T + (κ + 1) / η + η * ((4 * (k + 1) * T + 1) / ((1 - γ) * δ))`
`  + ratCeilSqrt (4 * (k + 1) * T / (γ * δ))`
`  + ratCeilSqrt (4 * T / δ)`
`  + ratCeilSqrt (4 * T / ((1 - γ) * δ))`! -/
theorem adapt_bandit_high_prob_regret_rat
    {η γ δ : ℚ} (hη : 0 < η) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ)
    {adaptLoss : (t : ℕ) → (Fin t → Fin (k + 1)) → Fin (k + 1) → ℚ}
    (hℓ : ∀ t hist a, 0 ≤ adaptLoss t hist a ∧ adaptLoss t hist a ≤ 1)
    {κ : ℕ} (hcard : k + 1 ≤ 2 ^ κ) (T : ℕ) (aStar : Fin (k + 1)) :
    let lam₁ : ℚ := ratCeilSqrt (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) / (γ * δ))
    let lam₂ : ℚ := ratCeilSqrt (4 * (T : ℚ) / δ)
    let lam₃ : ℚ := ratCeilSqrt (4 * (T : ℚ) / ((1 - γ) * δ))
    let lam₄ : ℚ := (4 * ((k + 1 : ℕ) : ℚ) * (T : ℚ) + 1) / ((1 - γ) * δ)
    let bound : ℚ := γ * (T : ℚ) + ((κ : ℚ) + 1) / η + η * lam₄ + lam₁ + lam₂ + lam₃
    1 - δ ≤
      ∑ hist ∈ Finset.univ.filter
          (fun hist : Fin T → Fin (k + 1) => adaptRealizedRegret adaptLoss T hist aStar ≤ bound),
        adaptPathProb η γ adaptLoss T hist := by
  intro lam₁ lam₂ lam₃ lam₄ bound
  have h1γ : 0 < 1 - γ := by linarith
  have hlam₁ : 0 < lam₁ := ratCeilSqrt_pos _
  have hlam₂ : 0 < lam₂ := ratCeilSqrt_pos _
  have hlam₃ : 0 < lam₃ := ratCeilSqrt_pos _
  have hlam₄ : 0 < lam₄ := div_pos (by positivity) (mul_pos h1γ hδ)
  have hgen := adapt_bandit_high_prob_regret_general_rat hη hγ0 hγ1 hℓ hcard T aStar
    hlam₁ hlam₂ hlam₃ hlam₄
  -- Show each of the four tail probabilities is `≤ δ / 4`!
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

end AdaptiveAdversaryBandit

/-! ## §3 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- Concrete 4-policy class `Fin 4 → Bool → Fin 2` enumerating ALL 4 boolean policies:
* `0`: constant `0`
* `1`: constant `1`
* `2`: `if x then 0 else 1`
* `3`: `if x then 1 else 0` -/
def benchPolicies : Fin 4 → Bool → Fin 2
  | 0, _ => 0
  | 1, _ => 1
  | 2, x => if x then 0 else 1
  | 3, x => if x then 1 else 0

/-- **Kernel-Verified Contextual Bandit Benchmark (`bench_contextualRatEXP3`)**:
Concrete 2-context (`Bool`), 2-action (`Fin 2`), 4-policy (`Fin 4`) contextual bandit verifying:
1. `ctxActionDist_bounds`: exploration floor `γ / 2 ≤ p₀ a` and simplex normalization `∑ p₀ = 1`,
2. `ctxPolicyEstLoss_unbiased`: exact unbiasedness across all 4 policies,
3. Exact `K`-variance cancellation: weighted policy second moment equals `5 / 4 ≤ 2 / (1 - γ)`
   (independent of `|Π| = 4`!),
4. Concrete 1-step rational weight update `w₁`: policies choosing `0` drop to `2 / 3`, while
   policies choosing `1` remain at `1`, AND
5. Exact 2-round contextual expected regret bound `≤ 55 / 6`! -/
theorem bench_contextualRatEXP3 :
    let w₀ : Fin 4 → ℚ := fun _ => 1
    let γ : ℚ := 1 / 4
    let η : ℚ := 1 / 2
    let ℓ : Fin 2 → ℚ := fun a => if a = 0 then 1 / 2 else 1
    let p₀ := ctxActionDist benchPolicies true w₀ γ
    let w₁ := ctxEXP3Step η benchPolicies true p₀ 0 (ℓ 0) w₀
    (∀ a : Fin 2, γ / 2 ≤ p₀ a) ∧
    (∑ a : Fin 2, p₀ a = 1) ∧
    (∀ π : Fin 4,
      ∑ a_played : Fin 2,
        p₀ a_played * ctxPolicyEstLoss benchPolicies true p₀ a_played (ℓ a_played) π =
        ℓ (benchPolicies π true)) ∧
    (∑ π : Fin 4,
      polDist w₀ π *
        (∑ a_played : Fin 2,
          p₀ a_played * (ctxPolicyEstLoss benchPolicies true p₀ a_played (ℓ a_played) π) ^ 2) =
      5 / 4) ∧
    (∑ π : Fin 4,
      polDist w₀ π *
        (∑ a_played : Fin 2,
          p₀ a_played * (ctxPolicyEstLoss benchPolicies true p₀ a_played (ℓ a_played) π) ^ 2) ≤
      2 / (1 - γ)) ∧
    w₁ 0 = 2 / 3 ∧ w₁ 1 = 1 ∧ w₁ 2 = 2 / 3 ∧ w₁ 3 = 1 ∧
    ctxExpectedRegret η γ benchPolicies (fun _ => true) (fun _ => ℓ) 2 0 ≤ 55 / 6 := by
  intro w₀ γ η ℓ p₀ w₁
  have hw₀ : ∀ π : Fin 4, 0 < w₀ π := fun _ => zero_lt_one
  have hb := ctxActionDist_bounds benchPolicies true hw₀ (γ := γ) (by norm_num) (by norm_num)
  have hp₀_pos : ∀ a : Fin 2, 0 < p₀ a :=
    ctxActionDist_pos benchPolicies true hw₀ (γ := γ) (by norm_num) (by norm_num)
  have hp₀_val : p₀ 0 = 1 / 2 ∧ p₀ 1 = 1 / 2 := by
    constructor <;>
      (dsimp only [p₀, ctxActionDist, policyActionMass, polDist, normWeights, w₀, γ]
       rw [Fin.sum_univ_four, Fin.sum_univ_four]
       simp only [benchPolicies]
       norm_num)
  have hℓ01 : ∀ a : Fin 2, 0 ≤ ℓ a ∧ ℓ a ≤ 1 := fun a => by
    fin_cases a <;> dsimp [ℓ] <;> norm_num
  have hvar_eq :
      ∑ π : Fin 4,
        polDist w₀ π *
          (∑ a_played : Fin 2,
            p₀ a_played * (ctxPolicyEstLoss benchPolicies true p₀ a_played (ℓ a_played) π) ^ 2) =
      5 / 4 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, polDist, normWeights, ctxPolicyEstLoss, iwLoss,
      benchPolicies, w₀, ℓ, hp₀_val.1, hp₀_val.2]
    rw [Fin.sum_univ_four]
    norm_num
  have hvar_le :
      ∑ π : Fin 4,
        polDist w₀ π *
          (∑ a_played : Fin 2,
            p₀ a_played * (ctxPolicyEstLoss benchPolicies true p₀ a_played (ℓ a_played) π) ^ 2) ≤
      2 / (1 - γ) := by
    have h := ctxPolicyEstLoss_weighted_second_moment_le benchPolicies true hw₀
      (γ := γ) (by norm_num) (by norm_num) hℓ01
    simpa using h
  have hw₁_0 : w₁ 0 = 2 / 3 := by
    dsimp only [w₁, ctxEXP3Step, ctxPolicyEstLoss, iwLoss, benchPolicies, w₀, η, ℓ]
    change 1 / (1 + (1 / 2 : ℚ) * ((1 / 2 : ℚ) / p₀ 0)) = 2 / 3
    rw [hp₀_val.1]; norm_num
  have hw₁_1 : w₁ 1 = 1 := by
    dsimp only [w₁, ctxEXP3Step, ctxPolicyEstLoss, iwLoss, benchPolicies, w₀, η, ℓ]
    have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
    simp [h10]
  have hw₁_2 : w₁ 2 = 2 / 3 := by
    dsimp only [w₁, ctxEXP3Step, ctxPolicyEstLoss, iwLoss, benchPolicies, w₀, η, ℓ]
    change 1 / (1 + (1 / 2 : ℚ) * ((1 / 2 : ℚ) / p₀ 0)) = 2 / 3
    rw [hp₀_val.1]; norm_num
  have hw₁_3 : w₁ 3 = 1 := by
    dsimp only [w₁, ctxEXP3Step, ctxPolicyEstLoss, iwLoss, benchPolicies, w₀, η, ℓ]
    have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
    simp [h10]
  have hreg : ctxExpectedRegret η γ benchPolicies (fun _ => true) (fun _ => ℓ) 2 0 ≤ 55 / 6 := by
    have h := contextualRatEXP3_expected_regret_bound_rat (k := 1) (M := 3)
      (η := η) (γ := γ) (by norm_num) (by norm_num) (by norm_num)
      benchPolicies (fun _ => true) (fun _ a => hℓ01 a) (κ := 2) (by norm_num) 2 0
    have hnum : γ * (2 : ℚ) + ((2 : ℚ) + 1) / η + (η * ((1 + 1 : ℕ) : ℚ) / (1 - γ)) * (2 : ℚ) =
        55 / 6 := by
      dsimp [γ, η]; norm_num
    linarith
  refine ⟨fun a => by simpa using hb.1 a, hb.2.2,
    fun π => ctxPolicyEstLoss_unbiased benchPolicies true (fun a => ne_of_gt (hp₀_pos a)) ℓ π,
    hvar_eq, hvar_le, hw₁_0, hw₁_1, hw₁_2, hw₁_3, hreg⟩

/-- Concrete 2-round **genuinely adaptive adversary** on `Fin 2`:
* Round `0`: arm `0` has loss `1 / 2`, arm `1` has loss `1`.
* Round `1`: depends on `hist 0`! Punishes whichever arm was played in round `0` with loss `1`
  and gives the other arm loss `0`! -/
def benchAdaptLoss : (t : ℕ) → (Fin t → Fin 2) → Fin 2 → ℚ
  | 0, _, a => if a = 0 then 1 / 2 else 1
  | 1, hist, a => if a = hist 0 then 1 else 0
  | _ + 2, _, _ => 0

theorem benchAdaptLoss_bounds (t : ℕ) (hist : Fin t → Fin 2) (a : Fin 2) :
    0 ≤ benchAdaptLoss t hist a ∧ benchAdaptLoss t hist a ≤ 1 := by
  cases t with
  | zero =>
    fin_cases a <;> norm_num [benchAdaptLoss]
  | succ t =>
    cases t with
    | zero =>
      dsimp [benchAdaptLoss]
      split_ifs <;> norm_num
    | succ t =>
      simp [benchAdaptLoss]

/-- **Kernel-Verified Adaptive Martingale-Orthogonality Benchmark
(`bench_adapt_martingale_orthogonality`)**:
Verifies in Lean's kernel for the 2-round genuinely adaptive adversary `benchAdaptLoss`
(with `η = 1 / 2`, `γ = 1 / 4`, comparator `a* = 0`):
1. Genuine adaptivity: `benchAdaptLoss 1 (fun _ => 0) 0 ≠ benchAdaptLoss 1 (fun _ => 1) 0`,
2. Exact path normalization `∑ hist, adaptPathProb ... 2 hist = 1`,
3. Exact martingale zero mean `E[estErr 2 hist] = 0`,
4. Exact martingale-orthogonality `L²` bound `E[estErr 2 hist ^ 2] ≤ (2 / γ) * 2 = 16`, AND
5. Concrete Chebyshev tail bound `P(|estErr 2 hist| ≥ 8) ≤ 1 / 4`! -/
theorem bench_adapt_martingale_orthogonality :
    let γ : ℚ := 1 / 4
    let η : ℚ := 1 / 2
    benchAdaptLoss 1 (fun _ => 0) 0 ≠ benchAdaptLoss 1 (fun _ => 1) 0 ∧
    (∑ hist : Fin 2 → Fin 2, adaptPathProb η γ benchAdaptLoss 2 hist = 1) ∧
    (∑ hist : Fin 2 → Fin 2,
      adaptPathProb η γ benchAdaptLoss 2 hist * estErr η γ benchAdaptLoss 0 2 hist = 0) ∧
    (∑ hist : Fin 2 → Fin 2,
      adaptPathProb η γ benchAdaptLoss 2 hist * (estErr η γ benchAdaptLoss 0 2 hist) ^ 2 ≤
      (2 / γ) * 2) ∧
    (∑ hist ∈ Finset.univ.filter
        (fun hist : Fin 2 → Fin 2 => (8 : ℚ) ≤ |estErr η γ benchAdaptLoss 0 2 hist|),
      adaptPathProb η γ benchAdaptLoss 2 hist ≤ 1 / 4) := by
  intro γ η
  have hadapt : benchAdaptLoss 1 (fun _ => 0) 0 ≠ benchAdaptLoss 1 (fun _ => 1) 0 := by
    have h01 : ((0 : Fin 2) ≠ (1 : Fin 2)) := by decide
    simp [benchAdaptLoss, h01]
  have hsum1 := adaptPathProb_sum_one (k := 1) (η := η) (γ := γ)
    (by norm_num) (by norm_num) (by norm_num) benchAdaptLoss_bounds 2
  have hmean := adapt_estErr_mean_zero (k := 1) (η := η) (γ := γ)
    (by norm_num) (by norm_num) (by norm_num) benchAdaptLoss_bounds 0 2
  have hvar :
      ∑ hist : Fin 2 → Fin 2,
        adaptPathProb η γ benchAdaptLoss 2 hist * (estErr η γ benchAdaptLoss 0 2 hist) ^ 2 ≤
      (2 / γ) * 2 := by
    have h := adapt_estErr_second_moment_le (k := 1) (η := η) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num) benchAdaptLoss_bounds 0 2
    simpa using h
  have hcheb :
      ∑ hist ∈ Finset.univ.filter
          (fun hist : Fin 2 → Fin 2 => (8 : ℚ) ≤ |estErr η γ benchAdaptLoss 0 2 hist|),
        adaptPathProb η γ benchAdaptLoss 2 hist ≤ 1 / 4 := by
    have h := adapt_estErr_chebyshev_rat (k := 1) (η := η) (γ := γ)
      (by norm_num) (by norm_num) (by norm_num) benchAdaptLoss_bounds 0 2 (lam := 8) (by norm_num)
    have hnum : (((1 + 1 : ℕ) : ℚ) * (2 : ℚ)) / (γ * (8 : ℚ) ^ 2) = 1 / 4 := by
      dsimp [γ]; norm_num
    linarith
  exact ⟨hadapt, hsum1, hmean, hvar, hcheb⟩

end Benchmarks

end Rati.LogicalInduction.ContextualBanditLI
