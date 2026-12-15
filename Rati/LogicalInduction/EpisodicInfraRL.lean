/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.FinExtrema
import Rati.Cartesian.InfraBayesian
import Rati.LogicalInduction.InfraPOMDPLearning
import Rati.LogicalInduction.InfraRLRegret
import Rati.LogicalInduction.ContextualBanditLI

/-!
# Episodic Stochastic `Infra-UCB`, `ℚ`-Exact Multi-Step Simulation, & Multi-Step Safe Knightian RL

This module develops a **100% `ℝ`-free, `log`-free, `exp`-free, `Real.sqrt`-free** theory of
finite-horizon episodic stochastic Knightian / Infra-Bayesian reinforcement learning purely over
`ℚ`, uniting four pillars:

## Architecture & Main Results

1. **§1 Finite-Horizon Episodic Knightian MDPs & the `ℚ`-Exact Multi-Step Simulation Lemma**:
   * `EpiMDP S A`: finite-state episodic stochastic MDP with valid probability transition kernels
     (`0 ≤ trans s a s'`, `∑ s', trans s a s' = 1`) and bounded stage rewards in `[rewLo, rewHi]`.
   * `EpiPolicy H S A := Fin H → S → A`, exact backward Bellman evaluation `epiVal M π h s`,
     optimal Bellman value `epiOptVal M h s`, and greedy Bellman-optimal policy `epiOptPolicy`,
     proving `epiVal_bounds`, `epiOptVal_ge_epiVal`, and `epiVal_epiOptPolicy_eq`.
   * Exact state visitation distribution `stateDist`, state-action occupancy `occProb`, and
     cumulative episode occupancy `totalOcc`, yielding the exact telescoping identity
     **`episodic_performance_diff_rat`**.
   * **`episodic_simulation_occupancy_rat`**: trajectory/occupancy-weighted multi-step simulation
     bound weighting each `(s, a)`'s reward error and `L₁` transition error by `occProb` /
     `totalOcc`.
   * **`episodic_simulation_lemma_rat`**: uniform multi-step simulation lemma over `ℚ`:
     `|epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤ H * ε_R + (H * (H - 1) / 2) * (rewHi - rewLo) * ε_P`
     (via the sharp midpoint-shifted `/ 4` bound).

2. **§2 Stochastic Confidence-Set `Infra-UCB` & High-Probability Episodic Regret over `ℚ`**:
   * Optimistic (`epiUcbVal`, `epiInfraUCBPolicy`) and pessimistic (`epiPessVal`) episodic
     evaluation across a finite Knightian model confidence set `ConfSet t : Finset Θ`.
   * **`epiInfraUCB_optimistic`**: optimism under retention (`θ* ∈ ConfSet t`), bounding
     episode-`t` regret by the credal model diameter `epiUcbVal - epiPessVal` at `π_t`.
   * Finite-sample i.i.d. `L²` concentration over `ℚ`:
     - **`empMean_l2_chebyshev_rat`**: `P(|p̂_N - p| ≥ ε) ≤ 1 / (4 * N * ε ^ 2)` for `[0, 1]`
       outcomes;
     - **`empTrans_l1_chebyshev_rat`**: `E[∑_{s'} (p̂_N s' - p s') ^ 2] ≤ 1 / N` and
       `P(∑_{s'} |p̂_N s' - p s'| ≥ ε) ≤ |S| / (N * ε ^ 2)`;
     - **`trueModel_in_confSet_high_prob_rat`**: explicit rational confidence radii `transConfRad`
       retaining the true MDP `θ*` with probability `≥ 1 - δ` via a dependent product union bound.
   * **`harmonic_ratCeilSqrt_sum_le`** (`∑_{k < M} 1 / ratCeilSqrt (k + 1) ≤ 2 * Nat.sqrt M`) and
     **`base4_elliptical_sum_sq_le_rat`** (fractional base-4 elliptical potential lemma over `ℚ`).
   * **`episodic_infraUCB_regret_rat`**: sublinear cumulative episodic regret
     `O(H ^ 2 * (rewHi - rewLo) * |S| * √(|A| * T / δ₀))` in exact squared `ℚ` form, explicit
     `ratCeilSqrt` linear form, and explicit finite-`T` vanishing average regret!

3. **§3 Multi-Step Risk-Budgeted Safe Exploration & `infraUpdate` Safety Monotonicity**:
   * `safeEpisodicExplore`: plays `epiInfraUCBPolicy` whenever remaining risk budget `R_t` covers
     its worst-case pessimistic shortfall `max 0 (v_safe - epiPessVal ConfSet_t π_ucb)`, else
     falls back to safe baseline `π_safe`.
   * **`safeEpisodicExplore_safety_floor_rat`**: hard safety floor
     `(T : ℚ) * v_safe - R₀ ≤ ∑_{t < T} epiVal (M θ*) π_t H s₀` whenever `θ* ∈ ConfSet_t`.
   * **`safeEpisodicExplore_unlocks_optimal_rat`**: whenever `R₀` covers total pessimistic
     exploration debit (in particular, whenever `R₀` covers total credal diameter),
     `safeEpisodicExplore` coincides identically with `epiInfraUCBPolicy` and inherits its
     sublinear regret while preserving the hard safety floor.
   * **`infraUpdate_monotone_safety_floor`**: bridges directly to `InfraPOMDPLearning`
     (`coupled_infraUpdate_chain_exact`) and `InfraDist.infraUpdate`, proving that sequential
     conditioning monotonically shrinks the surviving Knightian hypothesis set and monotonically
     raises `epiPessVal` for EVERY policy `π`.

4. **§4 Kernel-Verified Concrete Rational Benchmark (`bench_episodic_stochastic_infraUCB`)**:
   * Concrete 2-step stochastic Knightian MDP (`H = 2`, `S = Bool`, `A = Bool`, `Θ = Bool`: Safe
     corridor vs. Unknown noisy door with transition `p ∈ {1/4, 3/4}`), kernel-verifying exact
     values, `episodic_simulation_lemma_rat`, `epiInfraUCB_optimistic`,
     `infraUpdate_monotone_safety_floor`, and `safeEpisodicExplore` safety floor + optimal unlock.
-/

namespace Rati.LogicalInduction.EpisodicInfraRL

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction
  Rati.LogicalInduction.InfraPOMDPLearning Rati.LogicalInduction.InfraRLRegret
  Rati.LogicalInduction.ContextualBanditLI

/-! ## §1 Finite-Horizon Episodic Knightian MDPs & the `ℚ`-Exact Multi-Step Simulation Lemma -/

section EpisodicMDP

/-- A finite-horizon episodic stochastic Markov Decision Process (`EpiMDP`) purely over `ℚ`:
* Valid transition probability rows `trans s a : S → ℚ` (`≥ 0`, summing to `1`).
* Bounded stage rewards `rew s a ∈ [rewLo, rewHi]`. -/
structure EpiMDP (S A : Type) [Fintype S] where
  /-- Stochastic transition kernel `trans s a s' = P(s' | s, a)`. -/
  trans : S → A → S → ℚ
  /-- Transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  /-- Each transition row sums to `1`. -/
  trans_sum_one : ∀ s a, ∑ s' : S, trans s a s' = 1
  /-- Deterministic expected stage reward `rew s a`. -/
  rew : S → A → ℚ
  /-- Uniform lower bound on stage rewards. -/
  rewLo : ℚ
  /-- Uniform upper bound on stage rewards. -/
  rewHi : ℚ
  /-- Stage rewards lie in `[rewLo, rewHi]`. -/
  rew_bounds : ∀ s a, rewLo ≤ rew s a ∧ rew s a ≤ rewHi

/-- Non-stationary horizon-`H` deterministic episodic policy `Fin H → S → A`. -/
abbrev EpiPolicy (H : ℕ) (S A : Type) := Fin H → S → A

variable {S A : Type} [Fintype S]

theorem EpiMDP.rewLo_le_rewHi [Nonempty S] [Nonempty A] (M : EpiMDP S A) :
    M.rewLo ≤ M.rewHi := by
  let s₀ : S := Classical.arbitrary S
  let a₀ : A := Classical.arbitrary A
  exact le_trans (M.rew_bounds s₀ a₀).1 (M.rew_bounds s₀ a₀).2

/-- Exact backward Bellman evaluation `epiVal M π h s` of policy `π : EpiPolicy H S A` with `h`
steps remaining (`h ≤ H`, starting at chronological step `H - h`) from state `s`. -/
def epiVal (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) : ℕ → S → ℚ
  | 0, _ => 0
  | h + 1, s =>
    if hk : H - (h + 1) < H then
      let a := π ⟨H - (h + 1), hk⟩ s
      M.rew s a + ∑ s' : S, M.trans s a s' * epiVal M π h s'
    else 0

theorem epiVal_zero (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s : S) :
    epiVal M π 0 s = 0 :=
  rfl

theorem epiVal_succ (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) {h : ℕ}
    (hh : h + 1 ≤ H) (s : S) :
    epiVal M π (h + 1) s =
      M.rew s (π ⟨H - (h + 1), by omega⟩ s) +
        ∑ s' : S, M.trans s (π ⟨H - (h + 1), by omega⟩ s) s' * epiVal M π h s' := by
  have hk : H - (h + 1) < H := by omega
  rw [epiVal]
  simp only [hk, ↓reduceDIte]

/-- **Boundedness of `epiVal`**: for every `h ≤ H` and state `s`,
`h * M.rewLo ≤ epiVal M π h s ≤ h * M.rewHi`. -/
theorem epiVal_bounds (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) :
    ∀ {h : ℕ}, h ≤ H → ∀ s : S,
      (h : ℚ) * M.rewLo ≤ epiVal M π h s ∧ epiVal M π h s ≤ (h : ℚ) * M.rewHi
  | 0, _, s => by simp [epiVal_zero]
  | h + 1, hh, s => by
    rw [epiVal_succ M π hh s]
    set a := π ⟨H - (h + 1), by omega⟩ s
    have hrew := M.rew_bounds s a
    have ih := fun s' => epiVal_bounds M π (Nat.le_of_succ_le hh) s'
    have hlo : (h : ℚ) * M.rewLo ≤ ∑ s' : S, M.trans s a s' * epiVal M π h s' := by
      calc (h : ℚ) * M.rewLo
          = (∑ s' : S, M.trans s a s') * ((h : ℚ) * M.rewLo) := by
              rw [M.trans_sum_one s a, one_mul]
        _ = ∑ s' : S, M.trans s a s' * ((h : ℚ) * M.rewLo) := by rw [Finset.sum_mul]
        _ ≤ ∑ s' : S, M.trans s a s' * epiVal M π h s' :=
              Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (ih s').1 (M.trans_nonneg s a s')
    have hhi : ∑ s' : S, M.trans s a s' * epiVal M π h s' ≤ (h : ℚ) * M.rewHi := by
      calc ∑ s' : S, M.trans s a s' * epiVal M π h s'
          ≤ ∑ s' : S, M.trans s a s' * ((h : ℚ) * M.rewHi) :=
              Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (ih s').2 (M.trans_nonneg s a s')
        _ = (∑ s' : S, M.trans s a s') * ((h : ℚ) * M.rewHi) := by rw [← Finset.sum_mul]
        _ = (h : ℚ) * M.rewHi := by rw [M.trans_sum_one s a, one_mul]
    push_cast
    constructor <;> linarith

/-- Optimal `h`-step-to-go Bellman value function `epiOptVal M h s`. -/
def epiOptVal [Fintype A] [Nonempty A] (M : EpiMDP S A) : ℕ → S → ℚ
  | 0, _ => 0
  | h + 1, s =>
    finMax (fun a : A => M.rew s a + ∑ s' : S, M.trans s a s' * epiOptVal M h s')

/-- **Bellman Optimality Upper Bound (`epiOptVal_ge_epiVal`)**:
for EVERY policy `π : EpiPolicy H S A`, EVERY `h ≤ H`, and EVERY state `s`,
`epiVal M π h s ≤ epiOptVal M h s`. -/
theorem epiOptVal_ge_epiVal [Fintype A] [Nonempty A] (M : EpiMDP S A) {H : ℕ}
    (π : EpiPolicy H S A) :
    ∀ {h : ℕ}, h ≤ H → ∀ s : S, epiVal M π h s ≤ epiOptVal M h s
  | 0, _, _ => le_rfl
  | h + 1, hh, s => by
    rw [epiVal_succ M π hh s]
    unfold epiOptVal
    set a := π ⟨H - (h + 1), by omega⟩ s
    have hstep :
        M.rew s a + ∑ s' : S, M.trans s a s' * epiVal M π h s' ≤
          M.rew s a + ∑ s' : S, M.trans s a s' * epiOptVal M h s' := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun s' _ => ?_)
      exact mul_le_mul_of_nonneg_left
        (epiOptVal_ge_epiVal M π (Nat.le_of_succ_le hh) s') (M.trans_nonneg s a s')
    exact le_trans hstep
      (le_finMax (fun a' : A => M.rew s a' + ∑ s' : S, M.trans s a' s' * epiOptVal M h s') a)

/-- Greedy Bellman-optimal horizon-`H` policy `epiOptPolicy M H : EpiPolicy H S A`. -/
noncomputable def epiOptPolicy [Fintype A] [Nonempty A] (M : EpiMDP S A) (H : ℕ) :
    EpiPolicy H S A :=
  fun i s =>
    Classical.choose (finMax_exists
      (fun a : A => M.rew s a + ∑ s' : S, M.trans s a s' * epiOptVal M (H - 1 - i.val) s'))

/-- **Bellman Optimality Achievability (`epiVal_epiOptPolicy_eq`)**:
`epiOptPolicy M H` achieves `epiOptVal M h s` identically for every `h ≤ H` and every `s : S`! -/
theorem epiVal_epiOptPolicy_eq [Fintype A] [Nonempty A] (M : EpiMDP S A) (H : ℕ) :
    ∀ {h : ℕ}, h ≤ H → ∀ s : S, epiVal M (epiOptPolicy M H) h s = epiOptVal M h s
  | 0, _, _ => rfl
  | h + 1, hh, s => by
    rw [epiVal_succ M (epiOptPolicy M H) hh s]
    have hih : ∀ s', epiVal M (epiOptPolicy M H) h s' = epiOptVal M h s' :=
      epiVal_epiOptPolicy_eq M H (Nat.le_of_succ_le hh)
    simp_rw [hih]
    have hrem : H - 1 - (H - (h + 1)) = h := by omega
    let f : A → ℚ := fun a =>
      M.rew s a + ∑ s' : S, M.trans s a s' * epiOptVal M (H - 1 - (H - (h + 1))) s'
    let g : A → ℚ := fun a => M.rew s a + ∑ s' : S, M.trans s a s' * epiOptVal M h s'
    have hfg : f = g := by
      funext a
      dsimp only [f, g]
      congr 1
      refine Finset.sum_congr rfl fun s' _ => by rw [hrem]
    have hspec : finMax f = f (epiOptPolicy M H ⟨H - (h + 1), by omega⟩ s) :=
      Classical.choose_spec (finMax_exists f)
    change g (epiOptPolicy M H ⟨H - (h + 1), by omega⟩ s) = finMax g
    rw [← hfg]
    exact hspec.symm

theorem epiOptVal_bounds [Fintype A] [Nonempty A] (M : EpiMDP S A) (h : ℕ) (s : S) :
    (h : ℚ) * M.rewLo ≤ epiOptVal M h s ∧ epiOptVal M h s ≤ (h : ℚ) * M.rewHi := by
  rw [← epiVal_epiOptPolicy_eq M h le_rfl s]
  exact epiVal_bounds M (epiOptPolicy M h) le_rfl s

/-! ### Exact State Visitation Distribution & Occupancy Measures -/

/-- Exact state visitation probability distribution `stateDist M π s₀ t s = P_{M, π}(S_t = s)`
starting from `s₀`. -/
def stateDist [DecidableEq S] (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s₀ : S) :
    ℕ → S → ℚ
  | 0, s => if s = s₀ then 1 else 0
  | t + 1, s' =>
    if ht : t < H then
      ∑ s : S, stateDist M π s₀ t s * M.trans s (π ⟨t, ht⟩ s) s'
    else 0

theorem stateDist_nonneg [DecidableEq S] (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s₀ : S) :
    ∀ t s, 0 ≤ stateDist M π s₀ t s
  | 0, s => by unfold stateDist; split_ifs <;> norm_num
  | t + 1, s' => by
    unfold stateDist
    split_ifs with ht
    · exact Finset.sum_nonneg fun s _ =>
        mul_nonneg (stateDist_nonneg M π s₀ t s) (M.trans_nonneg s (π ⟨t, ht⟩ s) s')
    · exact le_rfl

theorem stateDist_succ [DecidableEq S] (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s₀ : S)
    {t : ℕ} (ht : t < H) (s' : S) :
    stateDist M π s₀ (t + 1) s' =
      ∑ s : S, stateDist M π s₀ t s * M.trans s (π ⟨t, ht⟩ s) s' := by
  rw [stateDist]
  simp only [ht, ↓reduceDIte]

theorem stateDist_sum_one [DecidableEq S] (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s₀ : S) :
    ∀ {t : ℕ}, t ≤ H → ∑ s : S, stateDist M π s₀ t s = 1
  | 0, _ => by
    unfold stateDist
    simp
  | t + 1, ht => by
    have hlt : t < H := by omega
    simp_rw [stateDist_succ M π s₀ hlt]
    rw [Finset.sum_comm]
    calc ∑ s : S, ∑ s' : S, stateDist M π s₀ t s * M.trans s (π ⟨t, hlt⟩ s) s'
        = ∑ s : S, stateDist M π s₀ t s * ∑ s' : S, M.trans s (π ⟨t, hlt⟩ s) s' := by
            refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
      _ = ∑ s : S, stateDist M π s₀ t s := by
            refine Finset.sum_congr rfl fun s _ => by rw [M.trans_sum_one, mul_one]
      _ = 1 := stateDist_sum_one M π s₀ (Nat.le_of_succ_le ht)

/-- Exact step-`t` state-action visitation probability
`occProb M π s₀ t s a = P_{M, π}(S_t = s, A_t = a)`. -/
def occProb [DecidableEq S] [DecidableEq A] (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A)
    (s₀ : S) (t : ℕ) (s : S) (a : A) : ℚ :=
  if ht : t < H then
    if π ⟨t, ht⟩ s = a then stateDist M π s₀ t s else 0
  else 0

theorem occProb_nonneg [DecidableEq S] [DecidableEq A] (M : EpiMDP S A) {H : ℕ}
    (π : EpiPolicy H S A) (s₀ : S) (t : ℕ) (s : S) (a : A) :
    0 ≤ occProb M π s₀ t s a := by
  unfold occProb
  split_ifs
  · exact stateDist_nonneg M π s₀ t s
  · exact le_rfl
  · exact le_rfl

theorem sum_occProb_mul [Fintype A] [DecidableEq S] [DecidableEq A] (M : EpiMDP S A) {H : ℕ}
    (π : EpiPolicy H S A) (s₀ : S) {t : ℕ} (ht : t < H) (s : S) (f : A → ℚ) :
    ∑ a : A, occProb M π s₀ t s a * f a = stateDist M π s₀ t s * f (π ⟨t, ht⟩ s) := by
  unfold occProb
  simp only [ht, ↓reduceDIte]
  have hrew : ∀ a : A, (if π ⟨t, ht⟩ s = a then stateDist M π s₀ t s else 0) * f a =
      if π ⟨t, ht⟩ s = a then stateDist M π s₀ t s * f a else 0 := fun a => by
    split_ifs <;> simp
  simp_rw [hrew]
  rw [Finset.sum_ite_eq Finset.univ (π ⟨t, ht⟩ s)]
  simp

theorem occProb_sum_eq_one [Fintype A] [DecidableEq S] [DecidableEq A] (M : EpiMDP S A) {H : ℕ}
    (π : EpiPolicy H S A) (s₀ : S) {t : ℕ} (ht : t < H) :
    ∑ s : S, ∑ a : A, occProb M π s₀ t s a = 1 := by
  have h1 : ∀ s : S, ∑ a : A, occProb M π s₀ t s a = stateDist M π s₀ t s := fun s => by
    simpa using sum_occProb_mul M π s₀ ht s (fun _ => 1)
  simp_rw [h1]
  exact stateDist_sum_one M π s₀ ht.le

/-- Total expected state-action visitation count
`totalOcc M π s₀ s a = ∑_{t < H} occProb M π s₀ t s a` across an entire `H`-step episode. -/
def totalOcc [DecidableEq S] [DecidableEq A] (M : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A)
    (s₀ : S) (s : S) (a : A) : ℚ :=
  ∑ t ∈ Finset.range H, occProb M π s₀ t s a

theorem totalOcc_nonneg [DecidableEq S] [DecidableEq A] (M : EpiMDP S A) {H : ℕ}
    (π : EpiPolicy H S A) (s₀ : S) (s : S) (a : A) :
    0 ≤ totalOcc M π s₀ s a :=
  Finset.sum_nonneg fun t _ => occProb_nonneg M π s₀ t s a

theorem totalOcc_sum_eq_horizon [Fintype A] [DecidableEq S] [DecidableEq A] (M : EpiMDP S A)
    {H : ℕ} (π : EpiPolicy H S A) (s₀ : S) :
    ∑ s : S, ∑ a : A, totalOcc M π s₀ s a = (H : ℚ) := by
  unfold totalOcc
  calc ∑ s : S, ∑ a : A, ∑ t ∈ Finset.range H, occProb M π s₀ t s a
      = ∑ s : S, ∑ t ∈ Finset.range H, ∑ a : A, occProb M π s₀ t s a := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M π s₀ t s a := Finset.sum_comm
    _ = ∑ _t ∈ Finset.range H, (1 : ℚ) :=
          Finset.sum_congr rfl fun t ht => occProb_sum_eq_one M π s₀ (Finset.mem_range.mp ht)
    _ = (H : ℚ) := by simp

theorem totalOcc_le_horizon [DecidableEq S] [DecidableEq A] (M : EpiMDP S A)
    {H : ℕ} (π : EpiPolicy H S A) (s₀ : S) (s : S) (a : A) :
    totalOcc M π s₀ s a ≤ (H : ℚ) := by
  unfold totalOcc
  calc ∑ t ∈ Finset.range H, occProb M π s₀ t s a
      ≤ ∑ _t ∈ Finset.range H, (1 : ℚ) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htH : t < H := Finset.mem_range.mp ht
        have hle_dist : occProb M π s₀ t s a ≤ stateDist M π s₀ t s := by
          unfold occProb
          simp only [htH, ↓reduceDIte]
          split_ifs
          · exact le_rfl
          · exact stateDist_nonneg M π s₀ t s
        have hdist_le1 : stateDist M π s₀ t s ≤ 1 := by
          calc stateDist M π s₀ t s
              ≤ ∑ s' : S, stateDist M π s₀ t s' :=
                Finset.single_le_sum (fun s' _ => stateDist_nonneg M π s₀ t s') (Finset.mem_univ s)
            _ = 1 := stateDist_sum_one M π s₀ htH.le
        exact le_trans hle_dist hdist_le1
    _ = (H : ℚ) := by simp

/-! ### Exact Performance Difference Identity & `ℚ`-Exact Multi-Step Simulation Lemma -/

/-- **Midpoint-Shifted Probability-Difference Contraction over `ℚ`**:
For any two probability rows `p, q : S → ℚ` (`∑ p = 1`, `∑ q = 1`) and any bounded value function
`lo ≤ V s' ≤ hi`:
`|∑ s', (p s' - q s') * V s'| ≤ ((hi - lo) / 2) * ∑ s', |p s' - q s'|`! -/
theorem abs_sum_sub_prob_mul_le {p q V : S → ℚ} {lo hi : ℚ}
    (hp : ∑ s' : S, p s' = 1) (hq : ∑ s' : S, q s' = 1)
    (hV : ∀ s' : S, lo ≤ V s' ∧ V s' ≤ hi) :
    |∑ s' : S, (p s' - q s') * V s'| ≤ ((hi - lo) / 2) * ∑ s' : S, |p s' - q s'| := by
  set mid : ℚ := (lo + hi) / 2
  have hshift :
      ∑ s' : S, (p s' - q s') * V s' = ∑ s' : S, (p s' - q s') * (V s' - mid) := by
    have hzero : ∑ s' : S, (p s' - q s') * mid = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp, hq, sub_self, zero_mul]
    calc ∑ s' : S, (p s' - q s') * V s'
        = (∑ s' : S, (p s' - q s') * V s') - (∑ s' : S, (p s' - q s') * mid) := by
            rw [hzero, sub_zero]
      _ = ∑ s' : S, (p s' - q s') * (V s' - mid) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s' _ => by ring
  rw [hshift, Finset.mul_sum]
  calc |∑ s' : S, (p s' - q s') * (V s' - mid)|
      ≤ ∑ s' : S, |(p s' - q s') * (V s' - mid)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, |p s' - q s'| * |V s' - mid| := by
          refine Finset.sum_congr rfl fun s' _ => abs_mul _ _
    _ ≤ ∑ s' : S, ((hi - lo) / 2) * |p s' - q s'| := by
          refine Finset.sum_le_sum fun s' _ => ?_
          have hmid : |V s' - mid| ≤ (hi - lo) / 2 := by
            rw [abs_le]
            dsimp only [mid]
            constructor <;> linarith [(hV s').1, (hV s').2]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hmid (abs_nonneg _)

/-- **Exact Episodic Performance Difference Identity (`episodic_performance_diff_rat`)**:
For ANY two `EpiMDP`s `M₁, M₂`, ANY horizon-`H` policy `π`, and ANY starting state `s₀`:
`epiVal M₁ π H s₀ - epiVal M₂ π H s₀` equals the exact `M₁`-occupancy-weighted sum of single-step
reward and transition Bellman discrepancies against `M₂`! -/
theorem episodic_performance_diff_rat [Fintype A] [DecidableEq S] [DecidableEq A]
    (M₁ M₂ : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s₀ : S) :
    epiVal M₁ π H s₀ - epiVal M₂ π H s₀ =
      ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
        ((M₁.rew s a - M₂.rew s a) +
          ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s') := by
  let Δ : ℕ → ℚ := fun t =>
    ∑ s : S, stateDist M₁ π s₀ t s * (epiVal M₁ π (H - t) s - epiVal M₂ π (H - t) s)
  have hΔ0 : Δ 0 = epiVal M₁ π H s₀ - epiVal M₂ π H s₀ := by
    dsimp only [Δ]
    simp only [Nat.sub_zero, stateDist]
    have hrew : ∀ s : S,
        (if s = s₀ then (1 : ℚ) else 0) * (epiVal M₁ π H s - epiVal M₂ π H s) =
          if s = s₀ then epiVal M₁ π H s - epiVal M₂ π H s else 0 := fun s => by
      split_ifs <;> simp
    simp_rw [hrew]
    rw [Finset.sum_ite_eq' Finset.univ s₀]
    simp
  have hΔH : Δ H = 0 := by
    dsimp only [Δ]
    simp [epiVal_zero]
  have hstep : ∀ t : ℕ, t < H →
      Δ t - Δ (t + 1) =
        ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
          ((M₁.rew s a - M₂.rew s a) +
            ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s') := by
    intro t ht
    have hrem : H - t = (H - 1 - t) + 1 := by omega
    have hrem_le : (H - 1 - t) + 1 ≤ H := by omega
    have hidx : H - ((H - 1 - t) + 1) = t := by omega
    have hrem_next : H - (t + 1) = H - 1 - t := by omega
    have hval_diff : ∀ s : S,
        epiVal M₁ π (H - t) s - epiVal M₂ π (H - t) s =
          ((M₁.rew s (π ⟨t, ht⟩ s) - M₂.rew s (π ⟨t, ht⟩ s)) +
            ∑ s' : S, (M₁.trans s (π ⟨t, ht⟩ s) s' - M₂.trans s (π ⟨t, ht⟩ s) s') *
              epiVal M₂ π (H - 1 - t) s') +
          ∑ s' : S, M₁.trans s (π ⟨t, ht⟩ s) s' *
            (epiVal M₁ π (H - 1 - t) s' - epiVal M₂ π (H - 1 - t) s') := by
      intro s
      rw [hrem, epiVal_succ M₁ π hrem_le s, epiVal_succ M₂ π hrem_le s]
      have hfin : (⟨H - ((H - 1 - t) + 1), by omega⟩ : Fin H) = ⟨t, ht⟩ := Fin.ext hidx
      rw [hfin]
      set a := π ⟨t, ht⟩ s
      have hsplit_sum :
          (∑ s' : S, M₁.trans s a s' * epiVal M₁ π (H - 1 - t) s') -
            (∑ s' : S, M₂.trans s a s' * epiVal M₂ π (H - 1 - t) s') =
          (∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s') +
            (∑ s' : S, M₁.trans s a s' *
              (epiVal M₁ π (H - 1 - t) s' - epiVal M₂ π (H - 1 - t) s')) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s' _ => by ring
      linarith
    have hΔt_eq :
        Δ t =
          (∑ s : S, stateDist M₁ π s₀ t s *
            ((M₁.rew s (π ⟨t, ht⟩ s) - M₂.rew s (π ⟨t, ht⟩ s)) +
              ∑ s' : S, (M₁.trans s (π ⟨t, ht⟩ s) s' - M₂.trans s (π ⟨t, ht⟩ s) s') *
                epiVal M₂ π (H - 1 - t) s')) +
          Δ (t + 1) := by
      dsimp only [Δ]
      simp_rw [hval_diff, mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      simp_rw [hrem_next, stateDist_succ M₁ π s₀ ht, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => by ring
    have hocc :
        ∑ s : S, stateDist M₁ π s₀ t s *
          ((M₁.rew s (π ⟨t, ht⟩ s) - M₂.rew s (π ⟨t, ht⟩ s)) +
            ∑ s' : S, (M₁.trans s (π ⟨t, ht⟩ s) s' - M₂.trans s (π ⟨t, ht⟩ s) s') *
              epiVal M₂ π (H - 1 - t) s') =
        ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
          ((M₁.rew s a - M₂.rew s a) +
            ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s') := by
      refine Finset.sum_congr rfl fun s _ => ?_
      exact (sum_occProb_mul M₁ π s₀ ht s (fun a =>
        (M₁.rew s a - M₂.rew s a) +
          ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s')).symm
    linarith
  have htele : ∀ n : ℕ, n ≤ H →
      Δ 0 - Δ n =
        ∑ t ∈ Finset.range n, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
          ((M₁.rew s a - M₂.rew s a) +
            ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s') := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hn), ← hstep n (by omega)]
      ring
  have hfinal := htele H le_rfl
  rw [hΔ0, hΔH, sub_zero] at hfinal
  exact hfinal

/-- **Occupancy-Weighted Multi-Step Simulation Lemma (`episodic_simulation_occupancy_rat`)**:
For ANY two `EpiMDP`s `M₁, M₂`, ANY policy `π : EpiPolicy H S A`, and ANY starting state `s₀`:
1. Step-indexed sharp bound weighting each `(t, s, a)` by `occProb M₁ π s₀ t s a` and remaining
   value half-span `((H - 1 - t) * (M₂.rewHi - M₂.rewLo)) / 2`;
2. `totalOcc`-weighted bound summing over `(s, a)` with factor `(H / 2) * (M₂.rewHi - M₂.rewLo)`. -/
theorem episodic_simulation_occupancy_rat [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M₁ M₂ : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s₀ : S) :
    |epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤
      ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
        (|M₁.rew s a - M₂.rew s a| +
          (((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
            ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) ∧
    |epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤
      ∑ s : S, ∑ a : A, totalOcc M₁ π s₀ s a *
        (|M₁.rew s a - M₂.rew s a| +
          ((H : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
            ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) := by
  have hspan_nn : 0 ≤ M₂.rewHi - M₂.rewLo := sub_nonneg.mpr M₂.rewLo_le_rewHi
  have h1 :
      |epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤
        ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
          (|M₁.rew s a - M₂.rew s a| +
            (((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
              ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) := by
    rw [episodic_performance_diff_rat M₁ M₂ π s₀]
    calc |∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
            ((M₁.rew s a - M₂.rew s a) +
              ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s')|
        ≤ ∑ t ∈ Finset.range H,
            |∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
              ((M₁.rew s a - M₂.rew s a) +
                ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range H, ∑ s : S,
            |∑ a : A, occProb M₁ π s₀ t s a *
              ((M₁.rew s a - M₂.rew s a) +
                ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s')| :=
          Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A,
            |occProb M₁ π s₀ t s a *
              ((M₁.rew s a - M₂.rew s a) +
                ∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s')| :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
            (|M₁.rew s a - M₂.rew s a| +
              (((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
                ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) := by
          refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun s _ =>
            Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (occProb_nonneg M₁ π s₀ t s a)]
          refine mul_le_mul_of_nonneg_left ?_ (occProb_nonneg M₁ π s₀ t s a)
          have htri := abs_add_le (M₁.rew s a - M₂.rew s a)
            (∑ s' : S, (M₁.trans s a s' - M₂.trans s a s') * epiVal M₂ π (H - 1 - t) s')
          have htrans := abs_sum_sub_prob_mul_le (M₁.trans_sum_one s a) (M₂.trans_sum_one s a)
            (epiVal_bounds M₂ π (h := H - 1 - t) (by have := Finset.mem_range.mp ht; omega))
          have hring :
              (((H - 1 - t : ℕ) : ℚ) * M₂.rewHi - ((H - 1 - t : ℕ) : ℚ) * M₂.rewLo) / 2 =
                ((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2 := by ring
          rw [hring] at htrans
          linarith
  refine ⟨h1, le_trans h1 ?_⟩
  have hstep_le :
      ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
        (|M₁.rew s a - M₂.rew s a| +
          (((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
            ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) ≤
      ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
        (|M₁.rew s a - M₂.rew s a| +
          ((H : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
            ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) := by
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum fun a _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (occProb_nonneg M₁ π s₀ t s a)
    have ht_le : ((H - 1 - t : ℕ) : ℚ) ≤ (H : ℚ) := by
      exact_mod_cast (by omega : H - 1 - t ≤ H)
    have hl1_nn : 0 ≤ ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'| :=
      Finset.sum_nonneg fun s' _ => abs_nonneg _
    have hcoef :
        ((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2 ≤
          (H : ℚ) * (M₂.rewHi - M₂.rewLo) / 2 := by
      have := mul_le_mul_of_nonneg_right ht_le hspan_nn
      linarith
    linarith [mul_le_mul_of_nonneg_right hcoef hl1_nn]
  have hswap :
      ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
        (|M₁.rew s a - M₂.rew s a| +
          ((H : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
            ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) =
      ∑ s : S, ∑ a : A, totalOcc M₁ π s₀ s a *
        (|M₁.rew s a - M₂.rew s a| +
          ((H : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
            ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold totalOcc
    rw [Finset.sum_mul]
  linarith

/-- Triangular sum helper over `ℚ`:
`∑ t ∈ Finset.range H, ((H - 1 - t : ℕ) : ℚ) = H * (H - 1) / 2`. -/
private theorem sum_rev_range_eq (H : ℕ) :
    ∑ t ∈ Finset.range H, ((H - 1 - t : ℕ) : ℚ) = (H : ℚ) * ((H : ℚ) - 1) / 2 := by
  have hsum_id : ∀ n : ℕ, ∑ k ∈ Finset.range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [← hsum_id H]
  refine Finset.sum_bij (fun t _ => H - 1 - t) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_range] at ht ⊢
    omega
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_range] at ht₁ ht₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨H - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- **FLAGSHIP `ℚ`-EXACT MULTI-STEP SIMULATION LEMMA (`episodic_simulation_lemma_rat`)**:
For ANY two `EpiMDP`s `M₁, M₂` with reward span bounded by `rewHi - rewLo`, if
`∀ s a, |M₁.rew s a - M₂.rew s a| ≤ ε_R` and
`∀ s a, ∑ s', |M₁.trans s a s' - M₂.trans s a s'| ≤ ε_P`,
then for EVERY horizon-`H` policy `π` and EVERY starting state `s₀`:
1. Sharp midpoint bound:
   `|epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤ H * ε_R + (H * (H - 1) / 4) * (rewHi - rewLo) * ε_P`;
2. Standard quadratic-horizon simulation bound:
   `|epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤ H * ε_R + (H * (H - 1) / 2) * (rewHi - rewLo) * ε_P`! -/
theorem episodic_simulation_lemma_rat [Finite A] [Nonempty S] [Nonempty A]
    (M₁ M₂ : EpiMDP S A) {H : ℕ} (π : EpiPolicy H S A) (s₀ : S)
    {rewLo rewHi ε_R ε_P : ℚ}
    (hspan : M₂.rewHi - M₂.rewLo ≤ rewHi - rewLo)
    (hR : ∀ s a, |M₁.rew s a - M₂.rew s a| ≤ ε_R)
    (hP : ∀ s a, ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'| ≤ ε_P) :
    |epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤
      (H : ℚ) * ε_R + ((H : ℚ) * ((H : ℚ) - 1) / 4) * (rewHi - rewLo) * ε_P ∧
    |epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤
      (H : ℚ) * ε_R + ((H : ℚ) * ((H : ℚ) - 1) / 2) * (rewHi - rewLo) * ε_P := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hspan_nn : 0 ≤ M₂.rewHi - M₂.rewLo := sub_nonneg.mpr M₂.rewLo_le_rewHi
  have hspan2_nn : 0 ≤ rewHi - rewLo := le_trans hspan_nn hspan
  have hεP_nn : 0 ≤ ε_P :=
    le_trans (Finset.sum_nonneg fun s' _ => abs_nonneg _)
      (hP (Classical.arbitrary S) (Classical.arbitrary A))
  have hsharp :
      |epiVal M₁ π H s₀ - epiVal M₂ π H s₀| ≤
        (H : ℚ) * ε_R + ((H : ℚ) * ((H : ℚ) - 1) / 4) * (rewHi - rewLo) * ε_P := by
    calc |epiVal M₁ π H s₀ - epiVal M₂ π H s₀|
        ≤ ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
            (|M₁.rew s a - M₂.rew s a| +
              (((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2) *
                ∑ s' : S, |M₁.trans s a s' - M₂.trans s a s'|) :=
          (episodic_simulation_occupancy_rat M₁ M₂ π s₀).1
      _ ≤ ∑ t ∈ Finset.range H, ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
            (ε_R + (((H - 1 - t : ℕ) : ℚ) * (rewHi - rewLo) / 2) * ε_P) := by
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ =>
            Finset.sum_le_sum fun a _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (occProb_nonneg M₁ π s₀ t s a)
          have hcoef_le :
              ((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2 ≤
                ((H - 1 - t : ℕ) : ℚ) * (rewHi - rewLo) / 2 := by
            have := mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg (H - 1 - t))
            linarith
          have hcoef_nn : 0 ≤ ((H - 1 - t : ℕ) : ℚ) * (M₂.rewHi - M₂.rewLo) / 2 := by
            positivity
          have hmul := mul_le_mul hcoef_le (hP s a)
            (Finset.sum_nonneg fun s' _ => abs_nonneg _)
            (by positivity)
          linarith [hR s a]
      _ = ∑ t ∈ Finset.range H,
            (ε_R + (((H - 1 - t : ℕ) : ℚ) * (rewHi - rewLo) / 2) * ε_P) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hfac :
              ∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a *
                (ε_R + (((H - 1 - t : ℕ) : ℚ) * (rewHi - rewLo) / 2) * ε_P) =
              (∑ s : S, ∑ a : A, occProb M₁ π s₀ t s a) *
                (ε_R + (((H - 1 - t : ℕ) : ℚ) * (rewHi - rewLo) / 2) * ε_P) := by
            simp_rw [← Finset.sum_mul]
          rw [hfac, occProb_sum_eq_one M₁ π s₀ (Finset.mem_range.mp ht), one_mul]
      _ = (H : ℚ) * ε_R + ((H : ℚ) * ((H : ℚ) - 1) / 4) * (rewHi - rewLo) * ε_P := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          congr 1
          have hfac2 :
              ∑ t ∈ Finset.range H, (((H - 1 - t : ℕ) : ℚ) * (rewHi - rewLo) / 2) * ε_P =
                (∑ t ∈ Finset.range H, ((H - 1 - t : ℕ) : ℚ)) * ((rewHi - rewLo) / 2 * ε_P) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by ring
          rw [hfac2, sum_rev_range_eq H]
          ring
  refine ⟨hsharp, le_trans hsharp ?_⟩
  have htri_nn : 0 ≤ (H : ℚ) * ((H : ℚ) - 1) := by
    rw [← (by have := sum_rev_range_eq H; linarith :
      2 * (∑ t ∈ Finset.range H, ((H - 1 - t : ℕ) : ℚ)) = (H : ℚ) * ((H : ℚ) - 1))]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hprod_nn : 0 ≤ (H : ℚ) * ((H : ℚ) - 1) * (rewHi - rewLo) * ε_P :=
    mul_nonneg (mul_nonneg htri_nn hspan2_nn) hεP_nn
  linarith

end EpisodicMDP

/-! ## §2 Stochastic Confidence-Set `Infra-UCB` & High-Probability Episodic Regret over `ℚ` -/

section StochasticInfraUCB

variable {Θ S A : Type} [Fintype S]

/-- Optimistic episodic value across confidence set `C : Finset Θ`:
`max_{θ ∈ C} epiVal (M θ) π H s₀`. -/
def epiUcbVal (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (C : Finset Θ)
    (π : EpiPolicy H S A) : ℚ :=
  if hC : C.Nonempty then C.sup' hC (fun θ => epiVal (M θ) π H s₀) else 0

/-- Pessimistic episodic value across confidence set `C : Finset Θ`:
`min_{θ ∈ C} epiVal (M θ) π H s₀`. -/
def epiPessVal (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (C : Finset Θ)
    (π : EpiPolicy H S A) : ℚ :=
  if hC : C.Nonempty then C.inf' hC (fun θ => epiVal (M θ) π H s₀) else 0

theorem epiUcbVal_eq_sup' (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) {C : Finset Θ}
    (hC : C.Nonempty) (π : EpiPolicy H S A) :
    epiUcbVal M H s₀ C π = C.sup' hC (fun θ => epiVal (M θ) π H s₀) := by
  unfold epiUcbVal
  simp [hC]

theorem epiPessVal_eq_inf' (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) {C : Finset Θ}
    (hC : C.Nonempty) (π : EpiPolicy H S A) :
    epiPessVal M H s₀ C π = C.inf' hC (fun θ => epiVal (M θ) π H s₀) := by
  unfold epiPessVal
  simp [hC]

theorem le_epiUcbVal (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) {C : Finset Θ} {θ : Θ}
    (hθ : θ ∈ C) (π : EpiPolicy H S A) :
    epiVal (M θ) π H s₀ ≤ epiUcbVal M H s₀ C π := by
  have hC : C.Nonempty := ⟨θ, hθ⟩
  rw [epiUcbVal_eq_sup' M H s₀ hC π]
  exact Finset.le_sup' (fun θ' => epiVal (M θ') π H s₀) hθ

theorem epiPessVal_le (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) {C : Finset Θ} {θ : Θ}
    (hθ : θ ∈ C) (π : EpiPolicy H S A) :
    epiPessVal M H s₀ C π ≤ epiVal (M θ) π H s₀ := by
  have hC : C.Nonempty := ⟨θ, hθ⟩
  rw [epiPessVal_eq_inf' M H s₀ hC π]
  exact Finset.inf'_le (fun θ' => epiVal (M θ') π H s₀) hθ

theorem epiUcbVal_exists (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) {C : Finset Θ}
    (hC : C.Nonempty) (π : EpiPolicy H S A) :
    ∃ θ ∈ C, epiUcbVal M H s₀ C π = epiVal (M θ) π H s₀ := by
  rw [epiUcbVal_eq_sup' M H s₀ hC π]
  exact Finset.exists_mem_eq_sup' hC (fun θ => epiVal (M θ) π H s₀)

/-- **Optimistic Episodic `Infra-UCB` Policy Selector (`epiInfraUCBPolicy`)**:
maximizes `epiUcbVal M H s₀ C π = max_{θ ∈ C} epiVal (M θ) π H s₀` over all horizon-`H`
policies `π : EpiPolicy H S A`. -/
noncomputable def epiInfraUCBPolicy [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (C : Finset Θ) : EpiPolicy H S A :=
  Classical.choose (finMax_exists (fun π : EpiPolicy H S A => epiUcbVal M H s₀ C π))

theorem epiInfraUCBPolicy_spec [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (C : Finset Θ) (π : EpiPolicy H S A) :
    epiUcbVal M H s₀ C π ≤ epiUcbVal M H s₀ C (epiInfraUCBPolicy M H s₀ C) := by
  have hspec := Classical.choose_spec
    (finMax_exists (fun π' : EpiPolicy H S A => epiUcbVal M H s₀ C π'))
  change epiUcbVal M H s₀ C π ≤ epiUcbVal M H s₀ C (Classical.choose _)
  rw [← hspec]
  exact le_finMax (fun π' : EpiPolicy H S A => epiUcbVal M H s₀ C π') π

/-- **Theorem 2.1 — Optimism Under Retention (`epiInfraUCB_optimistic`)**:
Whenever the true model `θStar` belongs to the confidence set `C`, playing
`π_t := epiInfraUCBPolicy M H s₀ C` guarantees there exists an optimistic witness `θHat ∈ C`
such that:
1. `epiOptVal (M θStar) H s₀ ≤ epiVal (M θHat) π_t H s₀`;
2. `epiOptVal (M θStar) H s₀ - epiVal (M θStar) π_t H s₀ ≤`
   `epiVal (M θHat) π_t H s₀ - epiVal (M θStar) π_t H s₀`;
3. `epiVal (M θHat) π_t H s₀ - epiVal (M θStar) π_t H s₀ ≤`
   `epiUcbVal M H s₀ C π_t - epiPessVal M H s₀ C π_t`! -/
theorem epiInfraUCB_optimistic [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) {C : Finset Θ} {θStar : Θ}
    (hθ : θStar ∈ C) :
    let π_t := epiInfraUCBPolicy M H s₀ C
    ∃ θHat ∈ C,
      epiOptVal (M θStar) H s₀ ≤ epiVal (M θHat) π_t H s₀ ∧
      epiOptVal (M θStar) H s₀ - epiVal (M θStar) π_t H s₀ ≤
        epiVal (M θHat) π_t H s₀ - epiVal (M θStar) π_t H s₀ ∧
      epiVal (M θHat) π_t H s₀ - epiVal (M θStar) π_t H s₀ ≤
        epiUcbVal M H s₀ C π_t - epiPessVal M H s₀ C π_t := by
  intro π_t
  have hC : C.Nonempty := ⟨θStar, hθ⟩
  obtain ⟨θHat, hθHat_mem, hθHat_eq⟩ := epiUcbVal_exists M H s₀ hC π_t
  have hopt_le : epiOptVal (M θStar) H s₀ ≤ epiVal (M θHat) π_t H s₀ := by
    calc epiOptVal (M θStar) H s₀
        = epiVal (M θStar) (epiOptPolicy (M θStar) H) H s₀ :=
            (epiVal_epiOptPolicy_eq (M θStar) H le_rfl s₀).symm
      _ ≤ epiUcbVal M H s₀ C (epiOptPolicy (M θStar) H) :=
            le_epiUcbVal M H s₀ hθ (epiOptPolicy (M θStar) H)
      _ ≤ epiUcbVal M H s₀ C π_t := epiInfraUCBPolicy_spec M H s₀ C (epiOptPolicy (M θStar) H)
      _ = epiVal (M θHat) π_t H s₀ := hθHat_eq
  have hpess_le : epiPessVal M H s₀ C π_t ≤ epiVal (M θStar) π_t H s₀ :=
    epiPessVal_le M H s₀ hθ π_t
  exact ⟨θHat, hθHat_mem, hopt_le, by linarith, by linarith⟩

/-! ### Empirical `L²` & `L¹` Chebyshev Concentration and True-Model Retention over `ℚ` -/

section EmpiricalConcentration

/-- Product probability weight of `N` i.i.d. draws `xs : Fin N → X` from `p : X → ℚ`. -/
def iidProb {X : Type} (p : X → ℚ) (N : ℕ) (xs : Fin N → X) : ℚ :=
  ∏ i : Fin N, p (xs i)

/-- Empirical sample mean of `f : X → ℚ` over `N` samples `xs : Fin N → X`. -/
def empMean {X : Type} (f : X → ℚ) {N : ℕ} (xs : Fin N → X) : ℚ :=
  (∑ i : Fin N, f (xs i)) / (N : ℚ)

/-- Empirical frequency vector of `N` i.i.d. state draws `xs : Fin N → X`. -/
def empFreq {X : Type} [DecidableEq X] {N : ℕ} (xs : Fin N → X) (x : X) : ℚ :=
  empMean (fun y : X => if y = x then (1 : ℚ) else 0) xs

theorem iidProb_nonneg {X : Type} {p : X → ℚ} (hp0 : ∀ x, 0 ≤ p x) (N : ℕ) (xs : Fin N → X) :
    0 ≤ iidProb p N xs :=
  Finset.prod_nonneg fun i _ => hp0 (xs i)

theorem iidProb_sum_one {X : Type} [Fintype X] {p : X → ℚ} (hp1 : ∑ x : X, p x = 1) (N : ℕ) :
    ∑ xs : Fin N → X, iidProb p N xs = 1 := by
  unfold iidProb
  rw [← Fintype.prod_sum]
  simp [hp1]

theorem iidProb_expect_coord {X : Type} [Fintype X] {p : X → ℚ} (hp1 : ∑ x : X, p x = 1)
    {N : ℕ} (i : Fin N) (f : X → ℚ) :
    ∑ xs : Fin N → X, iidProb p N xs * f (xs i) = ∑ x : X, p x * f x := by
  have hprod : ∀ xs : Fin N → X,
      iidProb p N xs * f (xs i) =
        ∏ j : Fin N, (if j = i then p (xs j) * f (xs j) else p (xs j)) := by
    intro xs
    unfold iidProb
    rw [← Finset.mul_prod_erase Finset.univ (fun j => p (xs j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i then p (xs j) * f (xs j) else p (xs j)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase :
        ∏ j ∈ Finset.univ.erase i, (if j = i then p (xs j) * f (xs j) else p (xs j)) =
          ∏ j ∈ Finset.univ.erase i, p (xs j) :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [herase]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin N) (x : X) => if j = i then p x * f x else p x)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, ∑ x : X, (if j = i then p x * f x else p x) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1, hp1]
  rw [hrest, mul_one]
  simp only [↓reduceIte]

theorem iidProb_expect_mul_ne {X : Type} [Fintype X] {p : X → ℚ} (hp1 : ∑ x : X, p x = 1)
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) (f g : X → ℚ) :
    ∑ xs : Fin N → X, iidProb p N xs * (f (xs i) * g (xs j)) =
      (∑ x : X, p x * f x) * (∑ x : X, p x * g x) := by
  have hprod : ∀ xs : Fin N → X,
      iidProb p N xs * (f (xs i) * g (xs j)) =
        ∏ k : Fin N,
          (if k = i then p (xs k) * f (xs k)
           else if k = j then p (xs k) * g (xs k)
           else p (xs k)) := by
    intro xs
    unfold iidProb
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => p (xs k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p (xs k)) hj_mem]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k => if k = i then p (xs k) * f (xs k)
          else if k = j then p (xs k) * g (xs k) else p (xs k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k => if k = i then p (xs k) * f (xs k)
          else if k = j then p (xs k) * g (xs k) else p (xs k)) hj_mem]
    simp only [↓reduceIte, hij.symm]
    have herase :
        ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then p (xs k) * f (xs k)
             else if k = j then p (xs k) * g (xs k)
             else p (xs k)) =
          ∏ k ∈ (Finset.univ.erase i).erase j, p (xs k) :=
      Finset.prod_congr rfl fun k hk => by
        have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hk1, hk2]
    rw [herase]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (k : Fin N) (x : X) =>
    if k = i then p x * f x else if k = j then p x * g x else p x)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hrest :
      ∏ k ∈ (Finset.univ.erase i).erase j,
        ∑ x : X, (if k = i then p x * f x else if k = j then p x * g x else p x) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hk1, hk2, hp1]
  rw [hrest, mul_one]
  simp only [↓reduceIte, hij.symm]

/-- **Exact `L²` Variance Identity for i.i.d. Empirical Means over `ℚ`**:
`E[(empMean f - μ) ^ 2] = Var(f) / N`! -/
theorem empMean_l2_exact_rat {X : Type} [Fintype X] {p : X → ℚ} (hp1 : ∑ x : X, p x = 1)
    (f : X → ℚ) {N : ℕ} (hN : 0 < N) :
    let μ := ∑ x : X, p x * f x
    let v := ∑ x : X, p x * (f x - μ) ^ 2
    ∑ xs : Fin N → X, iidProb p N xs * (empMean f xs - μ) ^ 2 = v / (N : ℚ) := by
  intro μ v
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNq
  let g : X → ℚ := fun x => f x - μ
  have hg_zero : ∑ x : X, p x * g x = 0 := by
    dsimp only [g, μ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, sub_self]
  have hdiff : ∀ xs : Fin N → X,
      empMean f xs - μ = (∑ i : Fin N, g (xs i)) / (N : ℚ) := by
    intro xs
    unfold empMean
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hNne]
  have hsq_expand : ∀ xs : Fin N → X,
      (empMean f xs - μ) ^ 2 =
        (∑ i : Fin N, ∑ j : Fin N, g (xs i) * g (xs j)) / (N : ℚ) ^ 2 := by
    intro xs
    rw [hdiff xs, div_pow, sq, Finset.sum_mul_sum]
  simp_rw [hsq_expand, ← mul_div_assoc]
  rw [← Finset.sum_div]
  have hnum :
      ∑ xs : Fin N → X, iidProb p N xs * (∑ i : Fin N, ∑ j : Fin N, g (xs i) * g (xs j)) =
        (N : ℚ) * v := by
    calc ∑ xs : Fin N → X, iidProb p N xs * (∑ i : Fin N, ∑ j : Fin N, g (xs i) * g (xs j))
        = ∑ xs : Fin N → X, ∑ i : Fin N, ∑ j : Fin N, iidProb p N xs * (g (xs i) * g (xs j)) := by
            refine Finset.sum_congr rfl fun xs _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      _ = ∑ i : Fin N, ∑ j : Fin N,
            ∑ xs : Fin N → X, iidProb p N xs * (g (xs i) * g (xs j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, if i = j then v else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · subst hij
              simp only [↓reduceIte]
              have hsq : ∀ xs : Fin N → X, g (xs i) * g (xs i) = (g (xs i)) ^ 2 := fun _ =>
                (sq _).symm
              simp_rw [hsq]
              exact iidProb_expect_coord hp1 i (fun x => (g x) ^ 2)
            · simp only [hij, ↓reduceIte]
              rw [iidProb_expect_mul_ne hp1 hij g g, hg_zero, mul_zero]
      _ = ∑ _i : Fin N, v := by
            refine Finset.sum_congr rfl fun i _ => by simp
      _ = (N : ℚ) * v := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hnum]
  field_simp [hNne]

/-- **Popoviciu `[0, 1]` Variance Bound over `ℚ`**:
for any probability distribution `p` and any `f : X → ℚ` with `0 ≤ f x ≤ 1`,
`Var_p(f) ≤ 1 / 4`! -/
theorem variance_le_quarter_of_unit {X : Type} [Fintype X] {p : X → ℚ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : X, p x = 1)
    {f : X → ℚ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    let μ := ∑ x : X, p x * f x
    ∑ x : X, p x * (f x - μ) ^ 2 ≤ 1 / 4 := by
  intro μ
  have hid :
      ∑ x : X, p x * (f x - μ) ^ 2 = (∑ x : X, p x * f x ^ 2) - μ ^ 2 := by
    have hexp : ∀ x : X, p x * (f x - μ) ^ 2 = p x * f x ^ 2 - 2 * μ * (p x * f x) + p x * μ ^ 2 :=
      fun x => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp1, one_mul]
    dsimp only [μ]
    ring
  have hsq_le : ∑ x : X, p x * f x ^ 2 ≤ μ := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp0 x)
    nlinarith [(hf x).1, (hf x).2]
  rw [hid]
  nlinarith [sq_nonneg (μ - 1 / 2)]

/-- **Theorem 2.2 — `ℚ`-Exact Empirical Mean `L²`-Chebyshev Concentration
(`empMean_l2_chebyshev_rat`)**:
For `N > 0` i.i.d. draws from `p` and any `[0, 1]`-bounded payoff `f`:
`P(|empMean f - μ| ≥ ε) ≤ 1 / (4 * N * ε ^ 2)`! -/
theorem empMean_l2_chebyshev_rat {X : Type} [Fintype X] {p : X → ℚ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : X, p x = 1)
    {f : X → ℚ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {N : ℕ} (hN : 0 < N) {ε : ℚ} (hε : 0 < ε) :
    let μ := ∑ x : X, p x * f x
    ∑ xs ∈ Finset.univ.filter (fun xs : Fin N → X => ε ≤ |empMean f xs - μ|),
        iidProb p N xs ≤
      1 / (4 * (N : ℚ) * ε ^ 2) := by
  intro μ
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hcheb :=
    rat_chebyshev_ineq (iidProb_nonneg hp0 N) (fun xs : Fin N → X => empMean f xs - μ) hε
  have hl2 := empMean_l2_exact_rat hp1 f hN
  have hvar := variance_le_quarter_of_unit hp0 hp1 hf
  dsimp only at hl2 hvar
  have hdiv :
      (∑ x : X, p x * (f x - μ) ^ 2) / (N : ℚ) / ε ^ 2 ≤ 1 / (4 * (N : ℚ) * ε ^ 2) := by
    have h1 : (∑ x : X, p x * (f x - μ) ^ 2) / (N : ℚ) ≤ (1 / 4 : ℚ) / (N : ℚ) :=
      div_le_div_of_nonneg_right hvar hNq.le
    have h2 : (∑ x : X, p x * (f x - μ) ^ 2) / (N : ℚ) / ε ^ 2 ≤ (1 / 4 : ℚ) / (N : ℚ) / ε ^ 2 :=
      div_le_div_of_nonneg_right h1 (sq_nonneg ε)
    have h3 : (1 / 4 : ℚ) / (N : ℚ) / ε ^ 2 = 1 / (4 * (N : ℚ) * ε ^ 2) := by
      have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNq
      have hεne : ε ≠ 0 := ne_of_gt hε
      field_simp [hNne, hεne]
    linarith
  rw [hl2] at hcheb
  linarith

/-- Finite Cauchy-Schwarz inequality over `ℚ`:
`(∑ i : ι, f i) ^ 2 ≤ |ι| * ∑ i : ι, (f i) ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq_rat {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℚ) * ∑ i : ι, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid :
      ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
        2 * ((Fintype.card ι : ℚ) * (∑ i : ι, (f i) ^ 2) - (∑ i : ι, f i) ^ 2) := by
    have hexp : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 :=
      fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
    ring
  linarith

/-- **Theorem 2.3 — Finite-State Transition Row `L²` & `L¹` Chebyshev Concentration
(`empTrans_l1_chebyshev_rat`)**:
For `N > 0` i.i.d. next-state draws from probability row `p : S → ℚ`:
1. `E[∑_{s'} (empFreq xs s' - p s') ^ 2] ≤ 1 / N`;
2. `P(∑_{s'} |empFreq xs s' - p s'| ≥ ε) ≤ |S| / (N * ε ^ 2)`! -/
theorem empTrans_l1_chebyshev_rat [DecidableEq S] {p : S → ℚ}
    (hp0 : ∀ s', 0 ≤ p s') (hp1 : ∑ s' : S, p s' = 1)
    {N : ℕ} (hN : 0 < N) {ε : ℚ} (hε : 0 < ε) :
    (∑ xs : Fin N → S, iidProb p N xs * ∑ s' : S, (empFreq xs s' - p s') ^ 2) ≤ 1 / (N : ℚ) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin N → S => ε ≤ ∑ s' : S, |empFreq xs s' - p s'|),
        iidProb p N xs ≤
      (Fintype.card S : ℚ) / ((N : ℚ) * ε ^ 2)) := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hmean : ∀ s' : S, ∑ x : S, p x * (if x = s' then (1 : ℚ) else 0) = p s' := fun s' => by
    have hrew : ∀ x : S, p x * (if x = s' then (1 : ℚ) else 0) = if x = s' then p x else 0 :=
      fun x => by split_ifs <;> simp
    simp_rw [hrew]
    rw [Finset.sum_ite_eq' Finset.univ s']
    simp
  have hvar : ∀ s' : S,
      ∑ x : S, p x * ((if x = s' then (1 : ℚ) else 0) - p s') ^ 2 = p s' * (1 - p s') := by
    intro s'
    have hrew : ∀ x : S,
        p x * ((if x = s' then (1 : ℚ) else 0) - p s') ^ 2 =
          (if x = s' then p x * (1 - 2 * p s') else 0) + p x * (p s') ^ 2 := fun x => by
      split_ifs <;> ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
    rw [Finset.sum_ite_eq' Finset.univ s']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hl2_sum :
      ∑ xs : Fin N → S, iidProb p N xs * ∑ s' : S, (empFreq xs s' - p s') ^ 2 ≤ 1 / (N : ℚ) := by
    calc ∑ xs : Fin N → S, iidProb p N xs * ∑ s' : S, (empFreq xs s' - p s') ^ 2
        = ∑ s' : S, ∑ xs : Fin N → S, iidProb p N xs * (empFreq xs s' - p s') ^ 2 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ s' : S, (p s' * (1 - p s')) / (N : ℚ) := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            have heq := empMean_l2_exact_rat hp1 (fun x : S => if x = s' then (1 : ℚ) else 0) hN
            dsimp only at heq
            rw [hmean s', hvar s'] at heq
            exact heq
      _ = (∑ s' : S, p s' * (1 - p s')) / (N : ℚ) := by rw [← Finset.sum_div]
      _ ≤ (∑ s' : S, p s') / (N : ℚ) := by
            refine div_le_div_of_nonneg_right ?_ hNq.le
            refine Finset.sum_le_sum fun s' _ => ?_
            nlinarith [hp0 s']
      _ = 1 / (N : ℚ) := by rw [hp1]
  refine ⟨hl2_sum, ?_⟩
  let L1 : (Fin N → S) → ℚ := fun xs => ∑ s' : S, |empFreq xs s' - p s'|
  have hL1_nn : ∀ xs, 0 ≤ L1 xs := fun xs => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmarkov := rat_markov_ineq (iidProb_nonneg hp0 N)
    (Z := fun xs => (L1 xs) ^ 2) (fun _ => sq_nonneg _) (sq_pos_of_pos hε)
  have hfilt :
      Finset.univ.filter (fun xs : Fin N → S => ε ≤ L1 xs) ⊆
        Finset.univ.filter (fun xs : Fin N → S => ε ^ 2 ≤ (L1 xs) ^ 2) := by
    intro xs hxs
    rw [Finset.mem_filter] at hxs ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := hxs.2
    nlinarith [hL1_nn xs]
  have hprob_le :
      ∑ xs ∈ Finset.univ.filter (fun xs : Fin N → S => ε ≤ L1 xs), iidProb p N xs ≤
        (∑ xs : Fin N → S, iidProb p N xs * (L1 xs) ^ 2) / ε ^ 2 :=
    le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hfilt fun xs _ _ => iidProb_nonneg hp0 N xs)
      hmarkov
  have hcs :
      ∑ xs : Fin N → S, iidProb p N xs * (L1 xs) ^ 2 ≤
        (Fintype.card S : ℚ) * (1 / (N : ℚ)) := by
    calc ∑ xs : Fin N → S, iidProb p N xs * (L1 xs) ^ 2
        ≤ ∑ xs : Fin N → S,
            iidProb p N xs * ((Fintype.card S : ℚ) * ∑ s' : S, |empFreq xs s' - p s'| ^ 2) := by
            refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left
              (sq_sum_le_card_mul_sum_sq_rat (fun s' => |empFreq xs s' - p s'|))
              (iidProb_nonneg hp0 N xs)
      _ = (Fintype.card S : ℚ) *
            ∑ xs : Fin N → S, iidProb p N xs * ∑ s' : S, (empFreq xs s' - p s') ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xs _ => ?_
            simp_rw [sq_abs]
            ring
      _ ≤ (Fintype.card S : ℚ) * (1 / (N : ℚ)) :=
            mul_le_mul_of_nonneg_left hl2_sum (Nat.cast_nonneg _)
  have hdiv :
      ((Fintype.card S : ℚ) * (1 / (N : ℚ))) / ε ^ 2 =
        (Fintype.card S : ℚ) / ((N : ℚ) * ε ^ 2) := by
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNq
    have hεne : ε ≠ 0 := ne_of_gt hε
    field_simp [hNne, hεne]
  exact le_trans hprob_le (by rw [← hdiv]; exact div_le_div_of_nonneg_right hcs (sq_nonneg ε))

/-- Computable `ℚ`-exact floor square root `ratFloorSqrt q = (Nat.sqrt ⌊q⌋₊ : ℚ)`. -/
def ratFloorSqrt (q : ℚ) : ℚ :=
  (Nat.sqrt ⌊q⌋₊ : ℚ)

theorem ratFloorSqrt_pos {q : ℚ} (hq : 1 ≤ q) : 0 < ratFloorSqrt q := by
  unfold ratFloorSqrt
  have h1 : 1 ≤ ⌊q⌋₊ := Nat.le_floor hq
  exact Nat.cast_pos.mpr (Nat.sqrt_pos.mpr h1)

theorem ratFloorSqrt_sq_le {q : ℚ} (hq : 0 ≤ q) : (ratFloorSqrt q) ^ 2 ≤ q := by
  unfold ratFloorSqrt
  have h1 : (Nat.sqrt ⌊q⌋₊) * (Nat.sqrt ⌊q⌋₊) ≤ ⌊q⌋₊ := Nat.sqrt_le ⌊q⌋₊
  have h2 : ((Nat.sqrt ⌊q⌋₊ : ℚ) ^ 2) ≤ (⌊q⌋₊ : ℚ) := by
    rw [sq]
    exact_mod_cast h1
  exact le_trans h2 (Nat.floor_le hq)

theorem le_four_mul_ratFloorSqrt_sq {q : ℚ} (hq : 1 ≤ q) : q ≤ 4 * (ratFloorSqrt q) ^ 2 := by
  unfold ratFloorSqrt
  have hfl : 1 ≤ ⌊q⌋₊ := Nat.le_floor hq
  have hs : 1 ≤ Nat.sqrt ⌊q⌋₊ := Nat.sqrt_pos.mpr hfl
  have hlt : ⌊q⌋₊ < (Nat.sqrt ⌊q⌋₊ + 1) * (Nat.sqrt ⌊q⌋₊ + 1) := Nat.lt_succ_sqrt ⌊q⌋₊
  have hq_lt : q < (⌊q⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one q
  have hnat : ⌊q⌋₊ + 1 ≤ (Nat.sqrt ⌊q⌋₊ + 1) * (Nat.sqrt ⌊q⌋₊ + 1) := hlt
  have h4 : (Nat.sqrt ⌊q⌋₊ + 1) * (Nat.sqrt ⌊q⌋₊ + 1) ≤ 4 * (Nat.sqrt ⌊q⌋₊ * Nat.sqrt ⌊q⌋₊) := by
    nlinarith
  have hcast : ((⌊q⌋₊ + 1 : ℕ) : ℚ) ≤ 4 * ((Nat.sqrt ⌊q⌋₊ : ℚ) ^ 2) := by
    have := le_trans hnat h4
    rw [sq]
    exact_mod_cast this
  push_cast at hcast
  linarith

/-- Explicit rational `L₁` transition confidence radius for `N > 0` samples and confidence
level `δ > 0`: `ratCeilSqrt (|S| / δ) / (Nat.sqrt N : ℚ)`. -/
def transConfRad (cardS N : ℕ) (δ : ℚ) : ℚ :=
  ratCeilSqrt ((cardS : ℚ) / δ) / (Nat.sqrt N : ℚ)

theorem transConfRad_pos {cardS N : ℕ} (hN : 0 < N) (δ : ℚ) :
    0 < transConfRad cardS N δ :=
  div_pos (ratCeilSqrt_pos _) (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hN))

theorem transConfRad_chebyshev_le {cardS N : ℕ} (hN : 0 < N) {δ : ℚ} (hδ : 0 < δ) :
    (cardS : ℚ) / ((N : ℚ) * (transConfRad cardS N δ) ^ 2) ≤ δ := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hsqN : ((Nat.sqrt N : ℚ) ^ 2) ≤ (N : ℚ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  have hsqN_pos : (0 : ℚ) < (Nat.sqrt N : ℚ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hN))
  have hrad_pos : 0 < transConfRad cardS N δ := transConfRad_pos hN δ
  have hceil : (cardS : ℚ) / δ ≤ (ratCeilSqrt ((cardS : ℚ) / δ)) ^ 2 := le_ratCeilSqrt_sq _
  rw [div_le_iff₀ (mul_pos hNq (sq_pos_of_pos hrad_pos))]
  have hrad_sq :
      (N : ℚ) * (transConfRad cardS N δ) ^ 2 ≥ (cardS : ℚ) / δ := by
    unfold transConfRad
    rw [div_pow]
    have h1 : (ratCeilSqrt ((cardS : ℚ) / δ)) ^ 2 ≤
        (N : ℚ) * ((ratCeilSqrt ((cardS : ℚ) / δ)) ^ 2 / (Nat.sqrt N : ℚ) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ hsqN_pos]
      nlinarith [hsqN, sq_nonneg (ratCeilSqrt ((cardS : ℚ) / δ))]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hrad_sq hδ.le
  have hcancel : δ * ((cardS : ℚ) / δ) = (cardS : ℚ) := mul_div_cancel₀ _ (ne_of_gt hδ)
  linarith

/-- Dependent finite product union bound over `ℚ`:
for independent distributions `P i : X i → ℚ` (`≥ 0`, summing to `1`) and per-coordinate bad
events `Bad i`, the probability that ANY coordinate fails is at most `∑ i, P_i(Bad i)`! -/
theorem prodProb_union_bound_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (P : ∀ i, X i → ℚ) (hP0 : ∀ i x, 0 ≤ P i x) (hP1 : ∀ i, ∑ x : X i, P i x = 1)
    (Bad : ∀ i, X i → Prop) [∀ i, DecidablePred (Bad i)] :
    ∑ ω ∈ Finset.univ.filter (fun ω : (i : ι) → X i => ∃ i, Bad i (ω i)), (∏ i : ι, P i (ω i)) ≤
      ∑ i : ι, ∑ x ∈ Finset.univ.filter (Bad i), P i x := by
  have hind : ∀ ω : (i : ι) → X i,
      (if ∃ i, Bad i (ω i) then (1 : ℚ) else 0) ≤
        ∑ i : ι, (if Bad i (ω i) then (1 : ℚ) else 0) := by
    intro ω
    split_ifs with h
    · obtain ⟨i₀, hi₀⟩ := h
      calc (1 : ℚ) = (if Bad i₀ (ω i₀) then (1 : ℚ) else 0) := by simp [hi₀]
        _ ≤ ∑ i : ι, (if Bad i (ω i) then (1 : ℚ) else 0) :=
            Finset.single_le_sum (f := fun i : ι => if Bad i (ω i) then (1 : ℚ) else 0)
              (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hlhs :
      ∑ ω ∈ Finset.univ.filter (fun ω : (i : ι) → X i => ∃ i, Bad i (ω i)),
          (∏ i : ι, P i (ω i)) =
        ∑ ω : (i : ι) → X i,
          (∏ i : ι, P i (ω i)) * (if ∃ i, Bad i (ω i) then (1 : ℚ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp
  have hmarg : ∀ i : ι,
      ∑ ω : (j : ι) → X j, (∏ j : ι, P j (ω j)) * (if Bad i (ω i) then (1 : ℚ) else 0) =
        ∑ x ∈ Finset.univ.filter (Bad i), P i x := by
    intro i
    have hprod : ∀ ω : (j : ι) → X j,
        (∏ j : ι, P j (ω j)) * (if Bad i (ω i) then (1 : ℚ) else 0) =
          ∏ j : ι, (if hji : j = i then
            P j (ω j) * (if Bad j (ω j) then (1 : ℚ) else 0) else P j (ω j)) := by
      intro ω
      rw [← Finset.mul_prod_erase Finset.univ (fun j => P j (ω j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => if hji : j = i then
            P j (ω j) * (if Bad j (ω j) then (1 : ℚ) else 0) else P j (ω j))
          (Finset.mem_univ i)]
      simp only [↓reduceDIte]
      have herase :
          ∏ j ∈ Finset.univ.erase i,
              (if hji : j = i then
                P j (ω j) * (if Bad j (ω j) then (1 : ℚ) else 0) else P j (ω j)) =
            ∏ j ∈ Finset.univ.erase i, P j (ω j) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [herase]
      ring
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (j : ι) (x : X j) =>
      if hji : j = i then P j x * (if Bad j x then (1 : ℚ) else 0) else P j x),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        ∏ j ∈ Finset.univ.erase i,
          ∑ x : X j, (if hji : j = i then P j x * (if Bad j x then (1 : ℚ) else 0) else P j x) =
        1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1, hP1 j]
    simp only [↓reduceDIte, hrest, mul_one]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hlhs]
  calc ∑ ω : (i : ι) → X i,
          (∏ i : ι, P i (ω i)) * (if ∃ i, Bad i (ω i) then (1 : ℚ) else 0)
      ≤ ∑ ω : (i : ι) → X i,
          (∏ i : ι, P i (ω i)) * (∑ i : ι, if Bad i (ω i) then (1 : ℚ) else 0) :=
        Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hind ω) (Finset.prod_nonneg fun i _ => hP0 i (ω i))
    _ = ∑ i : ι, ∑ ω : (j : ι) → X j,
          (∏ j : ι, P j (ω j)) * (if Bad i (ω i) then (1 : ℚ) else 0) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i : ι, ∑ x ∈ Finset.univ.filter (Bad i), P i x :=
        Finset.sum_congr rfl fun i _ => hmarg i

/-- Empirical transition confidence set built from independent state-action sample buffers
`ω : (sa : S × A) → (Fin (N sa.1 sa.2) → S)` using explicit rational radius `transConfRad`. -/
def empTransConfSet [Fintype Θ] [DecidableEq S] [Fintype A]
    (M : Θ → EpiMDP S A) (N : S → A → ℕ) (δ : ℚ)
    (ω : (sa : S × A) → (Fin (N sa.1 sa.2) → S)) : Finset Θ :=
  let δPair : ℚ := δ / ((Fintype.card S * Fintype.card A : ℕ) : ℚ)
  Finset.univ.filter (fun θ : Θ =>
    ∀ sa : S × A,
      ∑ s' : S, |empFreq (ω sa) s' - (M θ).trans sa.1 sa.2 s'| ≤
        transConfRad (Fintype.card S) (N sa.1 sa.2) δPair)

/-- **Theorem 2.4 — High-Probability True-Model Retention over `ℚ`
(`trueModel_in_confSet_high_prob_rat`)**:
Given a finite model class `M : Θ → EpiMDP S A`, positive sample counts `N s a > 0`, and
confidence parameter `δ > 0`, under independent samples drawn from the true MDP `M θStar`:
1. The failure probability `P(θStar ∉ empTransConfSet)` is at most `δ`;
2. The retention probability `P(θStar ∈ empTransConfSet)` is at least `1 - δ`! -/
theorem trueModel_in_confSet_high_prob_rat [Fintype Θ] [DecidableEq Θ] [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A]
    (M : Θ → EpiMDP S A) (θStar : Θ) (N : S → A → ℕ) (hN : ∀ s a, 0 < N s a)
    {δ : ℚ} (hδ : 0 < δ) :
    let prodP : ((sa : S × A) → (Fin (N sa.1 sa.2) → S)) → ℚ :=
      fun ω => ∏ sa : S × A, iidProb ((M θStar).trans sa.1 sa.2) (N sa.1 sa.2) (ω sa)
    (∑ ω ∈ Finset.univ.filter (fun ω => θStar ∉ empTransConfSet M N δ ω), prodP ω ≤ δ) ∧
    (1 - δ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => θStar ∈ empTransConfSet M N δ ω), prodP ω) := by
  intro prodP
  set cardSA : ℕ := Fintype.card S * Fintype.card A
  have hcardSA_pos : (0 : ℚ) < (cardSA : ℚ) := by
    dsimp only [cardSA]
    exact Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  set δPair : ℚ := δ / (cardSA : ℚ)
  have hδPair : 0 < δPair := div_pos hδ hcardSA_pos
  let Bad : (sa : S × A) → (Fin (N sa.1 sa.2) → S) → Prop := fun sa xs =>
    transConfRad (Fintype.card S) (N sa.1 sa.2) δPair ≤
      ∑ s' : S, |empFreq xs s' - (M θStar).trans sa.1 sa.2 s'|
  have hfail_sub :
      Finset.univ.filter (fun ω => θStar ∉ empTransConfSet M N δ ω) ⊆
        Finset.univ.filter (fun ω => ∃ sa : S × A, Bad sa (ω sa)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hnot := hω.2
    unfold empTransConfSet at hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    rcases hnot with ⟨sa, hsa⟩
    exact ⟨sa, le_of_not_ge hsa⟩
  have hprod_nn : ∀ ω, 0 ≤ prodP ω := fun ω =>
    Finset.prod_nonneg fun sa _ => iidProb_nonneg ((M θStar).trans_nonneg sa.1 sa.2) _ _
  have hfail :
      ∑ ω ∈ Finset.univ.filter (fun ω => θStar ∉ empTransConfSet M N δ ω), prodP ω ≤ δ := by
    have hstep1 :
        ∑ ω ∈ Finset.univ.filter (fun ω => θStar ∉ empTransConfSet M N δ ω), prodP ω ≤
          ∑ ω ∈ Finset.univ.filter (fun ω => ∃ sa : S × A, Bad sa (ω sa)), prodP ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hfail_sub fun ω _ _ => hprod_nn ω
    have hstep2 :
        ∑ ω ∈ Finset.univ.filter (fun ω => ∃ sa : S × A, Bad sa (ω sa)), prodP ω ≤
          ∑ sa : S × A, ∑ xs ∈ Finset.univ.filter (Bad sa),
            iidProb ((M θStar).trans sa.1 sa.2) (N sa.1 sa.2) xs :=
      prodProb_union_bound_rat
        (P := fun sa : S × A => iidProb ((M θStar).trans sa.1 sa.2) (N sa.1 sa.2))
        (fun sa => iidProb_nonneg ((M θStar).trans_nonneg sa.1 sa.2) _)
        (fun sa => iidProb_sum_one ((M θStar).trans_sum_one sa.1 sa.2) _)
        Bad
    have hstep3 :
        ∑ sa : S × A, ∑ xs ∈ Finset.univ.filter (Bad sa),
          iidProb ((M θStar).trans sa.1 sa.2) (N sa.1 sa.2) xs ≤ δ := by
      calc ∑ sa : S × A, ∑ xs ∈ Finset.univ.filter (Bad sa),
              iidProb ((M θStar).trans sa.1 sa.2) (N sa.1 sa.2) xs
          ≤ ∑ _sa : S × A, δPair := by
            refine Finset.sum_le_sum fun sa _ => ?_
            have hcheb := (empTrans_l1_chebyshev_rat
              ((M θStar).trans_nonneg sa.1 sa.2) ((M θStar).trans_sum_one sa.1 sa.2)
              (hN sa.1 sa.2)
              (transConfRad_pos (cardS := Fintype.card S) (hN sa.1 sa.2) δPair)).2
            exact le_trans hcheb
              (transConfRad_chebyshev_le (cardS := Fintype.card S) (hN sa.1 sa.2) hδPair)
        _ = (cardSA : ℚ) * δPair := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        _ = δ := mul_div_cancel₀ δ (ne_of_gt hcardSA_pos)
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  refine ⟨hfail, ?_⟩
  have htot : ∑ ω : (sa : S × A) → (Fin (N sa.1 sa.2) → S), prodP ω = 1 := by
    dsimp only [prodP]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun sa _ =>
      iidProb_sum_one ((M θStar).trans_sum_one sa.1 sa.2) (N sa.1 sa.2)
  have hpart :
      (∑ ω ∈ Finset.univ.filter (fun ω => θStar ∈ empTransConfSet M N δ ω), prodP ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω => θStar ∉ empTransConfSet M N δ ω), prodP ω) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, htot]
  linarith

end EmpiricalConcentration

/-! ### `ℚ`-Exact Harmonic & Base-4 Elliptical Potential Lemmas -/

section EllipticalPotential

/-- **Exact Harmonic `ratCeilSqrt` Sum Bound (`harmonic_ratCeilSqrt_sum_le`)**:
For EVERY `M : ℕ`:
1. `∑ k ∈ Finset.range M, 1 / ratCeilSqrt (k + 1) ≤ 2 * (Nat.sqrt M : ℚ)`;
2. `(∑ k ∈ Finset.range M, 1 / ratCeilSqrt (k + 1)) ^ 2 ≤ 4 * (M : ℚ)`! -/
theorem harmonic_ratCeilSqrt_sum_le (M : ℕ) :
    (∑ k ∈ Finset.range M, (1 : ℚ) / ratCeilSqrt ((k + 1 : ℕ) : ℚ)) ≤ 2 * (Nat.sqrt M : ℚ) ∧
    (∑ k ∈ Finset.range M, (1 : ℚ) / ratCeilSqrt ((k + 1 : ℕ) : ℚ)) ^ 2 ≤ 4 * (M : ℚ) := by
  have hceil_nat : ∀ n : ℕ, ratCeilSqrt (n : ℚ) = (Nat.sqrt n : ℚ) + 1 := fun n => by
    unfold ratCeilSqrt
    rw [Nat.ceil_natCast]
  have hinv : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 : ℚ) / ((Nat.sqrt (k + 1) : ℚ) + 1)) ≤
        2 * (Nat.sqrt n : ℚ) -
          ((((Nat.sqrt n + 1) ^ 2 - 1 - n : ℕ) : ℚ) / ((Nat.sqrt n : ℚ) + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      set m := Nat.sqrt n
      have hm_le : m * m ≤ n := Nat.sqrt_le n
      have hm_lt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
      have hm_sq_gt : n ≤ (m + 1) ^ 2 - 1 := by
        have : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
        omega
      by_cases hcross : n + 1 < (m + 1) * (m + 1)
      · have hsqrt_eq : Nat.sqrt (n + 1) = m := by
          apply le_antisymm
          · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by rw [sq]; exact hcross))
          · exact Nat.sqrt_le_sqrt (Nat.le_succ n)
        rw [hsqrt_eq]
        have hsub_eq : ((m + 1) ^ 2 - 1 - n : ℕ) = ((m + 1) ^ 2 - 1 - (n + 1) : ℕ) + 1 := by
          have : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
          omega
        have hcast :
            (((m + 1) ^ 2 - 1 - n : ℕ) : ℚ) =
              (((m + 1) ^ 2 - 1 - (n + 1) : ℕ) : ℚ) + 1 := by
          exact_mod_cast hsub_eq
        have hm1_ne : (m : ℚ) + 1 ≠ 0 := by positivity
        rw [hcast] at ih
        have hstep :
            2 * (m : ℚ) - ((((m + 1) ^ 2 - 1 - (n + 1) : ℕ) : ℚ) + 1) / ((m : ℚ) + 1) +
              1 / ((m : ℚ) + 1) =
            2 * (m : ℚ) - (((m + 1) ^ 2 - 1 - (n + 1) : ℕ) : ℚ) / ((m : ℚ) + 1) := by
          field_simp [hm1_ne]
          ring
        linarith
      · have heq_sq : n + 1 = (m + 1) * (m + 1) := by omega
        have hsqrt_eq : Nat.sqrt (n + 1) = m + 1 := by
          rw [heq_sq, Nat.sqrt_eq]
        rw [hsqrt_eq]
        have hrem0 : (m + 1) ^ 2 - 1 - n = 0 := by
          have : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
          omega
        have hrem1 : (m + 1 + 1) ^ 2 - 1 - (n + 1) = 2 * m + 2 := by
          have h1 : (m + 1 + 1) ^ 2 = m * m + 4 * m + 4 := by ring
          have h2 : n + 1 = m * m + 2 * m + 1 := by linarith
          omega
        rw [hrem0] at ih
        rw [hrem1]
        simp only [Nat.cast_zero, zero_div, sub_zero] at ih
        push_cast
        have hm2_pos : (0 : ℚ) < (m : ℚ) + 1 + 1 := by positivity
        have hm2_ne : (m : ℚ) + 1 + 1 ≠ 0 := ne_of_gt hm2_pos
        have hgap :
            (2 * ((m : ℚ) + 1) - (2 * (m : ℚ) + 2) / ((m : ℚ) + 1 + 1)) -
              (2 * (m : ℚ) + 1 / ((m : ℚ) + 1 + 1)) = 1 / ((m : ℚ) + 1 + 1) := by
          field_simp [hm2_ne]
          ring
        have hpos : (0 : ℚ) ≤ 1 / ((m : ℚ) + 1 + 1) := by positivity
        linarith
  have hlin :
      (∑ k ∈ Finset.range M, (1 : ℚ) / ratCeilSqrt ((k + 1 : ℕ) : ℚ)) ≤ 2 * (Nat.sqrt M : ℚ) := by
    simp_rw [hceil_nat]
    have hsub_nn :
        0 ≤ ((((Nat.sqrt M + 1) ^ 2 - 1 - M : ℕ) : ℚ) / ((Nat.sqrt M : ℚ) + 1)) := by
      positivity
    linarith [hinv M]
  refine ⟨hlin, ?_⟩
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, (1 : ℚ) / ratCeilSqrt ((k + 1 : ℕ) : ℚ) :=
    Finset.sum_nonneg fun k _ => div_nonneg zero_le_one (ratCeilSqrt_pos _).le
  have hsq1 :
      (∑ k ∈ Finset.range M, (1 : ℚ) / ratCeilSqrt ((k + 1 : ℕ) : ℚ)) ^ 2 ≤
        (2 * (Nat.sqrt M : ℚ)) ^ 2 := by nlinarith
  have hsq2 : (Nat.sqrt M : ℚ) ^ 2 ≤ (M : ℚ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le M
  nlinarith

/-- Geometric sum helper over `ℚ`: `∑ m ∈ Finset.range K, (2 : ℚ) ^ m = (2 : ℚ) ^ K - 1`. -/
private theorem sum_pow_two_range_rat (K : ℕ) :
    ∑ m ∈ Finset.range K, (2 : ℚ) ^ m = (2 : ℚ) ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- **Base-4 Fractional Elliptical Potential Lemma over `ℚ` (`base4_elliptical_sum_sq_le_rat`)**:
For ANY bound `B ≥ 1`, ANY nonnegative sequence `0 ≤ w t ≤ B`, cumulative sums
`W t := ∑ j ∈ Finset.range t, w j`, and positive denominators `r t > 0` satisfying
`W t + B ≤ 4 * (r t) ^ 2`:
`(∑ t ∈ Finset.range T, w t / r t) ^ 2 ≤ 784 * (W T + B)`! -/
theorem base4_elliptical_sum_sq_le_rat {B : ℚ} (hB : 1 ≤ B)
    (w r : ℕ → ℚ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ B) (hr_pos : ∀ t, 0 < r t)
    (hr : ∀ t, (∑ j ∈ Finset.range t, w j) + B ≤ 4 * (r t) ^ 2) (T : ℕ) :
    (∑ t ∈ Finset.range T, w t / r t) ^ 2 ≤
      784 * ((∑ t ∈ Finset.range T, w t) + B) := by
  let W : ℕ → ℚ := fun t => ∑ j ∈ Finset.range t, w j
  have hW_mono : ∀ {a b : ℕ}, a ≤ b → W a ≤ W b := by
    intro a b hab
    dsimp only [W]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun j _ _ => (hw j).1
  have hW_nn : ∀ t, 0 ≤ W t := fun t => Finset.sum_nonneg fun j _ => (hw j).1
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, w t / r t :=
    Finset.sum_nonneg fun t _ => div_nonneg (hw t).1 (hr_pos t).le
  by_cases hT0 : T = 0
  · subst hT0
    simp only [Finset.range_zero, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    linarith
  -- Find an upper epoch index `K` such that `W T + B < 4 ^ K`.
  have hexK : ∃ K : ℕ, W T + B < (4 : ℚ) ^ K := by
    obtain ⟨K, hK⟩ := exists_nat_gt (W T + B)
    refine ⟨K, lt_of_lt_of_le hK ?_⟩
    have hle : K ≤ 4 ^ K := by
      have h1 : K ≤ 2 ^ K := le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
      exact le_trans h1 h2
    exact_mod_cast hle
  obtain ⟨K, hK⟩ := hexK
  -- Partition `t < T` into base-4 epochs `E m := {t < T | 4^m ≤ W t + B < 4^(m+1)}`.
  let E : ℕ → Finset ℕ := fun m =>
    (Finset.range T).filter (fun t => (4 : ℚ) ^ m ≤ W t + B ∧ W t + B < (4 : ℚ) ^ (m + 1))
  -- Identify the largest nonempty epoch `M` (so `4 ^ M ≤ W T + B`).
  have hmem_some : ∀ t ∈ Finset.range T, ∃ m < K, t ∈ E m := by
    intro t ht
    have ht_le : t ≤ T := (Finset.mem_range.mp ht).le
    have hltK : W t + B < (4 : ℚ) ^ K := lt_of_le_of_lt (add_le_add (hW_mono ht_le) le_rfl) hK
    have hge1 : (1 : ℚ) ≤ W t + B := by linarith [hW_nn t]
    have hfind : ∀ n : ℕ, (1 : ℚ) ≤ W t + B → W t + B < (4 : ℚ) ^ n →
        ∃ m < n, (4 : ℚ) ^ m ≤ W t + B ∧ W t + B < (4 : ℚ) ^ (m + 1) := by
      intro n
      induction n with
      | zero => intro h1 h2; norm_num at h2; linarith
      | succ n ih =>
        intro h1 h2
        by_cases hlt : W t + B < (4 : ℚ) ^ n
        · obtain ⟨m, hm, hlo, hhi⟩ := ih h1 hlt
          exact ⟨m, Nat.lt_succ_of_lt hm, hlo, hhi⟩
        · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt hlt, h2⟩
    obtain ⟨m, hm, hlo, hhi⟩ := hfind K hge1 hltK
    exact ⟨m, hm, Finset.mem_filter.mpr ⟨ht, hlo, hhi⟩⟩
  let nonEmptyEpochs : Finset ℕ := (Finset.range K).filter (fun m => (E m).Nonempty)
  have hne_epochs : nonEmptyEpochs.Nonempty := by
    have h0mem : 0 ∈ Finset.range T := Finset.mem_range.mpr (Nat.pos_of_ne_zero hT0)
    obtain ⟨m, hm, htm⟩ := hmem_some 0 h0mem
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ⟨0, htm⟩⟩⟩
  set M := nonEmptyEpochs.max' hne_epochs
  have hM_mem : M ∈ nonEmptyEpochs := Finset.max'_mem nonEmptyEpochs hne_epochs
  have hM_ne : (E M).Nonempty := (Finset.mem_filter.mp hM_mem).2
  have h4M_le : (4 : ℚ) ^ M ≤ W T + B := by
    obtain ⟨t₀, ht₀⟩ := hM_ne
    have hfilt := Finset.mem_filter.mp ht₀
    have ht₀_le : t₀ ≤ T := (Finset.mem_range.mp hfilt.1).le
    exact le_trans hfilt.2.1 (add_le_add (hW_mono ht₀_le) le_rfl)
  -- Per-epoch contribution bound: `∑_{t ∈ E m} w t / r t ≤ 14 * 2 ^ m`.
  have hepoch_le : ∀ m : ℕ, ∑ t ∈ E m, w t / r t ≤ 14 * (2 : ℚ) ^ m := by
    intro m
    by_cases hEm : (E m).Nonempty
    · let t₁ := (E m).min' hEm
      let t₂ := (E m).max' hEm
      have ht₁_mem : t₁ ∈ E m := Finset.min'_mem (E m) hEm
      have ht₂_mem : t₂ ∈ E m := Finset.max'_mem (E m) hEm
      have ht₁_prop := (Finset.mem_filter.mp ht₁_mem).2
      have ht₂_prop := (Finset.mem_filter.mp ht₂_mem).2
      have hB_le : B ≤ 4 * (4 : ℚ) ^ m := by
        have h1 : B ≤ W t₁ + B := by linarith [hW_nn t₁]
        have h2 : (4 : ℚ) ^ (m + 1) = 4 * (4 : ℚ) ^ m := by rw [pow_succ]; ring
        linarith [ht₁_prop.2]
      have hsum_w : ∑ t ∈ E m, w t ≤ 7 * (4 : ℚ) ^ m := by
        have hsub_icc : E m ⊆ Finset.Icc t₁ t₂ := fun t ht =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ t ht, Finset.le_max' _ t ht⟩
        have hsum_icc : ∑ t ∈ Finset.Icc t₁ t₂, w t = W (t₂ + 1) - W t₁ := by
          have ht12 : t₁ ≤ t₂ := Finset.min'_le _ t₂ ht₂_mem
          have hpart : Finset.range (t₂ + 1) = Finset.range t₁ ∪ Finset.Icc t₁ t₂ := by
            ext x
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
            omega
          have hdisj : Disjoint (Finset.range t₁) (Finset.Icc t₁ t₂) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rw [Finset.mem_range] at hx1
            rw [Finset.mem_Icc] at hx2
            omega
          dsimp only [W]
          rw [hpart, Finset.sum_union hdisj]
          ring
        have hWt2_succ : W (t₂ + 1) = W t₂ + w t₂ := Finset.sum_range_succ w t₂
        have hle_icc : ∑ t ∈ E m, w t ≤ W (t₂ + 1) - W t₁ := by
          rw [← hsum_icc]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun t _ _ => (hw t).1
        have hpow4 : (4 : ℚ) ^ (m + 1) = 4 * (4 : ℚ) ^ m := by rw [pow_succ]; ring
        linarith [ht₁_prop.1, ht₂_prop.2, (hw t₂).2]
      have hinv_r : ∀ t ∈ E m, 1 / r t ≤ 2 / (2 : ℚ) ^ m := by
        intro t ht
        have ht_lo := (Finset.mem_filter.mp ht).2.1
        have hrt := hr t
        have h4m : (4 : ℚ) ^ m = ((2 : ℚ) ^ m) ^ 2 := by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
        have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
        have hrt_pos : 0 < r t := hr_pos t
        have hsq : ((2 : ℚ) ^ m) ^ 2 ≤ (2 * r t) ^ 2 := by
          have : (2 * r t) ^ 2 = 4 * (r t) ^ 2 := by ring
          linarith
        have h2r : (2 : ℚ) ^ m ≤ 2 * r t := by nlinarith
        rw [div_le_div_iff₀ hrt_pos h2m_pos]
        linarith
      calc ∑ t ∈ E m, w t / r t
          = ∑ t ∈ E m, w t * (1 / r t) := Finset.sum_congr rfl fun t _ => by rw [mul_one_div]
        _ ≤ ∑ t ∈ E m, w t * (2 / (2 : ℚ) ^ m) :=
            Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hinv_r t ht) (hw t).1
        _ = (∑ t ∈ E m, w t) * (2 / (2 : ℚ) ^ m) := by rw [← Finset.sum_mul]
        _ ≤ (7 * (4 : ℚ) ^ m) * (2 / (2 : ℚ) ^ m) :=
            mul_le_mul_of_nonneg_right hsum_w (by positivity)
        _ = 14 * (2 : ℚ) ^ m := by
            have h4m : (4 : ℚ) ^ m = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by rw [← mul_pow]; norm_num
            have h2ne : (2 : ℚ) ^ m ≠ 0 := by positivity
            rw [h4m]
            field_simp [h2ne]
            ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEm, Finset.sum_empty]
      positivity
  -- Cover `Finset.range T` by `⋃ m < M + 1, E m`.
  have hcover : Finset.range T ⊆ (Finset.range (M + 1)).biUnion E := by
    intro t ht
    obtain ⟨m, hm, htm⟩ := hmem_some t ht
    have hm_ne : m ∈ nonEmptyEpochs :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ⟨t, htm⟩⟩
    have hm_le_M : m ≤ M := Finset.le_max' nonEmptyEpochs m hm_ne
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_M), htm⟩
  have hdisj_E : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) E := by
    intro m₁ _ m₂ _ hne
    change Disjoint (E m₁) (E m₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hp1 := (Finset.mem_filter.mp ht₁).2
    have hp2 := (Finset.mem_filter.mp ht₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (4 : ℚ) ^ (m₁ + 1) ≤ (4 : ℚ) ^ m₂ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [hp1.2, hp2.1]
    · have hpow : (4 : ℚ) ^ (m₂ + 1) ≤ (4 : ℚ) ^ m₁ :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith [hp2.2, hp1.1]
  have htotal_le : ∑ t ∈ Finset.range T, w t / r t ≤ 28 * (2 : ℚ) ^ M := by
    calc ∑ t ∈ Finset.range T, w t / r t
        ≤ ∑ t ∈ (Finset.range (M + 1)).biUnion E, w t / r t :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover
            fun t _ _ => div_nonneg (hw t).1 (hr_pos t).le
      _ = ∑ m ∈ Finset.range (M + 1), ∑ t ∈ E m, w t / r t :=
          Finset.sum_biUnion hdisj_E
      _ ≤ ∑ m ∈ Finset.range (M + 1), 14 * (2 : ℚ) ^ m :=
          Finset.sum_le_sum fun m _ => hepoch_le m
      _ = 14 * ∑ m ∈ Finset.range (M + 1), (2 : ℚ) ^ m := by rw [← Finset.mul_sum]
      _ = 14 * ((2 : ℚ) ^ (M + 1) - 1) := by rw [sum_pow_two_range_rat (M + 1)]
      _ ≤ 28 * (2 : ℚ) ^ M := by rw [pow_succ]; linarith
  have hsq : (∑ t ∈ Finset.range T, w t / r t) ^ 2 ≤ (28 * (2 : ℚ) ^ M) ^ 2 := by
    have : (0 : ℚ) ≤ 28 * (2 : ℚ) ^ M := by positivity
    nlinarith
  have h4M_eq : (28 * (2 : ℚ) ^ M) ^ 2 = 784 * (4 : ℚ) ^ M := by
    have h4m : (4 : ℚ) ^ M = ((2 : ℚ) ^ M) ^ 2 := by
      rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
    rw [h4m]; ring
  linarith

end EllipticalPotential

/-! ### Flagship Sublinear Episodic `Infra-UCB` Regret over `ℚ` -/

/-- **FLAGSHIP SUBLINEAR EPISODIC `Infra-UCB` REGRET THEOREM (`episodic_infraUCB_regret_rat`)**:
Purely over `ℚ` (ZERO `ℝ`, ZERO `log`, ZERO `Real.sqrt`), for ANY finite Knightian MDP class
`M : Θ → EpiMDP S A` with horizon `H ≥ 1`, reward range `[rewLo, rewHi]` (`D := rewHi - rewLo`),
true parameter `θStar`, and confidence sets `ConfSet t` retaining `θStar` with `1 / √(W_t + H)`
confidence radii at confidence parameter `δ₀ > 0`:
Let `π t := epiInfraUCBPolicy M H s₀ (ConfSet t)` and
`cumRegret := ∑ t < T, (epiOptVal (M θStar) H s₀ - epiVal (M θStar) (π t) H s₀)`.
Setting `C_conf := 2 * D * ratCeilSqrt (1 / (4 * δ₀)) + H * D * ratCeilSqrt (|S| / δ₀)`:
1. **Exact Squared `ℚ` Bound** (zero `ratCeilSqrt` slack on `T`):
   `cumRegret ^ 2 ≤ 784 * C_conf ^ 2 * |S| * |A| * H * (T + |S| * |A|)`
   (yielding `O(H ^ (3/2) * D * |S| * √(|A| * T / δ₀))` ≤ `O(H ^ 2 * D * |S| * √(|A| * T / δ₀))`);
2. **Explicit `ratCeilSqrt` Linear Bound**:
   `cumRegret ≤ 28 * C_conf * ratCeilSqrt (|S| * |A| * H * (T + |S| * |A|))`;
3. **Explicit Finite-`T` Vanishing Average Regret**:
   for every `η > 0` and every `T > 0` with
   `784 * C_conf ^ 2 * |S| * |A| * H * (1 + |S| * |A|) / η ^ 2 ≤ T`,
   `cumRegret / T ≤ η`! -/
theorem episodic_infraUCB_regret_rat [Nonempty S] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq A]
    (M : Θ → EpiMDP S A) {H : ℕ} (hH : 1 ≤ H) (s₀ : S)
    (θStar : Θ) (ConfSet : ℕ → Finset Θ)
    {rewLo rewHi δ₀ : ℚ}
    (hspan : ∀ θ, (M θ).rewHi - (M θ).rewLo ≤ rewHi - rewLo)
    (T : ℕ)
    (hret : ∀ t < T, θStar ∈ ConfSet t)
    (hconfR : ∀ t < T, ∀ θ ∈ ConfSet t, ∀ s a,
      |(M θ).rew s a - (M θStar).rew s a| ≤
        2 * (rewHi - rewLo) * ratCeilSqrt (1 / (4 * δ₀)) /
          ratFloorSqrt ((∑ j ∈ Finset.range t,
            totalOcc (M θStar) (epiInfraUCBPolicy M H s₀ (ConfSet j)) s₀ s a) + (H : ℚ)))
    (hconfP : ∀ t < T, ∀ θ ∈ ConfSet t, ∀ s a,
      ∑ s' : S, |(M θ).trans s a s' - (M θStar).trans s a s'| ≤
        2 * ratCeilSqrt ((Fintype.card S : ℚ) / δ₀) /
          ratFloorSqrt ((∑ j ∈ Finset.range t,
            totalOcc (M θStar) (epiInfraUCBPolicy M H s₀ (ConfSet j)) s₀ s a) + (H : ℚ))) :
    let π := fun t => epiInfraUCBPolicy M H s₀ (ConfSet t)
    let cumRegret :=
      ∑ t ∈ Finset.range T, (epiOptVal (M θStar) H s₀ - epiVal (M θStar) (π t) H s₀)
    let D := rewHi - rewLo
    let C_conf := 2 * D * ratCeilSqrt (1 / (4 * δ₀)) +
      (H : ℚ) * D * ratCeilSqrt ((Fintype.card S : ℚ) / δ₀)
    let SA := (Fintype.card S : ℚ) * (Fintype.card A : ℚ)
    cumRegret ^ 2 ≤ 784 * C_conf ^ 2 * SA * (H : ℚ) * ((T : ℚ) + SA) ∧
    cumRegret ≤ 28 * C_conf * ratCeilSqrt (SA * (H : ℚ) * ((T : ℚ) + SA)) ∧
    (∀ η : ℚ, 0 < η → 0 < T →
      784 * C_conf ^ 2 * SA * (H : ℚ) * (1 + SA) / η ^ 2 ≤ (T : ℚ) →
      cumRegret / (T : ℚ) ≤ η) := by
  intro π cumRegret D C_conf SA
  have hHq_ge1 : (1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
  have hD_nn : 0 ≤ D := le_trans (sub_nonneg.mpr (M θStar).rewLo_le_rewHi) (hspan θStar)
  have hC_nn : 0 ≤ C_conf := by
    dsimp only [C_conf]
    have h1 := (ratCeilSqrt_pos (1 / (4 * δ₀))).le
    have h2 := (ratCeilSqrt_pos ((Fintype.card S : ℚ) / δ₀)).le
    have hHnn : (0 : ℚ) ≤ (H : ℚ) := by positivity
    nlinarith [mul_nonneg hD_nn h1, mul_nonneg (mul_nonneg hHnn hD_nn) h2]
  have hreg_nn : 0 ≤ cumRegret :=
    Finset.sum_nonneg fun t _ => sub_nonneg.mpr (epiOptVal_ge_epiVal (M θStar) (π t) le_rfl s₀)
  let w : S → A → ℕ → ℚ := fun s a t => totalOcc (M θStar) (π t) s₀ s a
  let r : S → A → ℕ → ℚ := fun s a t =>
    ratFloorSqrt ((∑ j ∈ Finset.range t, w s a j) + (H : ℚ))
  -- Step 1: Per-episode optimism + occupancy-weighted simulation bound.
  have hstep_reg : ∀ t ∈ Finset.range T,
      epiOptVal (M θStar) H s₀ - epiVal (M θStar) (π t) H s₀ ≤
        C_conf * ∑ sa : S × A, w sa.1 sa.2 t / r sa.1 sa.2 t := by
    intro t ht
    have htT : t < T := Finset.mem_range.mp ht
    obtain ⟨θHat, hθHat_mem, _, hopt_diff, _⟩ :=
      epiInfraUCB_optimistic M H s₀ (hret t htT)
    have hsim := (episodic_simulation_occupancy_rat (M θStar) (M θHat) (π t) s₀).2
    have habs_symm :
        epiVal (M θHat) (π t) H s₀ - epiVal (M θStar) (π t) H s₀ ≤
          |epiVal (M θStar) (π t) H s₀ - epiVal (M θHat) (π t) H s₀| := by
      have h1 := le_abs_self (epiVal (M θHat) (π t) H s₀ - epiVal (M θStar) (π t) H s₀)
      rwa [abs_sub_comm] at h1
    have hbound_sa :
        ∑ s : S, ∑ a : A, totalOcc (M θStar) (π t) s₀ s a *
          (|(M θStar).rew s a - (M θHat).rew s a| +
            ((H : ℚ) * ((M θHat).rewHi - (M θHat).rewLo) / 2) *
              ∑ s' : S, |(M θStar).trans s a s' - (M θHat).trans s a s'|) ≤
        C_conf * ∑ sa : S × A, w sa.1 sa.2 t / r sa.1 sa.2 t := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hR_sa := hconfR t htT θHat hθHat_mem s a
      have hP_sa := hconfP t htT θHat hθHat_mem s a
      rw [abs_sub_comm] at hR_sa
      have hP_symm :
          ∑ s' : S, |(M θStar).trans s a s' - (M θHat).trans s a s'| =
            ∑ s' : S, |(M θHat).trans s a s' - (M θStar).trans s a s'| :=
        Finset.sum_congr rfl fun s' _ => abs_sub_comm _ _
      rw [hP_symm]
      have hr_pos : 0 < r s a t := by
        dsimp only [r]
        refine ratFloorSqrt_pos ?_
        have hWnn : 0 ≤ ∑ j ∈ Finset.range t, w s a j :=
          Finset.sum_nonneg fun j _ => totalOcc_nonneg (M θStar) (π j) s₀ s a
        linarith
      have hspan_hat : (M θHat).rewHi - (M θHat).rewLo ≤ D := hspan θHat
      have hspan_hat_nn : 0 ≤ (M θHat).rewHi - (M θHat).rewLo :=
        sub_nonneg.mpr (M θHat).rewLo_le_rewHi
      have hcoef :
          ((H : ℚ) * ((M θHat).rewHi - (M θHat).rewLo) / 2) *
            ∑ s' : S, |(M θHat).trans s a s' - (M θStar).trans s a s'| ≤
          (H : ℚ) * D * ratCeilSqrt ((Fintype.card S : ℚ) / δ₀) / r s a t := by
        have h1 :
            ((H : ℚ) * ((M θHat).rewHi - (M θHat).rewLo) / 2) ≤ (H : ℚ) * D / 2 := by
          have := mul_le_mul_of_nonneg_left hspan_hat (Nat.cast_nonneg H)
          linarith
        have h2 := mul_le_mul h1 hP_sa
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        have h3 :
            ((H : ℚ) * D / 2) * (2 * ratCeilSqrt ((Fintype.card S : ℚ) / δ₀) / r s a t) =
              (H : ℚ) * D * ratCeilSqrt ((Fintype.card S : ℚ) / δ₀) / r s a t := by ring
        linarith
      have htot_sa :
          |(M θStar).rew s a - (M θHat).rew s a| +
            ((H : ℚ) * ((M θHat).rewHi - (M θHat).rewLo) / 2) *
              ∑ s' : S, |(M θHat).trans s a s' - (M θStar).trans s a s'| ≤
          C_conf / r s a t := by
        dsimp only [C_conf, D]
        have hadd :
            2 * (rewHi - rewLo) * ratCeilSqrt (1 / (4 * δ₀)) / r s a t +
              (H : ℚ) * (rewHi - rewLo) * ratCeilSqrt ((Fintype.card S : ℚ) / δ₀) / r s a t =
            (2 * (rewHi - rewLo) * ratCeilSqrt (1 / (4 * δ₀)) +
              (H : ℚ) * (rewHi - rewLo) * ratCeilSqrt ((Fintype.card S : ℚ) / δ₀)) / r s a t := by
          ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left htot_sa (totalOcc_nonneg (M θStar) (π t) s₀ s a)
      have hrew : totalOcc (M θStar) (π t) s₀ s a * (C_conf / r s a t) =
          C_conf * (w s a t / r s a t) := by
        dsimp only [w]; ring
      linarith
    exact le_trans hopt_diff (le_trans habs_symm (le_trans hsim hbound_sa))
  -- Step 2: Sum over `t < T`, swap sums, apply Cauchy-Schwarz + Base-4 Elliptical Lemma.
  set U : ℚ := ∑ sa : S × A, ∑ t ∈ Finset.range T, w sa.1 sa.2 t / r sa.1 sa.2 t
  have hU_nn : 0 ≤ U :=
    Finset.sum_nonneg fun sa _ => Finset.sum_nonneg fun t _ =>
      div_nonneg (totalOcc_nonneg (M θStar) (π t) s₀ sa.1 sa.2)
        (ratFloorSqrt_pos (by
          have : 0 ≤ ∑ j ∈ Finset.range t, w sa.1 sa.2 j :=
            Finset.sum_nonneg fun j _ => totalOcc_nonneg (M θStar) (π j) s₀ sa.1 sa.2
          linarith)).le
  have hreg_le_CU : cumRegret ≤ C_conf * U := by
    calc cumRegret
        ≤ ∑ t ∈ Finset.range T, C_conf * ∑ sa : S × A, w sa.1 sa.2 t / r sa.1 sa.2 t :=
          Finset.sum_le_sum hstep_reg
      _ = C_conf * ∑ t ∈ Finset.range T, ∑ sa : S × A, w sa.1 sa.2 t / r sa.1 sa.2 t := by
          rw [← Finset.mul_sum]
      _ = C_conf * U := by rw [Finset.sum_comm]
  have hU_sq : U ^ 2 ≤ 784 * SA * (H : ℚ) * ((T : ℚ) + SA) := by
    have hcs := sq_sum_le_card_mul_sum_sq_rat
      (fun sa : S × A => ∑ t ∈ Finset.range T, w sa.1 sa.2 t / r sa.1 sa.2 t)
    have hcard_prod : (Fintype.card (S × A) : ℚ) = SA := by
      rw [Fintype.card_prod]; push_cast; rfl
    rw [hcard_prod] at hcs
    have hellip : ∀ sa : S × A,
        (∑ t ∈ Finset.range T, w sa.1 sa.2 t / r sa.1 sa.2 t) ^ 2 ≤
          784 * ((∑ t ∈ Finset.range T, w sa.1 sa.2 t) + (H : ℚ)) := fun sa =>
      base4_elliptical_sum_sq_le_rat hHq_ge1 (w sa.1 sa.2) (r sa.1 sa.2)
        (fun t => ⟨totalOcc_nonneg (M θStar) (π t) s₀ sa.1 sa.2,
          totalOcc_le_horizon (M θStar) (π t) s₀ sa.1 sa.2⟩)
        (fun t => ratFloorSqrt_pos (by
          have : 0 ≤ ∑ j ∈ Finset.range t, w sa.1 sa.2 j :=
            Finset.sum_nonneg fun j _ => totalOcc_nonneg (M θStar) (π j) s₀ sa.1 sa.2
          linarith))
        (fun t => le_four_mul_ratFloorSqrt_sq (by
          have : 0 ≤ ∑ j ∈ Finset.range t, w sa.1 sa.2 j :=
            Finset.sum_nonneg fun j _ => totalOcc_nonneg (M θStar) (π j) s₀ sa.1 sa.2
          linarith))
        T
    have hsum_occ :
        ∑ sa : S × A, ((∑ t ∈ Finset.range T, w sa.1 sa.2 t) + (H : ℚ)) =
          (H : ℚ) * ((T : ℚ) + SA) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod,
        Finset.sum_comm]
      have htot :
          ∑ t ∈ Finset.range T, ∑ sa : S × A, w sa.1 sa.2 t = (T : ℚ) * (H : ℚ) := by
        calc ∑ t ∈ Finset.range T, ∑ sa : S × A, w sa.1 sa.2 t
            = ∑ t ∈ Finset.range T, ∑ s : S, ∑ a : A, totalOcc (M θStar) (π t) s₀ s a :=
              Finset.sum_congr rfl fun t _ => Fintype.sum_prod_type _
          _ = ∑ _t ∈ Finset.range T, (H : ℚ) :=
              Finset.sum_congr rfl fun t _ => totalOcc_sum_eq_horizon (M θStar) (π t) s₀
          _ = (T : ℚ) * (H : ℚ) := by simp
      rw [htot]
      ring
    have hSAnn : 0 ≤ SA := by dsimp only [SA]; positivity
    calc U ^ 2
        ≤ SA * ∑ sa : S × A, (∑ t ∈ Finset.range T, w sa.1 sa.2 t / r sa.1 sa.2 t) ^ 2 := hcs
      _ ≤ SA * ∑ sa : S × A, 784 * ((∑ t ∈ Finset.range T, w sa.1 sa.2 t) + (H : ℚ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sa _ => hellip sa) hSAnn
      _ = 784 * SA * ∑ sa : S × A, ((∑ t ∈ Finset.range T, w sa.1 sa.2 t) + (H : ℚ)) := by
          rw [← Finset.mul_sum]; ring
      _ = 784 * SA * (H : ℚ) * ((T : ℚ) + SA) := by rw [hsum_occ]; ring
  have hsq_bound :
      cumRegret ^ 2 ≤ 784 * C_conf ^ 2 * SA * (H : ℚ) * ((T : ℚ) + SA) := by
    have h1 : cumRegret ^ 2 ≤ (C_conf * U) ^ 2 := by
      have : 0 ≤ C_conf * U := mul_nonneg hC_nn hU_nn
      nlinarith
    have h2 : (C_conf * U) ^ 2 = C_conf ^ 2 * U ^ 2 := by ring
    have h3 : C_conf ^ 2 * U ^ 2 ≤ C_conf ^ 2 * (784 * SA * (H : ℚ) * ((T : ℚ) + SA)) :=
      mul_le_mul_of_nonneg_left hU_sq (sq_nonneg C_conf)
    linarith
  have hlin_bound :
      cumRegret ≤ 28 * C_conf * ratCeilSqrt (SA * (H : ℚ) * ((T : ℚ) + SA)) := by
    have hceil := le_ratCeilSqrt_sq (SA * (H : ℚ) * ((T : ℚ) + SA))
    have hsq_rhs :
        cumRegret ^ 2 ≤ (28 * C_conf * ratCeilSqrt (SA * (H : ℚ) * ((T : ℚ) + SA))) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℚ) ≤ 784 * C_conf ^ 2)
      have heq :
          784 * C_conf ^ 2 * (ratCeilSqrt (SA * (H : ℚ) * ((T : ℚ) + SA))) ^ 2 =
            (28 * C_conf * ratCeilSqrt (SA * (H : ℚ) * ((T : ℚ) + SA))) ^ 2 := by ring
      linarith
    have hrhs_nn : 0 ≤ 28 * C_conf * ratCeilSqrt (SA * (H : ℚ) * ((T : ℚ) + SA)) :=
      mul_nonneg (mul_nonneg (by norm_num) hC_nn) (ratCeilSqrt_pos _).le
    nlinarith
  refine ⟨hsq_bound, hlin_bound, fun η hη hTpos hT => ?_⟩
  have hTq : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hTpos
  have hTge1 : (1 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hTpos
  have hSAnn : 0 ≤ SA := by dsimp only [SA]; positivity
  have hTSA : (T : ℚ) + SA ≤ (T : ℚ) * (1 + SA) := by nlinarith
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hmul : 784 * C_conf ^ 2 * SA * (H : ℚ) * (1 + SA) ≤ (T : ℚ) * η ^ 2 := by
    have := (div_le_iff₀ hη2).mp hT
    linarith
  have hreg_sq_le : cumRegret ^ 2 ≤ ((T : ℚ) * η) ^ 2 := by
    have h1 :
        784 * C_conf ^ 2 * SA * (H : ℚ) * ((T : ℚ) + SA) ≤
          784 * C_conf ^ 2 * SA * (H : ℚ) * ((T : ℚ) * (1 + SA)) :=
      mul_le_mul_of_nonneg_left hTSA (by positivity)
    have h2 :
        784 * C_conf ^ 2 * SA * (H : ℚ) * ((T : ℚ) * (1 + SA)) =
          (784 * C_conf ^ 2 * SA * (H : ℚ) * (1 + SA)) * (T : ℚ) := by ring
    have h3 :
        (784 * C_conf ^ 2 * SA * (H : ℚ) * (1 + SA)) * (T : ℚ) ≤ ((T : ℚ) * η ^ 2) * (T : ℚ) :=
      mul_le_mul_of_nonneg_right hmul hTq.le
    have h4 : ((T : ℚ) * η ^ 2) * (T : ℚ) = ((T : ℚ) * η) ^ 2 := by ring
    linarith
  have hreg_le : cumRegret ≤ (T : ℚ) * η := by
    have : 0 ≤ (T : ℚ) * η := mul_nonneg hTq.le hη.le
    nlinarith
  exact (div_le_iff₀ hTq).mpr (by linarith)

end StochasticInfraUCB

/-! ## §3 Multi-Step Risk-Budgeted Safe Exploration & `infraUpdate` Safety Monotonicity -/

section SafeEpisodicExploration

variable {Θ S A : Type} [Fintype S]

/-- Worst-case pessimistic shortfall of policy `π` relative to safe baseline value `v_safe`
under confidence set `C`: `max 0 (v_safe - epiPessVal M H s₀ C π)`. -/
def safeEpisodicDebit (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (C : Finset Θ)
    (v_safe : ℚ) (π : EpiPolicy H S A) : ℚ :=
  max 0 (v_safe - epiPessVal M H s₀ C π)

theorem safeEpisodicDebit_nonneg (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (C : Finset Θ)
    (v_safe : ℚ) (π : EpiPolicy H S A) :
    0 ≤ safeEpisodicDebit M H s₀ C v_safe π :=
  le_max_left _ _

/-- Remaining risk budget trajectory `R_t` for `safeEpisodicExplore`, deducting the worst-case
pessimistic debit whenever `epiInfraUCBPolicy` is executed and `0` on safe-baseline fallback. -/
noncomputable def safeEpisodicRem [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (v_safe R₀ : ℚ) : ℕ → ℚ
  | 0 => R₀
  | t + 1 =>
    let R := safeEpisodicRem M H s₀ ConfSet v_safe R₀ t
    let d := safeEpisodicDebit M H s₀ (ConfSet t) v_safe
      (epiInfraUCBPolicy M H s₀ (ConfSet t))
    if d ≤ R then R - d else R

/-- **Multi-Step Risk-Budgeted Safe Exploration Policy (`safeEpisodicExplore`)**:
At episode `t`, plays `π_ucb := epiInfraUCBPolicy M H s₀ (ConfSet t)` whenever remaining risk
budget `R_t` covers its worst-case pessimistic shortfall
`max 0 (v_safe - epiPessVal M H s₀ (ConfSet t) π_ucb)`, and otherwise falls back to `π_safe`! -/
noncomputable def safeEpisodicExplore [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (π_safe : EpiPolicy H S A) (v_safe R₀ : ℚ) (t : ℕ) : EpiPolicy H S A :=
  let π_ucb := epiInfraUCBPolicy M H s₀ (ConfSet t)
  if safeEpisodicDebit M H s₀ (ConfSet t) v_safe π_ucb ≤
      safeEpisodicRem M H s₀ ConfSet v_safe R₀ t then
    π_ucb
  else π_safe

/-- Realized budget debit deducted on episode `t` by `safeEpisodicExplore`. -/
noncomputable def safeEpisodicSpent [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (v_safe R₀ : ℚ) (t : ℕ) : ℚ :=
  let d := safeEpisodicDebit M H s₀ (ConfSet t) v_safe
    (epiInfraUCBPolicy M H s₀ (ConfSet t))
  if d ≤ safeEpisodicRem M H s₀ ConfSet v_safe R₀ t then d else 0

theorem safeEpisodicRem_conservation [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (v_safe R₀ : ℚ) (T : ℕ) :
    safeEpisodicRem M H s₀ ConfSet v_safe R₀ T +
      ∑ t ∈ Finset.range T, safeEpisodicSpent M H s₀ ConfSet v_safe R₀ t = R₀ := by
  induction T with
  | zero => simp [safeEpisodicRem]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    set R := safeEpisodicRem M H s₀ ConfSet v_safe R₀ T
    set d := safeEpisodicDebit M H s₀ (ConfSet T) v_safe
      (epiInfraUCBPolicy M H s₀ (ConfSet T))
    change (if d ≤ R then R - d else R) +
      ((∑ t ∈ Finset.range T, safeEpisodicSpent M H s₀ ConfSet v_safe R₀ t) +
        (if d ≤ R then d else 0)) = R₀
    split_ifs <;> linarith

theorem safeEpisodicRem_nonneg [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (v_safe R₀ : ℚ) (hR₀ : 0 ≤ R₀) :
    ∀ t : ℕ, 0 ≤ safeEpisodicRem M H s₀ ConfSet v_safe R₀ t
  | 0 => hR₀
  | t + 1 => by
    have ih := safeEpisodicRem_nonneg M H s₀ ConfSet v_safe R₀ hR₀ t
    unfold safeEpisodicRem
    dsimp only
    split_ifs with h <;> linarith

/-- **Theorem 3.1 — Hard Episodic Safety Floor (`safeEpisodicExplore_safety_floor_rat`)**:
Whenever `0 ≤ R₀`, `θStar ∈ ConfSet t` for all `t < T`, and `v_safe ≤ epiVal (M θStar) π_safe H s₀`:
1. Remaining risk budget NEVER goes negative (`0 ≤ R_t` for all `t`);
2. Cumulative expected episodic value NEVER falls below `T * v_safe - R₀`:
   `(T : ℚ) * v_safe - R₀ ≤`
   `∑ t ∈ Finset.range T, epiVal (M θStar) (safeEpisodicExplore ... t) H s₀`! -/
theorem safeEpisodicExplore_safety_floor_rat [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (π_safe : EpiPolicy H S A) (v_safe R₀ : ℚ) (hR₀ : 0 ≤ R₀)
    (θStar : Θ) (T : ℕ)
    (hret : ∀ t < T, θStar ∈ ConfSet t)
    (hsafe : v_safe ≤ epiVal (M θStar) π_safe H s₀) :
    (∀ t : ℕ, 0 ≤ safeEpisodicRem M H s₀ ConfSet v_safe R₀ t) ∧
    (T : ℚ) * v_safe - R₀ ≤
      ∑ t ∈ Finset.range T,
        epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀ := by
  refine ⟨safeEpisodicRem_nonneg M H s₀ ConfSet v_safe R₀ hR₀, ?_⟩
  have hstep : ∀ t ∈ Finset.range T,
      v_safe - epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀ ≤
        safeEpisodicSpent M H s₀ ConfSet v_safe R₀ t := by
    intro t ht
    have hθt := hret t (Finset.mem_range.mp ht)
    unfold safeEpisodicExplore safeEpisodicSpent
    dsimp only
    split_ifs with hcond
    · have hpess := epiPessVal_le M H s₀ hθt (epiInfraUCBPolicy M H s₀ (ConfSet t))
      have hmax : v_safe - epiPessVal M H s₀ (ConfSet t) (epiInfraUCBPolicy M H s₀ (ConfSet t)) ≤
          safeEpisodicDebit M H s₀ (ConfSet t) v_safe (epiInfraUCBPolicy M H s₀ (ConfSet t)) :=
        le_max_right _ _
      linarith
    · linarith
  have hsum_le :
      (T : ℚ) * v_safe -
        ∑ t ∈ Finset.range T,
          epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀ ≤
      ∑ t ∈ Finset.range T, safeEpisodicSpent M H s₀ ConfSet v_safe R₀ t := by
    have hrew :
        (T : ℚ) * v_safe -
          ∑ t ∈ Finset.range T,
            epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀ =
        ∑ t ∈ Finset.range T,
          (v_safe -
            epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hrew]
    exact Finset.sum_le_sum hstep
  have hcons := safeEpisodicRem_conservation M H s₀ ConfSet v_safe R₀ T
  have hremT := safeEpisodicRem_nonneg M H s₀ ConfSet v_safe R₀ hR₀ T
  linarith

/-- **Theorem 3.2 — Sufficient Budget Unlocks Optimality
(`safeEpisodicExplore_unlocks_optimal_rat`)**:
Whenever the initial risk budget `R₀` covers the total pessimistic exploration debit across `T`
episodes (`∑ t < T, safeEpisodicDebit ... (π_ucb t) ≤ R₀`), `safeEpisodicExplore`:
1. **Agrees identically with `epiInfraUCBPolicy`** on every episode `t < T`;
2. Achieves the **exact same cumulative episodic regret** as `epiInfraUCBPolicy`; AND
3. Whenever `θStar ∈ ConfSet t` and `v_safe ≤ epiVal (M θStar) π_safe H s₀`, **simultaneously
   preserves the hard safety floor** `(T : ℚ) * v_safe - R₀ ≤ ∑_{t < T} epiVal (M θ*) π_t H s₀`! -/
theorem safeEpisodicExplore_unlocks_optimal_rat [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (π_safe : EpiPolicy H S A) (v_safe R₀ : ℚ) (θStar : Θ) (T : ℕ)
    (hbudget :
      ∑ t ∈ Finset.range T,
        safeEpisodicDebit M H s₀ (ConfSet t) v_safe (epiInfraUCBPolicy M H s₀ (ConfSet t)) ≤ R₀)
    (hret : ∀ t < T, θStar ∈ ConfSet t)
    (hsafe : v_safe ≤ epiVal (M θStar) π_safe H s₀) :
    (∀ t < T,
      safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t =
        epiInfraUCBPolicy M H s₀ (ConfSet t)) ∧
    (∑ t ∈ Finset.range T,
      (epiOptVal (M θStar) H s₀ -
        epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀) =
     ∑ t ∈ Finset.range T,
      (epiOptVal (M θStar) H s₀ -
        epiVal (M θStar) (epiInfraUCBPolicy M H s₀ (ConfSet t)) H s₀)) ∧
    (T : ℚ) * v_safe - R₀ ≤
      ∑ t ∈ Finset.range T,
        epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀ := by
  let d : ℕ → ℚ := fun t =>
    safeEpisodicDebit M H s₀ (ConfSet t) v_safe (epiInfraUCBPolicy M H s₀ (ConfSet t))
  have hd_nn : ∀ t, 0 ≤ d t := fun t => safeEpisodicDebit_nonneg ..
  have hR₀_nn : 0 ≤ R₀ := le_trans (Finset.sum_nonneg fun t _ => hd_nn t) hbudget
  have hrem_eq : ∀ n ≤ T,
      safeEpisodicRem M H s₀ ConfSet v_safe R₀ n = R₀ - ∑ j ∈ Finset.range n, d j := by
    intro n
    induction n with
    | zero => intro _; simp [safeEpisodicRem]
    | succ n ih =>
      intro hn
      have ihn := ih (Nat.le_of_succ_le hn)
      have hsum_le : (∑ j ∈ Finset.range n, d j) + d n ≤ R₀ := by
        rw [← Finset.sum_range_succ]
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => hd_nn j)
          hbudget
      have hcond : d n ≤ safeEpisodicRem M H s₀ ConfSet v_safe R₀ n := by linarith
      unfold safeEpisodicRem
      dsimp only
      change (if d n ≤ safeEpisodicRem M H s₀ ConfSet v_safe R₀ n then
        safeEpisodicRem M H s₀ ConfSet v_safe R₀ n - d n else
        safeEpisodicRem M H s₀ ConfSet v_safe R₀ n) = R₀ - ∑ j ∈ Finset.range (n + 1), d j
      simp only [hcond, ↓reduceIte]
      rw [ihn, Finset.sum_range_succ]
      ring
  have hagree : ∀ t < T,
      safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t =
        epiInfraUCBPolicy M H s₀ (ConfSet t) := by
    intro t ht
    have hremt := hrem_eq t ht.le
    have hsum_le : (∑ j ∈ Finset.range t, d j) + d t ≤ R₀ := by
      rw [← Finset.sum_range_succ]
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun j _ _ => hd_nn j)
        hbudget
    have hcond : d t ≤ safeEpisodicRem M H s₀ ConfSet v_safe R₀ t := by linarith
    unfold safeEpisodicExplore
    dsimp only
    change (if d t ≤ safeEpisodicRem M H s₀ ConfSet v_safe R₀ t then
      epiInfraUCBPolicy M H s₀ (ConfSet t) else π_safe) = _
    simp only [hcond, ↓reduceIte]
  have hreg_eq :
      ∑ t ∈ Finset.range T,
        (epiOptVal (M θStar) H s₀ -
          epiVal (M θStar) (safeEpisodicExplore M H s₀ ConfSet π_safe v_safe R₀ t) H s₀) =
      ∑ t ∈ Finset.range T,
        (epiOptVal (M θStar) H s₀ -
          epiVal (M θStar) (epiInfraUCBPolicy M H s₀ (ConfSet t)) H s₀) :=
    Finset.sum_congr rfl fun t ht => by rw [hagree t (Finset.mem_range.mp ht)]
  exact ⟨hagree, hreg_eq,
    (safeEpisodicExplore_safety_floor_rat M H s₀ ConfSet π_safe v_safe R₀ hR₀_nn θStar T
      hret hsafe).2⟩

/-- **Corollary (`safeEpisodicDebit_le_credal_diameter`)**:
Whenever `θStar ∈ C` and `v_safe ≤ epiOptVal (M θStar) H s₀`, the pessimistic exploration debit
of `π_ucb := epiInfraUCBPolicy M H s₀ C` is bounded by the credal model diameter
`epiUcbVal M H s₀ C π_ucb - epiPessVal M H s₀ C π_ucb`! -/
theorem safeEpisodicDebit_le_credal_diameter [DecidableEq S] [Fintype A] [Nonempty A]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) {C : Finset Θ} {θStar : Θ}
    (hθ : θStar ∈ C) {v_safe : ℚ} (hv : v_safe ≤ epiOptVal (M θStar) H s₀) :
    let π_ucb := epiInfraUCBPolicy M H s₀ C
    safeEpisodicDebit M H s₀ C v_safe π_ucb ≤
      epiUcbVal M H s₀ C π_ucb - epiPessVal M H s₀ C π_ucb := by
  intro π_ucb
  obtain ⟨θHat, hθHat_mem, hopt_le, _, _⟩ := epiInfraUCB_optimistic M H s₀ hθ
  have hucb_ge : epiVal (M θHat) π_ucb H s₀ ≤ epiUcbVal M H s₀ C π_ucb :=
    le_epiUcbVal M H s₀ hθHat_mem π_ucb
  have hpess_le_ucb : epiPessVal M H s₀ C π_ucb ≤ epiUcbVal M H s₀ C π_ucb :=
    le_trans (epiPessVal_le M H s₀ hθ π_ucb) (le_epiUcbVal M H s₀ hθ π_ucb)
  unfold safeEpisodicDebit
  exact max_le (by linarith) (by linarith)

/-! ### Direct Bridge to `InfraPOMDPLearning` & `infraUpdate` Safety Monotonicity -/

/-- Embed any nonempty finite hypothesis set `C : Finset Θ` as a full-ignorance `InfraDist Θ`
over the surviving hypotheses `θ ∈ C`. -/
def finsetInfraDist [Fintype Θ] [DecidableEq Θ] (C : Finset Θ) (hC : C.Nonempty) :
    InfraDist Θ where
  Idx := {θ : Θ // θ ∈ C}
  idxFintype := inferInstance
  idxNonempty := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  val i := AMeasure.dirac i.1

theorem finsetInfraDist_eval [Fintype Θ] [DecidableEq Θ] (C : Finset Θ) (hC : C.Nonempty)
    (f : Θ → ℚ) :
    (finsetInfraDist C hC).eval f = C.inf' hC f := by
  let _ : Nonempty {θ : Θ // θ ∈ C} := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  unfold InfraDist.eval finsetInfraDist
  dsimp only
  simp_rw [AMeasure.eval_dirac]
  apply le_antisymm
  · refine Finset.le_inf' hC f fun θ hθ => ?_
    exact finMin_le (fun i : {θ : Θ // θ ∈ C} => f i.1) ⟨θ, hθ⟩
  · refine le_finMin_iff.mpr fun i => ?_
    exact Finset.inf'_le f i.2

/-- Exact evaluation of `InfraDist.infraUpdate` on a finite hypothesis set `finsetInfraDist C hC`
with off-event ceiling `u_off` (`∀ θ ∈ C, ¬ E θ → C'.inf' f ≤ u_off θ`) and unit normalizer `Z = 1`:
conditioning via Kosoy's `infraUpdate` coincides identically with restricting the infimum to
`C' := C.filter E`! -/
theorem finsetInfraDist_infraUpdate_eq_filter [Fintype Θ] [DecidableEq Θ]
    (C : Finset Θ) (hC : C.Nonempty)
    (E : Θ → Prop) [DecidablePred E] (hCE : (C.filter E).Nonempty)
    (u_off f : Θ → ℚ) (hu : ∀ θ ∈ C, ¬ E θ → (C.filter E).inf' hCE f ≤ u_off θ) :
    ((finsetInfraDist C hC).infraUpdate E u_off 1 one_pos).eval f =
      (C.filter E).inf' hCE f := by
  have heval_i : ∀ i : {θ : Θ // θ ∈ C},
      (((finsetInfraDist C hC).infraUpdate E u_off 1 one_pos).val i).eval f =
        if E i.1 then f i.1 else u_off i.1 := by
    intro i
    unfold InfraDist.infraUpdate finsetInfraDist AMeasure.infraUpdate AMeasure.eval AMeasure.dirac
    dsimp only
    have hsum1 :
        ∑ e : Θ, (if E e then (if e = i.1 then (1 : ℚ) else 0) / 1 else 0) * f e =
          if E i.1 then f i.1 else 0 := by
      have hrew : ∀ e : Θ,
          (if E e then (if e = i.1 then (1 : ℚ) else 0) / 1 else 0) * f e =
            if e = i.1 then (if E i.1 then f i.1 else 0) else 0 := fun e => by
        by_cases he : e = i.1
        · subst he; split_ifs <;> simp
        · simp [he]
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' Finset.univ i.1]
      simp
    have hsum2 :
        ∑ e : Θ, (if E e then 0 else (if e = i.1 then (1 : ℚ) else 0) * u_off e) =
          if E i.1 then 0 else u_off i.1 := by
      have hrew : ∀ e : Θ,
          (if E e then 0 else (if e = i.1 then (1 : ℚ) else 0) * u_off e) =
            if e = i.1 then (if E i.1 then 0 else u_off i.1) else 0 := fun e => by
        by_cases he : e = i.1
        · subst he; split_ifs <;> simp
        · simp [he]
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' Finset.univ i.1]
      simp
    rw [hsum1, hsum2]
    split_ifs <;> ring
  let _ : Nonempty {θ : Θ // θ ∈ C} := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  change finMin (fun i : {θ : Θ // θ ∈ C} =>
      (((finsetInfraDist C hC).infraUpdate E u_off 1 one_pos).val i).eval f) =
    (C.filter E).inf' hCE f
  simp_rw [heval_i]
  apply le_antisymm
  · refine Finset.le_inf' hCE f fun θ hθ => ?_
    have hmem := Finset.mem_filter.mp hθ
    have hle := finMin_le (fun i : {θ : Θ // θ ∈ C} => if E i.1 then f i.1 else u_off i.1)
      ⟨θ, hmem.1⟩
    simp only [hmem.2, ↓reduceIte] at hle
    exact hle
  · refine le_finMin_iff.mpr fun i => ?_
    by_cases hEi : E i.1
    · simp only [hEi, ↓reduceIte]
      exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨i.2, hEi⟩)
    · simp only [hEi, ↓reduceIte]
      exact hu i.1 i.2 hEi

/-- **Theorem 3.3 — `infraUpdate` Safety-Floor Monotonicity (`infraUpdate_monotone_safety_floor`)**:
Bridging directly to `InfraPOMDPLearning` (`coupled_infraUpdate_chain_exact`) and
`InfraDist.infraUpdate`:
1. **Subset Monotonicity**: whenever `C' ⊆ C` with `hC' : C'.Nonempty`, for EVERY policy `π`,
   shrinking the Knightian hypothesis set **raises** the pessimistic safety floor
   `epiPessVal M H s₀ C π ≤ epiPessVal M H s₀ C' π` and **tightens** the optimistic upper bound
   `epiUcbVal M H s₀ C' π ≤ epiUcbVal M H s₀ C π`;
2. **Sequential `infraUpdate` Chain Consistency & Monotone Safety Floor**: conditioning
   `Θ₀ := finsetInfraDist C hC` sequentially on observations `E₁` then `E₂` with off-event ceiling
   `u_off` (`∀ θ ∈ C, epiUcbVal M H s₀ C π ≤ u_off θ`, e.g., `u_off _ = H * rewHi`) satisfies
   exact `coupled_infraUpdate_chain_exact` consistency and raises the pessimistic safety floor at
   EVERY step:
   `epiPessVal C π ≤ Θ₁.eval val_π = epiPessVal (C.filter E₁) π ≤`
   `Θ₂.eval val_π = epiPessVal ((C.filter E₁).filter E₂) π`! -/
theorem infraUpdate_monotone_safety_floor [Fintype Θ] [DecidableEq Θ]
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (π : EpiPolicy H S A)
    (C C' : Finset Θ) (hsub : C' ⊆ C) (hC' : C'.Nonempty)
    (E₁ E₂ : Θ → Prop) [DecidablePred E₁] [DecidablePred E₂]
    (hCE₁ : (C.filter E₁).Nonempty)
    (hCE₁₂ : ((C.filter E₁).filter E₂).Nonempty)
    (u_off : Θ → ℚ) (hu : ∀ θ ∈ C, epiUcbVal M H s₀ C π ≤ u_off θ) :
    let valFn : Θ → ℚ := fun θ => epiVal (M θ) π H s₀
    let hC : C.Nonempty := hC'.mono hsub
    let Θ₀ := finsetInfraDist C hC
    let Θ₁ := Θ₀.infraUpdate E₁ u_off 1 one_pos
    let Θ₂ := Θ₁.infraUpdate E₂ u_off 1 one_pos
    (epiPessVal M H s₀ C π ≤ epiPessVal M H s₀ C' π ∧
     epiUcbVal M H s₀ C' π ≤ epiUcbVal M H s₀ C π) ∧
    (Θ₀.eval valFn = epiPessVal M H s₀ C π ∧
     Θ₁.eval valFn = epiPessVal M H s₀ (C.filter E₁) π ∧
     Θ₂.eval valFn = epiPessVal M H s₀ ((C.filter E₁).filter E₂) π) ∧
    (epiPessVal M H s₀ C π ≤ epiPessVal M H s₀ (C.filter E₁) π ∧
     epiPessVal M H s₀ (C.filter E₁) π ≤ epiPessVal M H s₀ ((C.filter E₁).filter E₂) π) := by
  intro valFn hC Θ₀ Θ₁ Θ₂
  have hmono : ∀ {D₁ D₂ : Finset Θ}, D₂ ⊆ D₁ → D₂.Nonempty →
      epiPessVal M H s₀ D₁ π ≤ epiPessVal M H s₀ D₂ π ∧
      epiUcbVal M H s₀ D₂ π ≤ epiUcbVal M H s₀ D₁ π := by
    intro D₁ D₂ hDsub hD₂
    have hD₁ : D₁.Nonempty := hD₂.mono hDsub
    rw [epiPessVal_eq_inf' M H s₀ hD₁ π, epiPessVal_eq_inf' M H s₀ hD₂ π,
      epiUcbVal_eq_sup' M H s₀ hD₁ π, epiUcbVal_eq_sup' M H s₀ hD₂ π]
    constructor
    · exact Finset.le_inf' hD₂ valFn fun θ hθ => Finset.inf'_le valFn (hDsub hθ)
    · exact Finset.sup'_le hD₂ valFn fun θ hθ => Finset.le_sup' valFn (hDsub hθ)
  have hΘ₀ : Θ₀.eval valFn = epiPessVal M H s₀ C π := by
    rw [finsetInfraDist_eval, epiPessVal_eq_inf' M H s₀ hC π]
  have hu_ge_inf : ∀ {D : Finset Θ} (hD : D.Nonempty), D ⊆ C →
      ∀ θ ∈ C, D.inf' hD valFn ≤ u_off θ := by
    intro D hD hDsub θ hθ
    have ⟨θ₁, hθ₁⟩ := hD
    have h1 : D.inf' hD valFn ≤ valFn θ₁ := Finset.inf'_le valFn hθ₁
    have h2 : valFn θ₁ ≤ epiUcbVal M H s₀ C π := le_epiUcbVal M H s₀ (hDsub hθ₁) π
    exact le_trans (le_trans h1 h2) (hu θ hθ)
  have hΘ₁ : Θ₁.eval valFn = epiPessVal M H s₀ (C.filter E₁) π := by
    rw [epiPessVal_eq_inf' M H s₀ hCE₁ π]
    exact finsetInfraDist_infraUpdate_eq_filter C hC E₁ hCE₁ u_off valFn
      (fun θ hθ _ => hu_ge_inf hCE₁ (Finset.filter_subset _ _) θ hθ)
  have hΘ₂ : Θ₂.eval valFn = epiPessVal M H s₀ ((C.filter E₁).filter E₂) π := by
    let f' : Θ → ℚ := fun θ => if E₁ θ ∧ E₂ θ then valFn θ else u_off θ
    have hchain := coupled_infraUpdate_chain_exact Θ₀ E₁ E₂ u_off u_off f'
      (fun θ h1 => by simp [f', h1])
      (fun θ _ h2 => by simp [f', h2])
      1 1 one_pos one_pos
    have hcongr2 : Θ₂.eval f' = Θ₂.eval valFn := by
      unfold InfraDist.eval Θ₂ Θ₁ InfraDist.infraUpdate AMeasure.eval AMeasure.infraUpdate
      congr 1; funext i
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : E₁ e
      · by_cases h2 : E₂ e
        · simp [f', h1, h2]
        · simp [h2]
      · simp [h1]
    have hΘ₀_f' : Θ₀.eval f' = ((C.filter E₁).filter E₂).inf' hCE₁₂ valFn := by
      rw [finsetInfraDist_eval]
      apply le_antisymm
      · refine Finset.le_inf' hCE₁₂ valFn fun θ hθ => ?_
        have hmem := Finset.mem_filter.mp hθ
        have hmem1 := Finset.mem_filter.mp hmem.1
        have hle := Finset.inf'_le f' hmem1.1
        simp only [f', hmem1.2, hmem.2, and_self, ↓reduceIte] at hle
        exact hle
      · refine Finset.le_inf' hC f' fun θ hθ => ?_
        dsimp only [f']
        split_ifs with h12
        · exact Finset.inf'_le valFn
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hθ, h12.1⟩, h12.2⟩)
        · exact hu_ge_inf hCE₁₂
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)) θ hθ
    rw [epiPessVal_eq_inf' M H s₀ hCE₁₂ π, ← hΘ₀_f', hchain, one_mul, one_mul, hcongr2]
  have hstep1 := (hmono (Finset.filter_subset E₁ C) hCE₁).1
  have hstep2 := (hmono (Finset.filter_subset E₂ (C.filter E₁)) hCE₁₂).1
  exact ⟨hmono hsub hC', ⟨hΘ₀, hΘ₁, hΘ₂⟩, ⟨hstep1, hstep2⟩⟩

end SafeEpisodicExploration

/-! ## §4 Kernel-Verified Concrete Rational Benchmark (`bench_episodic_stochastic_infraUCB`) -/

section ConcreteBenchmark

/-- Concrete 2-step stochastic Knightian MDP (`doorMDP θ`) over `S = Bool`, `A = Bool`, `Θ = Bool`:
* States: `false` = Start Corridor, `true` = Treasure Room.
* Actions: `false` = Safe Corridor, `true` = Unknown Noisy Door.
* Models: `θ = true` has door success probability `p = 3/4`, `θ = false` has `p = 1/4`.
* Transitions:
  - `(false, false)` stays deterministically at `false`.
  - `(false, true)` reaches `true` w.p. `3/4` (`θ = true`) or `1/4` (`θ = false`), else `false`.
  - `(true, _)` stays deterministically at `true`.
* Rewards (`∈ [0, 1]`): `(false, false) ↦ 1/4`, `(false, true) ↦ 0`, `(true, _) ↦ 1`. -/
def doorMDP (θ : Bool) : EpiMDP Bool Bool where
  trans s a s' :=
    match s, a with
    | false, false => if s' = false then 1 else 0
    | false, true =>
      if s' = true then (if θ then 3 / 4 else 1 / 4) else (if θ then 1 / 4 else 3 / 4)
    | true, _ => if s' = true then 1 else 0
  trans_nonneg s a s' := by
    cases s <;> cases a <;> cases s' <;> cases θ <;> norm_num
  trans_sum_one s a := by
    cases s <;> cases a <;> cases θ <;> norm_num
  rew s a :=
    match s, a with
    | false, false => 1 / 4
    | false, true => 0
    | true, _ => 1
  rewLo := 0
  rewHi := 1
  rew_bounds s a := by
    cases s <;> cases a <;> norm_num

/-- Safe baseline 2-step policy: always take the Safe Corridor (`false`), earning `1/4 + 1/4 = 1/2`
deterministically under BOTH `θ = true` and `θ = false`. -/
def doorSafePolicy : EpiPolicy 2 Bool Bool :=
  fun _ _ => false

/-- Optimistic probe-and-collect 2-step policy: try the Unknown Noisy Door (`true`) at step 0,
then collect the safe reward (`false`) at step 1 (earning `1` in Treasure or `1/4` in Corridor):
expected value `13/16` under `θ = true` and `7/16` under `θ = false`. -/
def doorProbePolicy : EpiPolicy 2 Bool Bool :=
  fun i _ => if i.val = 0 then true else false

private theorem doorMDP_val_step1 (θ : Bool) (π : EpiPolicy 2 Bool Bool) (s : Bool) :
    epiVal (doorMDP θ) π 1 s = (doorMDP θ).rew s (π ⟨1, by omega⟩ s) := by
  rw [epiVal_succ (doorMDP θ) π (by omega) s]
  simp [epiVal_zero]

private theorem doorMDP_val_step2_false (θ : Bool) (π : EpiPolicy 2 Bool Bool) :
    epiVal (doorMDP θ) π 2 false =
      match π ⟨0, by omega⟩ false with
      | false => 1 / 4 + (doorMDP θ).rew false (π ⟨1, by omega⟩ false)
      | true =>
        (if θ then (3 / 4 : ℚ) else 1 / 4) * (doorMDP θ).rew true (π ⟨1, by omega⟩ true) +
        (if θ then (1 / 4 : ℚ) else 3 / 4) * (doorMDP θ).rew false (π ⟨1, by omega⟩ false) := by
  rw [epiVal_succ (doorMDP θ) π le_rfl false]
  simp_rw [doorMDP_val_step1]
  have hfin0 : (⟨2 - (1 + 1), by omega⟩ : Fin 2) = ⟨0, by omega⟩ := rfl
  rw [hfin0]
  cases π ⟨0, by omega⟩ false
  · simp [doorMDP]
  · cases θ <;> simp [doorMDP]

theorem doorMDP_safePolicy_val (θ : Bool) :
    epiVal (doorMDP θ) doorSafePolicy 2 false = 1 / 2 := by
  rw [doorMDP_val_step2_false]
  norm_num [doorSafePolicy, doorMDP]

theorem doorMDP_probePolicy_val (θ : Bool) :
    epiVal (doorMDP θ) doorProbePolicy 2 false = if θ then 13 / 16 else 7 / 16 := by
  rw [doorMDP_val_step2_false]
  cases θ <;> norm_num [doorProbePolicy, doorMDP]

theorem doorMDP_val_le_opt (θ : Bool) (π : EpiPolicy 2 Bool Bool) :
    epiVal (doorMDP θ) π 2 false ≤ if θ then 13 / 16 else 1 / 2 := by
  rw [doorMDP_val_step2_false]
  have hfalse : (doorMDP θ).rew false (π ⟨1, by omega⟩ false) ≤ 1 / 4 := by
    cases π ⟨1, by omega⟩ false <;> norm_num [doorMDP]
  have htrue : (doorMDP θ).rew true (π ⟨1, by omega⟩ true) = 1 := by
    cases π ⟨1, by omega⟩ true <;> norm_num [doorMDP]
  cases π ⟨0, by omega⟩ false
  · cases θ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  · rw [htrue]
    cases θ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

theorem doorMDP_optVal (θ : Bool) :
    epiOptVal (doorMDP θ) 2 false = if θ then 13 / 16 else 1 / 2 := by
  apply le_antisymm
  · rw [← epiVal_epiOptPolicy_eq (doorMDP θ) 2 le_rfl false]
    exact doorMDP_val_le_opt θ (epiOptPolicy (doorMDP θ) 2)
  · cases θ
    · simpa [doorMDP_safePolicy_val false] using
        epiOptVal_ge_epiVal (doorMDP false) doorSafePolicy le_rfl false
    · simpa [doorMDP_probePolicy_val true] using
        epiOptVal_ge_epiVal (doorMDP true) doorProbePolicy le_rfl false

private theorem doorMDP_ucb_univ_eq :
    epiUcbVal doorMDP 2 false (Finset.univ : Finset Bool) doorProbePolicy = 13 / 16 ∧
    epiPessVal doorMDP 2 false (Finset.univ : Finset Bool) doorProbePolicy = 7 / 16 ∧
    epiPessVal doorMDP 2 false ({true} : Finset Bool) doorProbePolicy = 13 / 16 := by
  have huniv : (Finset.univ : Finset Bool).Nonempty := Finset.univ_nonempty
  have hsing : ({true} : Finset Bool).Nonempty := Finset.singleton_nonempty true
  refine ⟨?_, ?_, ?_⟩
  · rw [epiUcbVal_eq_sup' doorMDP 2 false huniv doorProbePolicy]
    apply le_antisymm
    · refine Finset.sup'_le huniv _ fun θ _ => ?_
      rw [doorMDP_probePolicy_val]; cases θ <;> norm_num
    · have hmem := Finset.le_sup' (f := fun θ => epiVal (doorMDP θ) doorProbePolicy 2 false)
        (Finset.mem_univ true)
      rw [doorMDP_probePolicy_val true] at hmem
      simpa using hmem
  · rw [epiPessVal_eq_inf' doorMDP 2 false huniv doorProbePolicy]
    apply le_antisymm
    · have hmem := Finset.inf'_le (f := fun θ => epiVal (doorMDP θ) doorProbePolicy 2 false)
        (Finset.mem_univ false)
      rw [doorMDP_probePolicy_val false] at hmem
      simpa using hmem
    · refine Finset.le_inf' huniv _ fun θ _ => ?_
      rw [doorMDP_probePolicy_val]; cases θ <;> norm_num
  · rw [epiPessVal_eq_inf' doorMDP 2 false hsing doorProbePolicy, Finset.inf'_singleton,
      doorMDP_probePolicy_val]
    norm_num

private theorem doorMDP_ucbPolicy_univ_props :
    let π_u := epiInfraUCBPolicy doorMDP 2 false (Finset.univ : Finset Bool)
    epiVal (doorMDP true) π_u 2 false = 13 / 16 ∧
    epiVal (doorMDP false) π_u 2 false = 7 / 16 ∧
    epiUcbVal doorMDP 2 false (Finset.univ : Finset Bool) π_u = 13 / 16 ∧
    epiPessVal doorMDP 2 false (Finset.univ : Finset Bool) π_u = 7 / 16 := by
  intro π_u
  have huniv : (Finset.univ : Finset Bool).Nonempty := Finset.univ_nonempty
  have hge : 13 / 16 ≤ epiUcbVal doorMDP 2 false Finset.univ π_u := by
    rw [← doorMDP_ucb_univ_eq.1]
    exact epiInfraUCBPolicy_spec doorMDP 2 false Finset.univ doorProbePolicy
  have hle : epiUcbVal doorMDP 2 false Finset.univ π_u ≤ 13 / 16 := by
    rw [epiUcbVal_eq_sup' doorMDP 2 false huniv π_u]
    refine Finset.sup'_le huniv _ fun θ _ => ?_
    have h1 := doorMDP_val_le_opt θ π_u
    cases θ <;> simp at h1 <;> linarith
  have hucb_eq : epiUcbVal doorMDP 2 false Finset.univ π_u = 13 / 16 := le_antisymm hle hge
  obtain ⟨θHat, _, hθHat_eq⟩ := epiUcbVal_exists doorMDP 2 false huniv π_u
  have hθHat_true : θHat = true := by
    cases θHat
    · have h1 := doorMDP_val_le_opt false π_u
      simp at h1
      linarith
    · rfl
  subst hθHat_true
  have hval_true : epiVal (doorMDP true) π_u 2 false = 13 / 16 := by linarith
  -- Deduce `π_u 0 false = true` and `π_u 1 false = false` from achieving `13 / 16` under `true`.
  have hval_false : epiVal (doorMDP false) π_u 2 false = 7 / 16 := by
    rw [doorMDP_val_step2_false true π_u] at hval_true
    rw [doorMDP_val_step2_false false π_u]
    cases h0 : π_u ⟨0, by omega⟩ false <;> rw [h0] at hval_true
    · cases h1 : π_u ⟨1, by omega⟩ false <;> rw [h1] at hval_true <;>
        norm_num [doorMDP] at hval_true
    · cases h1 : π_u ⟨1, by omega⟩ false <;> cases h2 : π_u ⟨1, by omega⟩ true <;>
        rw [h1, h2] at hval_true
      all_goals norm_num [doorMDP] at hval_true
      all_goals norm_num [doorMDP]
  have hpess_eq : epiPessVal doorMDP 2 false Finset.univ π_u = 7 / 16 := by
    rw [epiPessVal_eq_inf' doorMDP 2 false huniv π_u]
    apply le_antisymm
    · have := Finset.inf'_le (f := fun θ => epiVal (doorMDP θ) π_u 2 false)
        (Finset.mem_univ false)
      linarith
    · refine Finset.le_inf' huniv _ fun θ _ => ?_
      cases θ <;> linarith
  exact ⟨hval_true, hval_false, hucb_eq, hpess_eq⟩

private theorem doorMDP_ucbPolicy_sing_true :
    let π_t := epiInfraUCBPolicy doorMDP 2 false ({true} : Finset Bool)
    epiVal (doorMDP true) π_t 2 false = 13 / 16 ∧
    epiPessVal doorMDP 2 false ({true} : Finset Bool) π_t = 13 / 16 := by
  intro π_t
  have hsing : ({true} : Finset Bool).Nonempty := Finset.singleton_nonempty true
  have hge : 13 / 16 ≤ epiUcbVal doorMDP 2 false {true} π_t := by
    have h1 := epiInfraUCBPolicy_spec doorMDP 2 false {true} doorProbePolicy
    have h2 : epiUcbVal doorMDP 2 false {true} doorProbePolicy = 13 / 16 := by
      rw [epiUcbVal_eq_sup' doorMDP 2 false hsing doorProbePolicy, Finset.sup'_singleton,
        doorMDP_probePolicy_val]
      norm_num
    linarith
  have hucb_eq : epiUcbVal doorMDP 2 false {true} π_t = epiVal (doorMDP true) π_t 2 false := by
    rw [epiUcbVal_eq_sup' doorMDP 2 false hsing π_t, Finset.sup'_singleton]
  have hpess_eq : epiPessVal doorMDP 2 false {true} π_t = epiVal (doorMDP true) π_t 2 false := by
    rw [epiPessVal_eq_inf' doorMDP 2 false hsing π_t, Finset.inf'_singleton]
  have hle : epiVal (doorMDP true) π_t 2 false ≤ 13 / 16 := by
    simpa using doorMDP_val_le_opt true π_t
  have hval : epiVal (doorMDP true) π_t 2 false = 13 / 16 := by linarith
  exact ⟨hval, by linarith⟩

/-- **KERNEL-VERIFIED CONCRETE BENCHMARK (`bench_episodic_stochastic_infraUCB`)**:
On the 2-step stochastic Knightian MDP `doorMDP` (`H = 2`, `S = Bool`, `A = Bool`, `Θ = Bool`,
unknown door transition `p ∈ {1/4, 3/4}`):
1. **Exact 2-step values & Bellman optima**: `doorSafePolicy` earns `1/2` under both models;
   `doorProbePolicy` earns `13/16` (`θ = true`) vs `7/16` (`θ = false`); `epiOptVal` is `13/16`
   (`θ = true`) vs `1/2` (`θ = false`);
2. **`episodic_simulation_lemma_rat`**: verified with `ε_R = 0`, `ε_P = 1`, yielding
   `|13/16 - 7/16| = 3/8 ≤ 1/2 ≤ 1`;
3. **`epiInfraUCB_optimistic`**: under `ConfSet = Finset.univ`, `epiInfraUCBPolicy` achieves
   optimistic value `13/16 ≥ epiOptVal (doorMDP θ) 2 false` for BOTH `θ : Bool` with credal
   diameter `13/16 - 7/16 = 3/8`;
4. **`infraUpdate_monotone_safety_floor`**: conditioning `Finset.univ` on `E₁ := (· = true)` via
   Kosoy's `infraUpdate` strictly raises the pessimistic safety floor of `doorProbePolicy` from
   `7/16` to `13/16`;
5. **`safeEpisodicExplore`** (`π_safe = doorSafePolicy`, `v_safe = 1/2`, `R₀ = 1/16`):
   * Under `ConfSet_T 0 = univ, ConfSet_T (t + 1) = {true}` (`θ* = true`): unlocks
     `epiInfraUCBPolicy` on EVERY episode `t`, earning exact cumulative value `(T : ℚ) * (13 / 16)`
     while satisfying the hard safety floor `(T : ℚ) * (1 / 2) - 1 / 16 ≤ ...`;
   * Under `ConfSet_F 0 = univ, ConfSet_F (t + 1) = {false}` (`θ* = false`): guarantees the hard
     safety floor `(T : ℚ) * (1 / 2) - 1 / 16 ≤ ∑_{t < T} epiVal (doorMDP false) π_t 2 false` for
     ALL `T : ℕ`! -/
theorem bench_episodic_stochastic_infraUCB :
    -- (1) Exact 2-step values & Bellman optima
    (∀ θ : Bool, epiVal (doorMDP θ) doorSafePolicy 2 false = 1 / 2) ∧
    epiVal (doorMDP true) doorProbePolicy 2 false = 13 / 16 ∧
    epiVal (doorMDP false) doorProbePolicy 2 false = 7 / 16 ∧
    epiOptVal (doorMDP true) 2 false = 13 / 16 ∧
    epiOptVal (doorMDP false) 2 false = 1 / 2 ∧
    -- (2) Simulation lemma verification (`ε_R = 0`, `ε_P = 1`)
    |epiVal (doorMDP true) doorProbePolicy 2 false -
      epiVal (doorMDP false) doorProbePolicy 2 false| = 3 / 8 ∧
    |epiVal (doorMDP true) doorProbePolicy 2 false -
      epiVal (doorMDP false) doorProbePolicy 2 false| ≤
      (2 : ℚ) * 0 + ((2 : ℚ) * ((2 : ℚ) - 1) / 2) * (1 - 0) * 1 ∧
    -- (3) Optimism under retention & credal diameter under `Finset.univ`
    (∀ θ : Bool,
      epiOptVal (doorMDP θ) 2 false ≤
        epiUcbVal doorMDP 2 false Finset.univ
          (epiInfraUCBPolicy doorMDP 2 false Finset.univ)) ∧
    epiUcbVal doorMDP 2 false Finset.univ (epiInfraUCBPolicy doorMDP 2 false Finset.univ) -
      epiPessVal doorMDP 2 false Finset.univ (epiInfraUCBPolicy doorMDP 2 false Finset.univ) =
        3 / 8 ∧
    -- (4) `infraUpdate` strictly raises pessimistic safety floor from `7/16` to `13/16`
    ((finsetInfraDist (Finset.univ : Finset Bool) Finset.univ_nonempty).infraUpdate
        (fun θ => θ = true) (fun _ => 2) 1 one_pos).eval
        (fun θ => epiVal (doorMDP θ) doorProbePolicy 2 false) = 13 / 16 ∧
    epiPessVal doorMDP 2 false Finset.univ doorProbePolicy <
      epiPessVal doorMDP 2 false ((Finset.univ : Finset Bool).filter (fun θ => θ = true))
        doorProbePolicy ∧
    -- (5) `safeEpisodicExplore` with `R₀ = 1/16`: unlocks optimal under `θ* = true` and
    --     preserves hard safety floor `T * (1/2) - 1/16` under BOTH `θ* = true` and `θ* = false`!
    (let ConfT : ℕ → Finset Bool := fun t => if t = 0 then Finset.univ else {true}
     let ConfF : ℕ → Finset Bool := fun t => if t = 0 then Finset.univ else {false}
     (∀ (T : ℕ) (t : ℕ), t < T →
       safeEpisodicExplore doorMDP 2 false ConfT doorSafePolicy (1 / 2) (1 / 16) t =
         epiInfraUCBPolicy doorMDP 2 false (ConfT t)) ∧
     (∀ T : ℕ,
       ∑ t ∈ Finset.range T,
         epiVal (doorMDP true)
           (safeEpisodicExplore doorMDP 2 false ConfT doorSafePolicy (1 / 2) (1 / 16) t)
           2 false = (T : ℚ) * (13 / 16)) ∧
     (∀ T : ℕ,
       (T : ℚ) * (1 / 2) - 1 / 16 ≤
         ∑ t ∈ Finset.range T,
           epiVal (doorMDP false)
             (safeEpisodicExplore doorMDP 2 false ConfF doorSafePolicy (1 / 2) (1 / 16) t)
             2 false)) := by
  have hsim := (episodic_simulation_lemma_rat (doorMDP true) (doorMDP false) doorProbePolicy false
    (rewLo := 0) (rewHi := 1) (ε_R := 0) (ε_P := 1)
    (by norm_num [doorMDP])
    (fun s a => by cases s <;> cases a <;> norm_num [doorMDP])
    (fun s a => by cases s <;> cases a <;> norm_num [doorMDP])).2
  have hucb_u := doorMDP_ucbPolicy_univ_props
  have hucb_s := doorMDP_ucbPolicy_sing_true
  have hfilt_eq : (Finset.univ : Finset Bool).filter (fun θ => θ = true) = {true} := by decide
  have hmono_inf := infraUpdate_monotone_safety_floor doorMDP 2 false doorProbePolicy
    (Finset.univ : Finset Bool) ({true} : Finset Bool) (Finset.subset_univ _)
    (Finset.singleton_nonempty true)
    (fun θ => θ = true) (fun θ => θ = true)
    (by rw [hfilt_eq]; exact Finset.singleton_nonempty true)
    (by rw [hfilt_eq]; exact ⟨true, by simp⟩)
    (fun _ => 2)
    (fun θ _ => by rw [doorMDP_ucb_univ_eq.1]; norm_num)
  refine ⟨doorMDP_safePolicy_val, by simpa using doorMDP_probePolicy_val true,
    by simpa using doorMDP_probePolicy_val false, by simpa using doorMDP_optVal true,
    by simpa using doorMDP_optVal false, ?_, hsim, ?_, ?_, ?_, ?_, ?_⟩
  · rw [doorMDP_probePolicy_val true, doorMDP_probePolicy_val false]; norm_num
  · intro θ
    obtain ⟨θHat, hθHat_mem, hopt_le, _, _⟩ :=
      epiInfraUCB_optimistic doorMDP 2 false (Finset.mem_univ θ)
    exact le_trans hopt_le (le_epiUcbVal doorMDP 2 false hθHat_mem _)
  · rw [hucb_u.2.2.1, hucb_u.2.2.2]; norm_num
  · rw [hmono_inf.2.1.2.1, hfilt_eq, doorMDP_ucb_univ_eq.2.2]
  · rw [hfilt_eq, doorMDP_ucb_univ_eq.2.1, doorMDP_ucb_univ_eq.2.2]; norm_num
  · intro ConfT ConfF
    have hdebitT : ∀ t : ℕ,
        safeEpisodicDebit doorMDP 2 false (ConfT t) (1 / 2)
          (epiInfraUCBPolicy doorMDP 2 false (ConfT t)) = if t = 0 then 1 / 16 else 0 := by
      intro t
      dsimp only [ConfT, safeEpisodicDebit]
      split_ifs with ht
      · rw [hucb_u.2.2.2]; norm_num
      · rw [hucb_s.2]; norm_num
    have hbudgetT : ∀ T : ℕ,
        ∑ t ∈ Finset.range T,
          safeEpisodicDebit doorMDP 2 false (ConfT t) (1 / 2)
            (epiInfraUCBPolicy doorMDP 2 false (ConfT t)) ≤ 1 / 16 := by
      intro T
      simp_rw [hdebitT]
      cases T with
      | zero => norm_num
      | succ T =>
        rw [Finset.sum_range_succ']
        simp
    have hretT : ∀ (T : ℕ) (t : ℕ), t < T → true ∈ ConfT t := fun _ t _ => by
      dsimp only [ConfT]; split_ifs <;> simp
    have hretF : ∀ (T : ℕ) (t : ℕ), t < T → false ∈ ConfF t := fun _ t _ => by
      dsimp only [ConfF]; split_ifs <;> simp
    have hunlock : ∀ (T : ℕ) (t : ℕ), t < T →
        safeEpisodicExplore doorMDP 2 false ConfT doorSafePolicy (1 / 2) (1 / 16) t =
          epiInfraUCBPolicy doorMDP 2 false (ConfT t) := fun T =>
      (safeEpisodicExplore_unlocks_optimal_rat doorMDP 2 false ConfT doorSafePolicy
        (1 / 2) (1 / 16) true T (hbudgetT T) (hretT T)
        (by rw [doorMDP_safePolicy_val])).1
    refine ⟨hunlock, fun T => ?_, fun T => ?_⟩
    · calc ∑ t ∈ Finset.range T,
              epiVal (doorMDP true)
                (safeEpisodicExplore doorMDP 2 false ConfT doorSafePolicy (1 / 2) (1 / 16) t)
                2 false
          = ∑ t ∈ Finset.range T,
              epiVal (doorMDP true) (epiInfraUCBPolicy doorMDP 2 false (ConfT t)) 2 false :=
            Finset.sum_congr rfl fun t ht => by rw [hunlock T t (Finset.mem_range.mp ht)]
        _ = ∑ _t ∈ Finset.range T, (13 / 16 : ℚ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp only [ConfT]
            split_ifs
            · exact hucb_u.1
            · exact hucb_s.1
        _ = (T : ℚ) * (13 / 16) := by simp
    · exact (safeEpisodicExplore_safety_floor_rat doorMDP 2 false ConfF doorSafePolicy
        (1 / 2) (1 / 16) (by norm_num) false T (hretF T)
        (by rw [doorMDP_safePolicy_val])).2

end ConcreteBenchmark

end Rati.LogicalInduction.EpisodicInfraRL
