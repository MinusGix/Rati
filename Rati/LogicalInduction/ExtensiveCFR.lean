/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.ReflectiveOracle
import Rati.Math.FinExtrema

/-!
# Computable `ℚ`-Exact Counterfactual Regret Minimization (CFR) on Extensive-Form Games

This module develops a **100% `ℝ`-free, executable rational formalization of Zinkevich–Johanson–
Bowling–Piccione (2007) Counterfactual Regret Minimization (CFR)** on finite imperfect-information
extensive-form games over `ℚ`, built directly on top of our parameter-free quadratic-potential
Blackwell approachability engine (`Rati.LogicalInduction.Online.blackwellDist`,
`blackwell_coord_sq_le`):

## Main Results

1. **§1 Imperfect-Information Extensive-Form Game Trees (`EFTree`) & Zinkevich Decomposition**:
   * `EFTree I₁ I₂ A₁ A₂`: finite inductive game tree with terminal zero-sum payoffs `u : ℚ`,
     finite rational chance nodes (`Fin n`), Player-1 decision nodes tagged with information set
     `I₁`, and Player-2 decision nodes tagged with information set `I₂`.
   * `EFTree.flip`: exact zero-sum player symmetry (`efEval σ₂ σ₁ T.flip = -efEval σ₁ σ₂ T`).
   * `IsBehavStrat`, `efEval`, `IsEpsEFNash`, sequence reach probabilities `seqProb`, and inductive
     **Perfect Recall** (`HasPerfectRecall₁`, `PerfectRecall₁`, `PerfectRecall₂`).
   * Computable infoset reach weights `sumReach₁` satisfying exact node-count factorization
     `sumReach₁ T σ₁ I = (nodeCount₁ I T : ℚ) * seqProb σ₁ (hist₁ I)` under perfect recall.
   * Counterfactual value `cfVal₁` and instantaneous counterfactual regret `cfRegret₁`, with exact
     single-round decomposition (`efEval_sub_eq_sum_cfRegret₁`) and **Zinkevich's Fundamental CFR
     Regret Decomposition Lemma (`cfr_external_regret_le_sum_infosets`)**:
     `∑_{t < T} (efEval σ₁' (σ₂ t) tree - efEval (σ₁ t) (σ₂ t) tree) ≤`
     `  ∑ I : I₁, finMax (fun a => max 0 (∑_{t < T} cfRegret₁ tree (σ₁ t) (σ₂ t) I a))`.

2. **§2 Computable Regret Matching, Average-Strategy Equivalence, & CFR Self-Play**:
   * `cfrStep`, `cfrSelfPlay`, `cfrStrat₁`, `cfrStrat₂`, and reach-weighted average behavioral
     strategies `avgBehavStrat₁`, `cfrAvgStrat₁`, `cfrAvgStrat₂` — 100% computable over `ℚ`!
   * **`efEval_avgStrat₁`** & **`efEval_avgStrat₂`**: exact rational mixture equivalence under
     perfect recall: `efEval (avgBehavStrat₁ tree σ₁ T) σ₂ tree` equals the average of
     `efEval (σ₁ t) σ₂ tree` over `t < T`.
   * **`cfr_infoset_steering_zero`**: exact zero Blackwell steering at every infoset on every round!
   * **`cfr_infoset_regret_sq_le`**: per-infoset squared-regret bound via
     `Online.blackwell_coord_sq_le`:
     `max 0 (R_T(I, a)) ^ 2 ≤ T * |A₁| * (2 * cfBound tree) ^ 2`.
   * **Flagship Theorem (`cfr_converges_to_eps_nash_rat`)**: for EVERY finite zero-sum
     perfect-recall extensive-form game over `ℚ` and EVERY `ε > 0`, executable CFR self-play
     (`cfrAvgStrat₁`, `cfrAvgStrat₂`) converges to a rational **`ε`-Nash Equilibrium** for every
     horizon `T ≥ cfrHorizon tree ε` (`O(|I|² |A| B² / ε²)`) — **ZERO Sperner, ZERO `ℝ`**!

3. **§3 Kernel-Verified Imperfect-Information Benchmark (2-Card Kuhn-Style Poker)**:
   * `miniKuhnTree`: concrete imperfect-information zero-sum poker tree (Chance deals `{High, Low}`,
     P1 sees private card and chooses `Bet`/`Check`, P2 faces a single infoset `Unit` without
     seeing P1's card and chooses `Call`/`Fold`).
   * `miniKuhn_perfectRecall₁`, `miniKuhn_perfectRecall₂`, exact rational `0`-Nash bluffing
     equilibrium (`miniKuhn_exact_nash`: P1 always Bets `High` and Bluffs `Low` with prob `1/3`;
     P2 Calls with prob `2/3`; exact game value `+1/3`), and kernel-verified executable
     `cfrSelfPlay` steps (`miniKuhn_cfr_step1_verified`)!
-/

namespace Rati.LogicalInduction.ExtensiveCFR

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.Online Rati.LogicalInduction.ReflectiveOracle

/-! ## §1 Imperfect-Information Extensive-Form Game Trees & Zinkevich Decomposition -/

section TreeDefinitions

/-- A finite zero-sum **Extensive-Form Game Tree** over `ℚ` with imperfect information:
- `I₁, I₂`: information set types for Players 1 and 2;
- `A₁, A₂`: action types for Players 1 and 2;
- `.leaf u`: terminal payoff `u : ℚ` to Player 1 (`-u` to Player 2);
- `.chance n p hp next`: finite rational chance node with distribution `p : Fin n → ℚ`;
- `.p1 info next`: Player 1 decision node at information set `info : I₁`;
- `.p2 info next`: Player 2 decision node at information set `info : I₂`. -/
inductive EFTree (I₁ I₂ A₁ A₂ : Type) : Type where
  | leaf (u : ℚ) : EFTree I₁ I₂ A₁ A₂
  | chance (n : ℕ) (p : Fin n → ℚ) (hp : IsMixed p) (next : Fin n → EFTree I₁ I₂ A₁ A₂) :
      EFTree I₁ I₂ A₁ A₂
  | p1 (info : I₁) (next : A₁ → EFTree I₁ I₂ A₁ A₂) : EFTree I₁ I₂ A₁ A₂
  | p2 (info : I₂) (next : A₂ → EFTree I₁ I₂ A₁ A₂) : EFTree I₁ I₂ A₁ A₂

/-- Swap Players 1 and 2 and negate terminal payoffs (zero-sum player symmetry). -/
def EFTree.flip {I₁ I₂ A₁ A₂ : Type} : EFTree I₁ I₂ A₁ A₂ → EFTree I₂ I₁ A₂ A₁
  | .leaf u => .leaf (-u)
  | .chance n p hp next => .chance n p hp (fun ω => (next ω).flip)
  | .p1 info next => .p2 info (fun a => (next a).flip)
  | .p2 info next => .p1 info (fun b => (next b).flip)

/-- Flipping twice is the identity. -/
theorem EFTree.flip_flip {I₁ I₂ A₁ A₂ : Type} (T : EFTree I₁ I₂ A₁ A₂) :
    T.flip.flip = T := by
  induction T with
  | leaf u => simp [EFTree.flip]
  | chance n p hp next ih =>
    simp only [EFTree.flip]
    congr 1; funext ω; exact ih ω
  | p1 info next ih =>
    simp only [EFTree.flip]
    congr 1; funext a; exact ih a
  | p2 info next ih =>
    simp only [EFTree.flip]
    congr 1; funext b; exact ih b

/-- A **behavioral strategy** `σ : I → A → ℚ` assigns a rational mixed strategy `IsMixed (σ info)`
to every information set `info : I`. -/
def IsBehavStrat {I A : Type} [Fintype A] (σ : I → A → ℚ) : Prop :=
  ∀ info : I, IsMixed (σ info)

/-- Expected Player-1 payoff `efEval σ₁ σ₂ T` under behavioral strategies `(σ₁, σ₂)`. -/
def efEval {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) : EFTree I₁ I₂ A₁ A₂ → ℚ
  | .leaf u => u
  | .chance _ p _ next => ∑ ω, p ω * efEval σ₁ σ₂ (next ω)
  | .p1 info next => ∑ a : A₁, σ₁ info a * efEval σ₁ σ₂ (next a)
  | .p2 info next => ∑ b : A₂, σ₂ info b * efEval σ₁ σ₂ (next b)

@[simp]
theorem efEval_leaf {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (u : ℚ) :
    efEval σ₁ σ₂ (.leaf u : EFTree I₁ I₂ A₁ A₂) = u := rfl

@[simp]
theorem efEval_chance {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (n : ℕ) (p : Fin n → ℚ) (hp : IsMixed p) (next : Fin n → EFTree I₁ I₂ A₁ A₂) :
    efEval σ₁ σ₂ (.chance n p hp next) = ∑ ω, p ω * efEval σ₁ σ₂ (next ω) := rfl

@[simp]
theorem efEval_p1 {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (info : I₁) (next : A₁ → EFTree I₁ I₂ A₁ A₂) :
    efEval σ₁ σ₂ (.p1 info next) = ∑ a : A₁, σ₁ info a * efEval σ₁ σ₂ (next a) := rfl

@[simp]
theorem efEval_p2 {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (info : I₂) (next : A₂ → EFTree I₁ I₂ A₁ A₂) :
    efEval σ₁ σ₂ (.p2 info next) = ∑ b : A₂, σ₂ info b * efEval σ₁ σ₂ (next b) := rfl

/-- Exact zero-sum symmetry of `efEval` under `EFTree.flip`. -/
theorem efEval_flip {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (T : EFTree I₁ I₂ A₁ A₂) :
    efEval σ₂ σ₁ T.flip = -efEval σ₁ σ₂ T := by
  induction T with
  | leaf u => rfl
  | chance n p hp next ih =>
    simp only [EFTree.flip, efEval, ih, mul_neg, Finset.sum_neg_distrib]
  | p1 info next ih =>
    simp only [EFTree.flip, efEval, ih, mul_neg, Finset.sum_neg_distrib]
  | p2 info next ih =>
    simp only [EFTree.flip, efEval, ih, mul_neg, Finset.sum_neg_distrib]

/-- Rational **`ε`-Nash Equilibrium** of a zero-sum extensive-form game tree `T`: neither player
can improve their expected utility by more than `ε` using ANY deviating behavioral strategy! -/
def IsEpsEFNash {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (T : EFTree I₁ I₂ A₁ A₂) (ε : ℚ) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) : Prop :=
  IsBehavStrat σ₁ ∧ IsBehavStrat σ₂ ∧
  (∀ σ₁' : I₁ → A₁ → ℚ, IsBehavStrat σ₁' → efEval σ₁' σ₂ T ≤ efEval σ₁ σ₂ T + ε) ∧
  (∀ σ₂' : I₂ → A₂ → ℚ, IsBehavStrat σ₂' → efEval σ₁ σ₂ T - ε ≤ efEval σ₁ σ₂' T)

/-! ### Sequence Reach Probabilities & Inductive Perfect Recall -/

/-- Sequence realization probability `∏_{(I, a) ∈ h} σ I a` along a player's own action history. -/
def seqProb {I A : Type} (σ : I → A → ℚ) : List (I × A) → ℚ
  | [] => 1
  | (info, a) :: rest => σ info a * seqProb σ rest

@[simp]
theorem seqProb_nil {I A : Type} (σ : I → A → ℚ) : seqProb σ [] = 1 := rfl

@[simp]
theorem seqProb_cons {I A : Type} (σ : I → A → ℚ) (info : I) (a : A) (rest : List (I × A)) :
    seqProb σ ((info, a) :: rest) = σ info a * seqProb σ rest := rfl

theorem seqProb_bounds {I A : Type} [Fintype A] {σ : I → A → ℚ} (hσ : IsBehavStrat σ)
    (h : List (I × A)) : 0 ≤ seqProb σ h ∧ seqProb σ h ≤ 1 := by
  induction h with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons p rest ih =>
    rcases p with ⟨info, a⟩
    unfold seqProb
    have hnn : 0 ≤ σ info a := (hσ info).1 a
    have hle : σ info a ≤ 1 := (hσ info).le_one a
    exact ⟨mul_nonneg hnn ih.1, by nlinarith [ih.1, ih.2]⟩

/-- Inductive **Player-1 Perfect Recall** with canonical history map `hist₁ : I₁ → List (I₁ × A₁)`:
at every Player-1 node `(.p1 info next)` reached with own action history `h`:
1. `hist₁ info = h` (every node in infoset `info` shares the exact same prior Player-1 history!),
2. `∀ p ∈ h, p.1 ≠ info` (no infoset is visited more than once on any path), and
3. all children recursively preserve perfect recall. -/
def HasPerfectRecall₁ {I₁ I₂ A₁ A₂ : Type} (hist₁ : I₁ → List (I₁ × A₁)) :
    List (I₁ × A₁) → EFTree I₁ I₂ A₁ A₂ → Prop
  | _, .leaf _ => True
  | h, .chance _ _ _ next => ∀ ω, HasPerfectRecall₁ hist₁ h (next ω)
  | h, .p1 info next =>
      hist₁ info = h ∧
      (∀ p ∈ h, p.1 ≠ info) ∧
      ∀ a, HasPerfectRecall₁ hist₁ ((info, a) :: h) (next a)
  | h, .p2 _ next => ∀ b, HasPerfectRecall₁ hist₁ h (next b)

/-- Player-1 Perfect Recall on `T`. -/
def PerfectRecall₁ {I₁ I₂ A₁ A₂ : Type} (T : EFTree I₁ I₂ A₁ A₂) : Prop :=
  ∃ hist₁ : I₁ → List (I₁ × A₁), HasPerfectRecall₁ hist₁ [] T

/-- Player-2 Perfect Recall on `T` (defined symmetrically via `T.flip`). -/
def PerfectRecall₂ {I₁ I₂ A₁ A₂ : Type} (T : EFTree I₁ I₂ A₁ A₂) : Prop :=
  PerfectRecall₁ T.flip

/-! ### Computable Infoset Reach Sums & Exact Node-Count Factorization -/

/-- Number of Player-1 decision nodes belonging to infoset `target` in `T`. -/
def nodeCount₁ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (target : I₁) : EFTree I₁ I₂ A₁ A₂ → ℕ
  | .leaf _ => 0
  | .chance _ _ _ next => ∑ ω, nodeCount₁ target (next ω)
  | .p1 info next => (if info = target then 1 else 0) + ∑ a : A₁, nodeCount₁ target (next a)
  | .p2 _ next => ∑ b : A₂, nodeCount₁ target (next b)

/-- Auxiliary accumulator computing the sum of Player-1 reach probabilities over all nodes in
infoset `target`. -/
def sumReach₁Aux {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (σ₁ : I₁ → A₁ → ℚ) (target : I₁) (r₁ : ℚ) : EFTree I₁ I₂ A₁ A₂ → ℚ
  | .leaf _ => 0
  | .chance _ _ _ next => ∑ ω, sumReach₁Aux σ₁ target r₁ (next ω)
  | .p1 info next =>
      (if info = target then r₁ else 0) +
      ∑ a : A₁, sumReach₁Aux σ₁ target (r₁ * σ₁ info a) (next a)
  | .p2 _ next => ∑ b : A₂, sumReach₁Aux σ₁ target r₁ (next b)

/-- Computable sum of Player-1 reach probabilities to all nodes of infoset `target` in `T`. -/
def sumReach₁ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (T : EFTree I₁ I₂ A₁ A₂) (σ₁ : I₁ → A₁ → ℚ) (target : I₁) : ℚ :=
  sumReach₁Aux σ₁ target 1 T

/-- Exact factorization under Perfect Recall: `sumReach₁Aux` equals `nodeCount₁ * seqProb`. -/
theorem sumReach₁Aux_eq_nodeCount₁ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T) (σ₁ : I₁ → A₁ → ℚ) (target : I₁) :
    sumReach₁Aux σ₁ target (seqProb σ₁ h) T =
      (nodeCount₁ target T : ℚ) * seqProb σ₁ (hist₁ target) := by
  induction T generalizing h with
  | leaf _ => simp [sumReach₁Aux, nodeCount₁]
  | chance _ _ _ next ih =>
    simp only [sumReach₁Aux, nodeCount₁, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => ih ω (hpr ω)
  | p2 _ next ih =>
    simp only [sumReach₁Aux, nodeCount₁, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => ih b (hpr b)
  | p1 info next ih =>
    rcases hpr with ⟨hinfo, _, hnext⟩
    simp only [sumReach₁Aux, nodeCount₁, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul]
    congr 1
    · by_cases heq : info = target
      · subst heq; simp [hinfo]
      · simp [heq]
    · refine Finset.sum_congr rfl fun a _ => ?_
      have hcomm : seqProb σ₁ h * σ₁ info a = seqProb σ₁ ((info, a) :: h) := by
        rw [seqProb_cons]; ring
      rw [hcomm]
      exact ih a (hnext a)

/-- Root-level factorization:
`sumReach₁ T σ₁ target = nodeCount₁ target T * seqProb σ₁ (hist₁ target)`. -/
theorem sumReach₁_eq_nodeCount₁ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    {hist₁ : I₁ → List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ [] T) (σ₁ : I₁ → A₁ → ℚ) (target : I₁) :
    sumReach₁ T σ₁ target = (nodeCount₁ target T : ℚ) * seqProb σ₁ (hist₁ target) :=
  sumReach₁Aux_eq_nodeCount₁ hpr σ₁ target

theorem sumReach₁Aux_nonneg {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    {σ₁ : I₁ → A₁ → ℚ} (hσ₁ : IsBehavStrat σ₁) (target : I₁) {r₁ : ℚ} (hr : 0 ≤ r₁)
    (T : EFTree I₁ I₂ A₁ A₂) :
    0 ≤ sumReach₁Aux σ₁ target r₁ T := by
  induction T generalizing r₁ with
  | leaf _ => exact le_rfl
  | chance _ _ _ next ih =>
    exact Finset.sum_nonneg fun ω _ => ih ω hr
  | p2 _ next ih =>
    exact Finset.sum_nonneg fun b _ => ih b hr
  | p1 info next ih =>
    unfold sumReach₁Aux
    refine add_nonneg (by split_ifs <;> linarith) ?_
    exact Finset.sum_nonneg fun a _ => ih a (mul_nonneg hr ((hσ₁ info).1 a))

theorem sumReach₁_nonneg {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    {σ₁ : I₁ → A₁ → ℚ} (hσ₁ : IsBehavStrat σ₁) (T : EFTree I₁ I₂ A₁ A₂) (target : I₁) :
    0 ≤ sumReach₁ T σ₁ target :=
  sumReach₁Aux_nonneg hσ₁ target zero_le_one T

/-! ### Counterfactual Value, Counterfactual Regret, & Zinkevich Decomposition -/

/-- Auxiliary counterfactual value accumulator weighted by opponent + chance reach `rOpp`. -/
def cfVal₁Aux {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (target : I₁) (act : A₁) (rOpp : ℚ) :
    EFTree I₁ I₂ A₁ A₂ → ℚ
  | .leaf _ => 0
  | .chance _ p _ next => ∑ ω, cfVal₁Aux σ₁ σ₂ target act (rOpp * p ω) (next ω)
  | .p1 info next =>
      (if info = target then rOpp * efEval σ₁ σ₂ (next act) else 0) +
      ∑ a : A₁, cfVal₁Aux σ₁ σ₂ target act rOpp (next a)
  | .p2 info next => ∑ b : A₂, cfVal₁Aux σ₁ σ₂ target act (rOpp * σ₂ info b) (next b)

/-- **Counterfactual Value** `cfVal₁ T σ₁ σ₂ I a` of taking action `a` at Player-1 infoset `I`,
weighted by opponent + chance reach probabilities `π_{-1}(h)`! -/
def cfVal₁ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (T : EFTree I₁ I₂ A₁ A₂) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (target : I₁) (act : A₁) : ℚ :=
  cfVal₁Aux σ₁ σ₂ target act 1 T

@[simp]
theorem cfVal₁Aux_leaf {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (target : I₁) (act : A₁) (rOpp u : ℚ) :
    cfVal₁Aux σ₁ σ₂ target act rOpp (.leaf u : EFTree I₁ I₂ A₁ A₂) = 0 := rfl

@[simp]
theorem cfVal₁Aux_chance {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (target : I₁) (act : A₁) (rOpp : ℚ)
    (n : ℕ) (p : Fin n → ℚ) (hp : IsMixed p) (next : Fin n → EFTree I₁ I₂ A₁ A₂) :
    cfVal₁Aux σ₁ σ₂ target act rOpp (.chance n p hp next) =
      ∑ ω, cfVal₁Aux σ₁ σ₂ target act (rOpp * p ω) (next ω) := rfl

@[simp]
theorem cfVal₁Aux_p1 {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (target : I₁) (act : A₁) (rOpp : ℚ)
    (info : I₁) (next : A₁ → EFTree I₁ I₂ A₁ A₂) :
    cfVal₁Aux σ₁ σ₂ target act rOpp (.p1 info next) =
      (if info = target then rOpp * efEval σ₁ σ₂ (next act) else 0) +
      ∑ a : A₁, cfVal₁Aux σ₁ σ₂ target act rOpp (next a) := rfl

@[simp]
theorem cfVal₁Aux_p2 {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (target : I₁) (act : A₁) (rOpp : ℚ)
    (info : I₂) (next : A₂ → EFTree I₁ I₂ A₁ A₂) :
    cfVal₁Aux σ₁ σ₂ target act rOpp (.p2 info next) =
      ∑ b : A₂, cfVal₁Aux σ₁ σ₂ target act (rOpp * σ₂ info b) (next b) := rfl

/-- Instantaneous **Counterfactual Regret** at Player-1 infoset `info` for action `act`:
`cfVal₁(info, act) - ∑_{a'} σ₁(info, a') * cfVal₁(info, a')`. -/
def cfRegret₁ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (T : EFTree I₁ I₂ A₁ A₂) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (info : I₁) (act : A₁) : ℚ :=
  cfVal₁ T σ₁ σ₂ info act - ∑ a' : A₁, σ₁ info a' * cfVal₁ T σ₁ σ₂ info a'

/-- Player-2 Counterfactual Value (symmetric via `T.flip`). -/
def cfVal₂ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₂]
    (T : EFTree I₁ I₂ A₁ A₂) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (target : I₂) (act : A₂) : ℚ :=
  cfVal₁ T.flip σ₂ σ₁ target act

/-- Player-2 Instantaneous Counterfactual Regret (symmetric via `T.flip`). -/
def cfRegret₂ {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₂]
    (T : EFTree I₁ I₂ A₁ A₂) (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ)
    (info : I₂) (act : A₂) : ℚ :=
  cfRegret₁ T.flip σ₂ σ₁ info act

theorem cfVal₁Aux_scale {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (target : I₁) (act : A₁) (rOpp : ℚ)
    (T : EFTree I₁ I₂ A₁ A₂) :
    cfVal₁Aux σ₁ σ₂ target act rOpp T = rOpp * cfVal₁ T σ₁ σ₂ target act := by
  induction T generalizing rOpp with
  | leaf _ => simp [cfVal₁Aux, cfVal₁]
  | chance _ p _ next ih =>
    unfold cfVal₁ cfVal₁Aux
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [ih ω (rOpp * p ω), ih ω (1 * p ω)]
    ring
  | p2 info next ih =>
    unfold cfVal₁ cfVal₁Aux
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih b (rOpp * σ₂ info b), ih b (1 * σ₂ info b)]
    ring
  | p1 info next ih =>
    unfold cfVal₁ cfVal₁Aux
    rw [mul_add, Finset.mul_sum]
    congr 1
    · split_ifs <;> ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih a rOpp, ih a 1, one_mul]

/-- Exact linearity of `cfRegret₁` across chance nodes. -/
theorem cfRegret₁_chance {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (n : ℕ) (p : Fin n → ℚ) (hp : IsMixed p) (next : Fin n → EFTree I₁ I₂ A₁ A₂)
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (info : I₁) (act : A₁) :
    cfRegret₁ (.chance n p hp next) σ₁ σ₂ info act =
      ∑ ω : Fin n, p ω * cfRegret₁ (next ω) σ₁ σ₂ info act := by
  have hval : ∀ a, cfVal₁ (.chance n p hp next) σ₁ σ₂ info a =
      ∑ ω : Fin n, p ω * cfVal₁ (next ω) σ₁ σ₂ info a := fun a => by
    change cfVal₁Aux σ₁ σ₂ info a 1 (.chance n p hp next) = _
    rw [cfVal₁Aux_chance]
    refine Finset.sum_congr rfl fun ω _ => by rw [cfVal₁Aux_scale, one_mul]
  unfold cfRegret₁
  simp_rw [hval, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun a' _ => by ring

/-- Exact linearity of `cfRegret₁` across Player-2 decision nodes. -/
theorem cfRegret₁_p2 {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (info₂ : I₂) (next : A₂ → EFTree I₁ I₂ A₁ A₂)
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (info : I₁) (act : A₁) :
    cfRegret₁ (.p2 info₂ next) σ₁ σ₂ info act =
      ∑ b : A₂, σ₂ info₂ b * cfRegret₁ (next b) σ₁ σ₂ info act := by
  have hval : ∀ a, cfVal₁ (.p2 info₂ next) σ₁ σ₂ info a =
      ∑ b : A₂, σ₂ info₂ b * cfVal₁ (next b) σ₁ σ₂ info a := fun a => by
    change cfVal₁Aux σ₁ σ₂ info a 1 (.p2 info₂ next) = _
    rw [cfVal₁Aux_p2]
    refine Finset.sum_congr rfl fun b _ => by rw [cfVal₁Aux_scale, one_mul]
  unfold cfRegret₁
  simp_rw [hval, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => by ring

/-- Exact decomposition of `cfRegret₁` across Player-1 decision nodes. -/
theorem cfRegret₁_p1 {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    (info₁ : I₁) (next : A₁ → EFTree I₁ I₂ A₁ A₂)
    (σ₁ : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (info : I₁) (act : A₁) :
    cfRegret₁ (.p1 info₁ next) σ₁ σ₂ info act =
      (if info₁ = info then
        efEval σ₁ σ₂ (next act) - ∑ a' : A₁, σ₁ info a' * efEval σ₁ σ₂ (next a')
      else 0) +
      ∑ a : A₁, cfRegret₁ (next a) σ₁ σ₂ info act := by
  have hval : ∀ a', cfVal₁ (.p1 info₁ next) σ₁ σ₂ info a' =
      (if info₁ = info then efEval σ₁ σ₂ (next a') else 0) +
      ∑ a : A₁, cfVal₁ (next a) σ₁ σ₂ info a' := fun a' => by
    change cfVal₁Aux σ₁ σ₂ info a' 1 (.p1 info₁ next) = _
    rw [cfVal₁Aux_p1, one_mul]
    rfl
  unfold cfRegret₁
  simp_rw [hval, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hite : (∑ a' : A₁, σ₁ info a' * (if info₁ = info then efEval σ₁ σ₂ (next a') else 0)) =
      if info₁ = info then ∑ a' : A₁, σ₁ info a' * efEval σ₁ σ₂ (next a') else 0 := by
    split_ifs <;> simp
  have hswap : (∑ a' : A₁, σ₁ info a' * ∑ a : A₁, cfVal₁ (next a) σ₁ σ₂ info a') =
      ∑ a : A₁, ∑ a' : A₁, σ₁ info a' * cfVal₁ (next a) σ₁ σ₂ info a' := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hite, hswap]
  split_ifs <;> ring

/-- **Exact Single-Round Counterfactual Regret Identity (`efEval_sub_eq_sum_cfRegret₁`)**:
Under Player-1 Perfect Recall `HasPerfectRecall₁ hist₁ h T`, the utility difference between ANY
deviating strategy `σ₁'` and `σ₁` decomposes **identically** as the reach-weighted sum of
counterfactual regrets across all Player-1 infosets! -/
theorem efEval_sub_eq_sum_cfRegret₁ {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype A₁] [Fintype A₂]
    {hist₁ : I₁ → List (I₁ × A₁)} {h : List (I₁ × A₁)} {T : EFTree I₁ I₂ A₁ A₂}
    (hpr : HasPerfectRecall₁ hist₁ h T)
    {σ₁ σ₁' : I₁ → A₁ → ℚ} (hσ₁' : IsBehavStrat σ₁') (σ₂ : I₂ → A₂ → ℚ) :
    seqProb σ₁' h * (efEval σ₁' σ₂ T - efEval σ₁ σ₂ T) =
      ∑ I : I₁, seqProb σ₁' (hist₁ I) * ∑ a : A₁, σ₁' I a * cfRegret₁ T σ₁ σ₂ I a := by
  induction T generalizing h with
  | leaf u =>
    simp [efEval, cfRegret₁, cfVal₁, cfVal₁Aux]
  | chance n p hp next ih =>
    have hlhs : seqProb σ₁' h * (efEval σ₁' σ₂ (.chance n p hp next) -
          efEval σ₁ σ₂ (.chance n p hp next)) =
        ∑ ω : Fin n, p ω * (seqProb σ₁' h * (efEval σ₁' σ₂ (next ω) - efEval σ₁ σ₂ (next ω))) := by
      rw [efEval_chance, efEval_chance, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hlhs]
    simp_rw [fun ω => ih ω (hpr ω), cfRegret₁_chance]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ω _ => by ring
  | p2 info₂ next ih =>
    have hlhs : seqProb σ₁' h * (efEval σ₁' σ₂ (.p2 info₂ next) -
          efEval σ₁ σ₂ (.p2 info₂ next)) =
        ∑ b : A₂, σ₂ info₂ b *
          (seqProb σ₁' h * (efEval σ₁' σ₂ (next b) - efEval σ₁ σ₂ (next b))) := by
      rw [efEval_p2, efEval_p2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hlhs]
    simp_rw [fun b => ih b (hpr b), cfRegret₁_p2]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  | p1 info₁ next ih =>
    rcases hpr with ⟨hinfo, _, hnext⟩
    -- Split `efEval σ₁' - efEval σ₁` into immediate regret at `info₁` + subtree differences
    have hsplit : seqProb σ₁' h * (efEval σ₁' σ₂ (.p1 info₁ next) -
          efEval σ₁ σ₂ (.p1 info₁ next)) =
        seqProb σ₁' (hist₁ info₁) *
          (∑ a : A₁, σ₁' info₁ a *
            (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ info₁ a' * efEval σ₁ σ₂ (next a'))) +
        ∑ a : A₁, seqProb σ₁' ((info₁, a) :: h) *
          (efEval σ₁' σ₂ (next a) - efEval σ₁ σ₂ (next a)) := by
      rw [hinfo, efEval_p1, efEval_p1]
      have hterm1 : (∑ a : A₁, σ₁' info₁ a *
            (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ info₁ a' * efEval σ₁ σ₂ (next a'))) =
          (∑ a : A₁, σ₁' info₁ a * efEval σ₁ σ₂ (next a)) -
          ∑ a' : A₁, σ₁ info₁ a' * efEval σ₁ σ₂ (next a') := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hσ₁' info₁).2, one_mul]
      rw [hterm1]
      have hterm2 : (∑ a : A₁, seqProb σ₁' ((info₁, a) :: h) *
            (efEval σ₁' σ₂ (next a) - efEval σ₁ σ₂ (next a))) =
          seqProb σ₁' h *
            ((∑ a : A₁, σ₁' info₁ a * efEval σ₁' σ₂ (next a)) -
             ∑ a : A₁, σ₁' info₁ a * efEval σ₁ σ₂ (next a)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [seqProb_cons]; ring
      rw [hterm2]; ring
    rw [hsplit]
    simp_rw [fun a => ih a (hnext a), cfRegret₁_p1]
    have hrhs_split :
        (∑ I : I₁, seqProb σ₁' (hist₁ I) *
          ∑ a : A₁, σ₁' I a *
            ((if info₁ = I then
              efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ I a' * efEval σ₁ σ₂ (next a')
            else 0) +
            ∑ a₀ : A₁, cfRegret₁ (next a₀) σ₁ σ₂ I a)) =
        (∑ I : I₁, if info₁ = I then
          seqProb σ₁' (hist₁ I) *
            ∑ a : A₁, σ₁' I a *
              (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ I a' * efEval σ₁ σ₂ (next a'))
        else 0) +
        ∑ a₀ : A₁, ∑ I : I₁, seqProb σ₁' (hist₁ I) *
          ∑ a : A₁, σ₁' I a * cfRegret₁ (next a₀) σ₁ σ₂ I a := by
      have h1 : ∀ I : I₁,
          seqProb σ₁' (hist₁ I) *
            ∑ a : A₁, σ₁' I a *
              ((if info₁ = I then
                efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ I a' * efEval σ₁ σ₂ (next a')
              else 0) +
              ∑ a₀ : A₁, cfRegret₁ (next a₀) σ₁ σ₂ I a) =
          (if info₁ = I then
            seqProb σ₁' (hist₁ I) *
              ∑ a : A₁, σ₁' I a *
                (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ I a' * efEval σ₁ σ₂ (next a'))
          else 0) +
          ∑ a₀ : A₁, seqProb σ₁' (hist₁ I) *
            ∑ a : A₁, σ₁' I a * cfRegret₁ (next a₀) σ₁ σ₂ I a := fun I => by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
        congr 1
        · split_ifs <;> simp
        · have hswap : (∑ a : A₁, σ₁' I a * ∑ a₀ : A₁, cfRegret₁ (next a₀) σ₁ σ₂ I a) =
              ∑ a₀ : A₁, ∑ a : A₁, σ₁' I a * cfRegret₁ (next a₀) σ₁ σ₂ I a := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          rw [hswap, Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [hrhs_split]
    congr 1
    have hite : (∑ I : I₁, if info₁ = I then
          seqProb σ₁' (hist₁ I) *
            ∑ a : A₁, σ₁' I a *
              (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ I a' * efEval σ₁ σ₂ (next a'))
        else 0) =
        seqProb σ₁' (hist₁ info₁) *
          ∑ a : A₁, σ₁' info₁ a *
            (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ info₁ a' * efEval σ₁ σ₂ (next a')) := by
      have hrew : (∑ I : I₁, if info₁ = I then
            seqProb σ₁' (hist₁ I) *
              ∑ a : A₁, σ₁' I a *
                (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ I a' * efEval σ₁ σ₂ (next a'))
          else 0) =
          ∑ I : I₁, if I = info₁ then
            seqProb σ₁' (hist₁ I) *
              ∑ a : A₁, σ₁' I a *
                (efEval σ₁ σ₂ (next a) - ∑ a' : A₁, σ₁ I a' * efEval σ₁ σ₂ (next a'))
          else 0 := Finset.sum_congr rfl fun I _ => by
        by_cases hI : I = info₁
        · subst hI; simp
        · simp [hI, Ne.symm hI]
      rw [hrew, Finset.sum_ite_eq' Finset.univ info₁]
      simp
    exact hite.symm

/-- **Zinkevich's Fundamental CFR Regret Decomposition Lemma
(`cfr_external_regret_le_sum_infosets`)**:
For ANY perfect-recall extensive-form game `tree`, ANY sequence of strategy profiles `(σ₁ t, σ₂ t)`,
and ANY fixed deviating Player-1 behavioral strategy `σ₁'`, Player 1's cumulative external regret
is bounded above by the sum over all infosets `I : I₁` of the positive maximum cumulative
counterfactual regret at `I`! -/
theorem cfr_external_regret_le_sum_infosets {I₁ I₂ A₁ A₂ : Type}
    [Fintype I₁] [DecidableEq I₁] [Fintype A₁] [Nonempty A₁] [Fintype A₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (hpr : PerfectRecall₁ tree)
    (σ₁ : ℕ → I₁ → A₁ → ℚ) (σ₂ : ℕ → I₂ → A₂ → ℚ)
    {σ₁' : I₁ → A₁ → ℚ} (hσ₁' : IsBehavStrat σ₁') (T : ℕ) :
    ∑ t ∈ Finset.range T, (efEval σ₁' (σ₂ t) tree - efEval (σ₁ t) (σ₂ t) tree) ≤
      ∑ I : I₁, finMax (fun a : A₁ =>
        max 0 (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a)) := by
  obtain ⟨hist₁, hhist⟩ := hpr
  have hround : ∀ t, efEval σ₁' (σ₂ t) tree - efEval (σ₁ t) (σ₂ t) tree =
      ∑ I : I₁, seqProb σ₁' (hist₁ I) *
        ∑ a : A₁, σ₁' I a * cfRegret₁ tree (σ₁ t) (σ₂ t) I a := fun t => by
    have h := efEval_sub_eq_sum_cfRegret₁ hhist (σ₁ := σ₁ t) hσ₁' (σ₂ t)
    simpa [seqProb] using h
  simp_rw [hround]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun I _ => ?_
  have hswap : (∑ t ∈ Finset.range T,
        seqProb σ₁' (hist₁ I) * ∑ a : A₁, σ₁' I a * cfRegret₁ tree (σ₁ t) (σ₂ t) I a) =
      seqProb σ₁' (hist₁ I) *
        ∑ a : A₁, σ₁' I a * (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
  rw [hswap]
  set M := finMax (fun a : A₁ =>
    max 0 (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a))
  have hM_nn : 0 ≤ M := by
    obtain ⟨a₀⟩ := ‹Nonempty A₁›
    exact le_trans (le_max_left 0 _)
      (le_finMax (fun a : A₁ =>
        max 0 (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a)) a₀)
  have hinner :
      ∑ a : A₁, σ₁' I a * (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a) ≤ M := by
    calc ∑ a : A₁, σ₁' I a * (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a)
        ≤ ∑ a : A₁, σ₁' I a * M := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((hσ₁' I).1 a)
          exact le_trans (le_max_right 0 _)
            (le_finMax (fun a' : A₁ =>
              max 0 (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a')) a)
      _ = (∑ a : A₁, σ₁' I a) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [(hσ₁' I).2, one_mul]
  have hseq := seqProb_bounds hσ₁' (hist₁ I)
  calc seqProb σ₁' (hist₁ I) *
          ∑ a : A₁, σ₁' I a * (∑ t ∈ Finset.range T, cfRegret₁ tree (σ₁ t) (σ₂ t) I a)
      ≤ seqProb σ₁' (hist₁ I) * M := mul_le_mul_of_nonneg_left hinner hseq.1
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hseq.2 hM_nn
    _ = M := one_mul M

/-! ### Computable Tree Payoff & Counterfactual-Regret Bounds -/

/-- Computable sum of absolute leaf payoffs `treeWeight T ≥ 0`. -/
def treeWeight {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] : EFTree I₁ I₂ A₁ A₂ → ℚ
  | .leaf u => |u|
  | .chance _ _ _ next => ∑ ω, treeWeight (next ω)
  | .p1 _ next => ∑ a : A₁, treeWeight (next a)
  | .p2 _ next => ∑ b : A₂, treeWeight (next b)

theorem treeWeight_nonneg {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (T : EFTree I₁ I₂ A₁ A₂) : 0 ≤ treeWeight T := by
  induction T with
  | leaf u => exact abs_nonneg u
  | chance _ _ _ _ ih => exact Finset.sum_nonneg fun ω _ => ih ω
  | p1 _ _ ih => exact Finset.sum_nonneg fun a _ => ih a
  | p2 _ _ ih => exact Finset.sum_nonneg fun b _ => ih b

theorem abs_efEval_le_treeWeight {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ}
    (hσ₁ : IsBehavStrat σ₁) (hσ₂ : IsBehavStrat σ₂) (T : EFTree I₁ I₂ A₁ A₂) :
    |efEval σ₁ σ₂ T| ≤ treeWeight T := by
  induction T with
  | leaf u => exact le_rfl
  | chance _ p hp next ih =>
    unfold efEval treeWeight
    calc |∑ ω, p ω * efEval σ₁ σ₂ (next ω)|
        ≤ ∑ ω, |p ω * efEval σ₁ σ₂ (next ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω, treeWeight (next ω) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [abs_mul, abs_of_nonneg (hp.1 ω)]
          calc p ω * |efEval σ₁ σ₂ (next ω)|
              ≤ p ω * treeWeight (next ω) := mul_le_mul_of_nonneg_left (ih ω) (hp.1 ω)
            _ ≤ 1 * treeWeight (next ω) :=
                mul_le_mul_of_nonneg_right (hp.le_one ω) (treeWeight_nonneg _)
            _ = treeWeight (next ω) := one_mul _
  | p1 info next ih =>
    unfold efEval treeWeight
    calc |∑ a : A₁, σ₁ info a * efEval σ₁ σ₂ (next a)|
        ≤ ∑ a : A₁, |σ₁ info a * efEval σ₁ σ₂ (next a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A₁, treeWeight (next a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg ((hσ₁ info).1 a)]
          calc σ₁ info a * |efEval σ₁ σ₂ (next a)|
              ≤ σ₁ info a * treeWeight (next a) :=
                mul_le_mul_of_nonneg_left (ih a) ((hσ₁ info).1 a)
            _ ≤ 1 * treeWeight (next a) :=
                mul_le_mul_of_nonneg_right ((hσ₁ info).le_one a) (treeWeight_nonneg _)
            _ = treeWeight (next a) := one_mul _
  | p2 info next ih =>
    unfold efEval treeWeight
    calc |∑ b : A₂, σ₂ info b * efEval σ₁ σ₂ (next b)|
        ≤ ∑ b : A₂, |σ₂ info b * efEval σ₁ σ₂ (next b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : A₂, treeWeight (next b) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg ((hσ₂ info).1 b)]
          calc σ₂ info b * |efEval σ₁ σ₂ (next b)|
              ≤ σ₂ info b * treeWeight (next b) :=
                mul_le_mul_of_nonneg_left (ih b) ((hσ₂ info).1 b)
            _ ≤ 1 * treeWeight (next b) :=
                mul_le_mul_of_nonneg_right ((hσ₂ info).le_one b) (treeWeight_nonneg _)
            _ = treeWeight (next b) := one_mul _

/-- Computable uniform upper bound on `|cfVal₁ T σ₁ σ₂ info act|` independent of strategies! -/
def cfBound {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] : EFTree I₁ I₂ A₁ A₂ → ℚ
  | .leaf _ => 0
  | .chance _ _ _ next => ∑ ω, cfBound (next ω)
  | .p1 _ next => (∑ a : A₁, treeWeight (next a)) + ∑ a : A₁, cfBound (next a)
  | .p2 _ next => ∑ b : A₂, cfBound (next b)

theorem cfBound_nonneg {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂]
    (T : EFTree I₁ I₂ A₁ A₂) : 0 ≤ cfBound T := by
  induction T with
  | leaf _ => exact le_rfl
  | chance _ _ _ _ ih => exact Finset.sum_nonneg fun ω _ => ih ω
  | p2 _ _ ih => exact Finset.sum_nonneg fun b _ => ih b
  | p1 _ next ih =>
    exact add_nonneg (Finset.sum_nonneg fun a _ => treeWeight_nonneg (next a))
      (Finset.sum_nonneg fun a _ => ih a)

theorem abs_cfVal₁Aux_le {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ}
    (hσ₁ : IsBehavStrat σ₁) (hσ₂ : IsBehavStrat σ₂)
    (target : I₁) (act : A₁) {rOpp : ℚ} (hr : 0 ≤ rOpp) (T : EFTree I₁ I₂ A₁ A₂) :
    |cfVal₁Aux σ₁ σ₂ target act rOpp T| ≤ rOpp * cfBound T := by
  induction T generalizing rOpp with
  | leaf _ => simp [cfVal₁Aux, cfBound]
  | chance _ p hp next ih =>
    unfold cfVal₁Aux cfBound
    calc |∑ ω, cfVal₁Aux σ₁ σ₂ target act (rOpp * p ω) (next ω)|
        ≤ ∑ ω, |cfVal₁Aux σ₁ σ₂ target act (rOpp * p ω) (next ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω, rOpp * cfBound (next ω) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          calc |cfVal₁Aux σ₁ σ₂ target act (rOpp * p ω) (next ω)|
              ≤ (rOpp * p ω) * cfBound (next ω) := ih ω (mul_nonneg hr (hp.1 ω))
            _ ≤ (rOpp * 1) * cfBound (next ω) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hp.le_one ω) hr) (cfBound_nonneg _)
            _ = rOpp * cfBound (next ω) := by ring
      _ = rOpp * ∑ ω, cfBound (next ω) := (Finset.mul_sum _ _ _).symm
  | p2 info next ih =>
    unfold cfVal₁Aux cfBound
    calc |∑ b : A₂, cfVal₁Aux σ₁ σ₂ target act (rOpp * σ₂ info b) (next b)|
        ≤ ∑ b : A₂, |cfVal₁Aux σ₁ σ₂ target act (rOpp * σ₂ info b) (next b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : A₂, rOpp * cfBound (next b) := by
          refine Finset.sum_le_sum fun b _ => ?_
          calc |cfVal₁Aux σ₁ σ₂ target act (rOpp * σ₂ info b) (next b)|
              ≤ (rOpp * σ₂ info b) * cfBound (next b) := ih b (mul_nonneg hr ((hσ₂ info).1 b))
            _ ≤ (rOpp * 1) * cfBound (next b) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ((hσ₂ info).le_one b) hr) (cfBound_nonneg _)
            _ = rOpp * cfBound (next b) := by ring
      _ = rOpp * ∑ b : A₂, cfBound (next b) := (Finset.mul_sum _ _ _).symm
  | p1 info next ih =>
    unfold cfVal₁Aux cfBound
    have hhead : |(if info = target then rOpp * efEval σ₁ σ₂ (next act) else 0)| ≤
        rOpp * ∑ a : A₁, treeWeight (next a) := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg hr]
        refine mul_le_mul_of_nonneg_left ?_ hr
        exact le_trans (abs_efEval_le_treeWeight hσ₁ hσ₂ (next act))
          (Finset.single_le_sum (fun a _ => treeWeight_nonneg (next a)) (Finset.mem_univ act))
      · rw [abs_zero]
        exact mul_nonneg hr (Finset.sum_nonneg fun a _ => treeWeight_nonneg (next a))
    have htail : |∑ a : A₁, cfVal₁Aux σ₁ σ₂ target act rOpp (next a)| ≤
        rOpp * ∑ a : A₁, cfBound (next a) := by
      calc |∑ a : A₁, cfVal₁Aux σ₁ σ₂ target act rOpp (next a)|
          ≤ ∑ a : A₁, |cfVal₁Aux σ₁ σ₂ target act rOpp (next a)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : A₁, rOpp * cfBound (next a) := Finset.sum_le_sum fun a _ => ih a hr
        _ = rOpp * ∑ a : A₁, cfBound (next a) := (Finset.mul_sum _ _ _).symm
    have htri := abs_add_le
      (if info = target then rOpp * efEval σ₁ σ₂ (next act) else 0)
      (∑ a : A₁, cfVal₁Aux σ₁ σ₂ target act rOpp (next a))
    linarith

theorem abs_cfVal₁_le_cfBound {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ}
    (hσ₁ : IsBehavStrat σ₁) (hσ₂ : IsBehavStrat σ₂)
    (T : EFTree I₁ I₂ A₁ A₂) (info : I₁) (act : A₁) :
    |cfVal₁ T σ₁ σ₂ info act| ≤ cfBound T := by
  simpa [cfVal₁] using abs_cfVal₁Aux_le hσ₁ hσ₂ info act zero_le_one T

/-- Uniform strategy-independent bound on instantaneous counterfactual regret:
`|cfRegret₁ T σ₁ σ₂ info act| ≤ 2 * cfBound T`! -/
theorem abs_cfRegret₁_le {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq I₁]
    {σ₁ : I₁ → A₁ → ℚ} {σ₂ : I₂ → A₂ → ℚ}
    (hσ₁ : IsBehavStrat σ₁) (hσ₂ : IsBehavStrat σ₂)
    (T : EFTree I₁ I₂ A₁ A₂) (info : I₁) (act : A₁) :
    |cfRegret₁ T σ₁ σ₂ info act| ≤ 2 * cfBound T := by
  unfold cfRegret₁
  have h1 : |cfVal₁ T σ₁ σ₂ info act| ≤ cfBound T := abs_cfVal₁_le_cfBound hσ₁ hσ₂ T info act
  have h2 : |∑ a' : A₁, σ₁ info a' * cfVal₁ T σ₁ σ₂ info a'| ≤ cfBound T := by
    calc |∑ a' : A₁, σ₁ info a' * cfVal₁ T σ₁ σ₂ info a'|
        ≤ ∑ a' : A₁, |σ₁ info a' * cfVal₁ T σ₁ σ₂ info a'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a' : A₁, σ₁ info a' * cfBound T := by
          refine Finset.sum_le_sum fun a' _ => ?_
          rw [abs_mul, abs_of_nonneg ((hσ₁ info).1 a')]
          exact mul_le_mul_of_nonneg_left
            (abs_cfVal₁_le_cfBound hσ₁ hσ₂ T info a') ((hσ₁ info).1 a')
      _ = (∑ a' : A₁, σ₁ info a') * cfBound T := (Finset.sum_mul _ _ _).symm
      _ = cfBound T := by rw [(hσ₁ info).2, one_mul]
  have htri := abs_sub (cfVal₁ T σ₁ σ₂ info act) (∑ a' : A₁, σ₁ info a' * cfVal₁ T σ₁ σ₂ info a')
  linarith

end TreeDefinitions

/-! ## §2 Computable Regret Matching, Average-Strategy Equivalence, & CFR Self-Play -/

section AverageStrategyAndCFR

variable {I₁ I₂ A₁ A₂ : Type} [Fintype A₁] [Nonempty A₁] [Fintype A₂] [Nonempty A₂]

/-- **Computable Reach-Weighted Average Behavioral Strategy (`avgBehavStrat₁`)**:
At every infoset `info`, averages `σ₁ t info` weighted by `sumReach₁ tree (σ₁ t) info`
(falling back to uniform `1 / |A₁|` if total reach weight is `0`). 100% computable over `ℚ`! -/
def avgBehavStrat₁ [DecidableEq I₁] (tree : EFTree I₁ I₂ A₁ A₂)
    (σ₁ : ℕ → I₁ → A₁ → ℚ) (T : ℕ) (info : I₁) (a : A₁) : ℚ :=
  let denom := ∑ t ∈ Finset.range T, sumReach₁ tree (σ₁ t) info
  if 0 < denom then
    (∑ t ∈ Finset.range T, sumReach₁ tree (σ₁ t) info * σ₁ t info a) / denom
  else
    1 / (Fintype.card A₁ : ℚ)

omit [Nonempty A₂] in
/-- `avgBehavStrat₁` is always a valid rational behavioral strategy (`IsBehavStrat`). -/
theorem avgBehavStrat₁_isBehavStrat [DecidableEq I₁] (tree : EFTree I₁ I₂ A₁ A₂)
    {σ₁ : ℕ → I₁ → A₁ → ℚ} (hσ₁ : ∀ t, IsBehavStrat (σ₁ t)) (T : ℕ) :
    IsBehavStrat (avgBehavStrat₁ tree σ₁ T) := by
  intro info
  unfold avgBehavStrat₁
  dsimp only
  set denom := ∑ t ∈ Finset.range T, sumReach₁ tree (σ₁ t) info
  by_cases hpos : 0 < denom
  · refine ⟨fun a => ?_, ?_⟩
    · simp only [hpos, ↓reduceIte]
      exact div_nonneg
        (Finset.sum_nonneg fun t _ =>
          mul_nonneg (sumReach₁_nonneg (hσ₁ t) tree info) ((hσ₁ t info).1 a))
        hpos.le
    · simp only [hpos, ↓reduceIte]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hinner : ∀ t ∈ Finset.range T,
          ∑ a : A₁, sumReach₁ tree (σ₁ t) info * σ₁ t info a = sumReach₁ tree (σ₁ t) info := by
        intro t _
        rw [← Finset.mul_sum, (hσ₁ t info).2, mul_one]
      rw [Finset.sum_congr rfl hinner]
      exact div_self (ne_of_gt hpos)
  · have hcard : (0 : ℚ) < (Fintype.card A₁ : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ => ?_, ?_⟩
    · simp only [hpos, ↓reduceIte]
      exact div_nonneg zero_le_one hcard.le
    · simp only [hpos, ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard)]

omit [Nonempty A₁] [Nonempty A₂] in
/-- Helper induction for exact reach-weighted average-strategy mixture equivalence. -/
private theorem efEval_avgStrat₁_aux [DecidableEq I₁] (tree : EFTree I₁ I₂ A₁ A₂)
    {hist₁ : I₁ → List (I₁ × A₁)} (hprTree : HasPerfectRecall₁ hist₁ [] tree)
    {σ₁ : ℕ → I₁ → A₁ → ℚ} (hσ₁ : ∀ t, IsBehavStrat (σ₁ t)) (σ₂ : I₂ → A₂ → ℚ)
    {T : ℕ} (hT : 0 < T) :
    ∀ (sub : EFTree I₁ I₂ A₁ A₂) (h : List (I₁ × A₁)),
      HasPerfectRecall₁ hist₁ h sub →
      (∀ info, nodeCount₁ info sub ≤ nodeCount₁ info tree) →
      seqProb (avgBehavStrat₁ tree σ₁ T) h =
        (∑ t ∈ Finset.range T, seqProb (σ₁ t) h) / (T : ℚ) →
      seqProb (avgBehavStrat₁ tree σ₁ T) h * efEval (avgBehavStrat₁ tree σ₁ T) σ₂ sub =
        (∑ t ∈ Finset.range T, seqProb (σ₁ t) h * efEval (σ₁ t) σ₂ sub) / (T : ℚ) := by
  intro sub
  set σBar := avgBehavStrat₁ tree σ₁ T
  have hTQ : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hT
  induction sub with
  | leaf u =>
    intro h _ _ hseq
    unfold efEval
    rw [hseq, div_mul_eq_mul_div, Finset.sum_mul]
  | chance n p hp next ih =>
    intro h hpr hsub hseq
    unfold efEval
    rw [Finset.mul_sum]
    have hstep : ∀ ω, seqProb σBar h * (p ω * efEval σBar σ₂ (next ω)) =
        p ω * ((∑ t ∈ Finset.range T, seqProb (σ₁ t) h * efEval (σ₁ t) σ₂ (next ω)) / (T : ℚ)) := by
      intro ω
      have hle : ∀ info, nodeCount₁ info (next ω) ≤ nodeCount₁ info tree := fun info =>
        le_trans (Finset.single_le_sum (f := fun ω' => nodeCount₁ info (next ω'))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ω)) (hsub info)
      have hrec := ih ω h (hpr ω) hle hseq
      calc seqProb σBar h * (p ω * efEval σBar σ₂ (next ω))
          = p ω * (seqProb σBar h * efEval σBar σ₂ (next ω)) := by ring
        _ = p ω * ((∑ t ∈ Finset.range T,
              seqProb (σ₁ t) h * efEval (σ₁ t) σ₂ (next ω)) / (T : ℚ)) := by rw [hrec]
    simp_rw [hstep, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ω _ => by ring
  | p2 info₂ next ih =>
    intro h hpr hsub hseq
    unfold efEval
    rw [Finset.mul_sum]
    have hstep : ∀ b, seqProb σBar h * (σ₂ info₂ b * efEval σBar σ₂ (next b)) =
        σ₂ info₂ b *
          ((∑ t ∈ Finset.range T, seqProb (σ₁ t) h * efEval (σ₁ t) σ₂ (next b)) / (T : ℚ)) := by
      intro b
      have hle : ∀ info, nodeCount₁ info (next b) ≤ nodeCount₁ info tree := fun info =>
        le_trans (Finset.single_le_sum (f := fun b' => nodeCount₁ info (next b'))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)) (hsub info)
      have hrec := ih b h (hpr b) hle hseq
      calc seqProb σBar h * (σ₂ info₂ b * efEval σBar σ₂ (next b))
          = σ₂ info₂ b * (seqProb σBar h * efEval σBar σ₂ (next b)) := by ring
        _ = σ₂ info₂ b * ((∑ t ∈ Finset.range T,
              seqProb (σ₁ t) h * efEval (σ₁ t) σ₂ (next b)) / (T : ℚ)) := by rw [hrec]
    simp_rw [hstep, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
  | p1 info next ih =>
    intro h hpr hsub hseq
    rcases hpr with ⟨hinfo, _, hnext⟩
    have hcnt_pos : 0 < nodeCount₁ info tree := by
      have h1 : 1 ≤ nodeCount₁ info (.p1 info next) := by
        unfold nodeCount₁; simp
      exact lt_of_lt_of_le Nat.one_pos (le_trans h1 (hsub info))
    have hC_pos : (0 : ℚ) < (nodeCount₁ info tree : ℚ) := Nat.cast_pos.mpr hcnt_pos
    have hC_ne : (nodeCount₁ info tree : ℚ) ≠ 0 := ne_of_gt hC_pos
    have hreach : ∀ t, sumReach₁ tree (σ₁ t) info =
        (nodeCount₁ info tree : ℚ) * seqProb (σ₁ t) h := fun t => by
      rw [sumReach₁_eq_nodeCount₁ hprTree (σ₁ t) info, hinfo]
    -- Show exact sequence-probability identity at child `(info, a) :: h` for every `a : A₁`!
    have hseq_child : ∀ a : A₁,
        seqProb σBar ((info, a) :: h) =
          (∑ t ∈ Finset.range T, seqProb (σ₁ t) ((info, a) :: h)) / (T : ℚ) := by
      intro a
      rw [seqProb_cons, hseq]
      set S := ∑ t ∈ Finset.range T, seqProb (σ₁ t) h
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun t _ => (seqProb_bounds (hσ₁ t) h).1
      have hdenom : (∑ t ∈ Finset.range T, sumReach₁ tree (σ₁ t) info) =
          (nodeCount₁ info tree : ℚ) * S := by
        simp_rw [hreach, ← Finset.mul_sum]; rfl
      have hnum : (∑ t ∈ Finset.range T, sumReach₁ tree (σ₁ t) info * σ₁ t info a) =
          (nodeCount₁ info tree : ℚ) *
            ∑ t ∈ Finset.range T, σ₁ t info a * seqProb (σ₁ t) h := by
        simp_rw [hreach, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      dsimp only [σBar]
      unfold avgBehavStrat₁
      dsimp only
      rw [hdenom, hnum]
      simp_rw [seqProb_cons]
      split_ifs with hpos
      · have hS_pos : 0 < S := by nlinarith
        have hS_ne : S ≠ 0 := ne_of_gt hS_pos
        field_simp [hC_ne, hS_ne, ne_of_gt hTQ]
      · have hS0 : S = 0 := by
          rcases eq_or_lt_of_le hS_nn with h0 | hgt
          · exact h0.symm
          · exfalso; exact hpos (mul_pos hC_pos hgt)
        have hall0 : ∀ t ∈ Finset.range T, seqProb (σ₁ t) h = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun t _ => (seqProb_bounds (hσ₁ t) h).1)).mp hS0
        have hsum0 : ∑ t ∈ Finset.range T, σ₁ t info a * seqProb (σ₁ t) h = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hall0 t ht, mul_zero]
        rw [hS0, hsum0, zero_div, mul_zero]
    rw [efEval_p1, Finset.mul_sum]
    have hstep : ∀ a : A₁, seqProb σBar h * (σBar info a * efEval σBar σ₂ (next a)) =
        (∑ t ∈ Finset.range T,
          seqProb (σ₁ t) ((info, a) :: h) * efEval (σ₁ t) σ₂ (next a)) / (T : ℚ) := by
      intro a
      have hle : ∀ I, nodeCount₁ I (next a) ≤ nodeCount₁ I tree := fun I => by
        have h1 : nodeCount₁ I (next a) ≤ ∑ a' : A₁, nodeCount₁ I (next a') :=
          Finset.single_le_sum (f := fun a' => nodeCount₁ I (next a'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        have h2 : nodeCount₁ I (next a) ≤ nodeCount₁ I (.p1 info next) := by
          change nodeCount₁ I (next a) ≤
            (if info = I then 1 else 0) + ∑ a' : A₁, nodeCount₁ I (next a')
          omega
        exact le_trans h2 (hsub I)
      have hrec := ih a ((info, a) :: h) (hnext a) hle (hseq_child a)
      have hassoc : seqProb σBar h * (σBar info a * efEval σBar σ₂ (next a)) =
          seqProb σBar ((info, a) :: h) * efEval σBar σ₂ (next a) := by
        rw [seqProb_cons]; ring
      rw [hassoc, hrec]
    simp_rw [hstep, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [efEval_p1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [seqProb_cons]; ring

omit [Nonempty A₁] [Nonempty A₂] in
/-- **Average-Strategy Reach-Weighted Mixture Equivalence (`efEval_avgStrat₁`)**:
Under Player-1 Perfect Recall, for EVERY horizon `T > 0` and EVERY opponent behavioral strategy
`σ₂`, the computable reach-weighted average strategy `avgBehavStrat₁ tree σ₁ T` achieves the
EXACT time-averaged expected payoff `(∑_{t < T} efEval (σ₁ t) σ₂ tree) / T`! -/
theorem efEval_avgStrat₁ [DecidableEq I₁] (tree : EFTree I₁ I₂ A₁ A₂) (hpr : PerfectRecall₁ tree)
    {σ₁ : ℕ → I₁ → A₁ → ℚ} (hσ₁ : ∀ t, IsBehavStrat (σ₁ t)) (σ₂ : I₂ → A₂ → ℚ)
    {T : ℕ} (hT : 0 < T) :
    efEval (avgBehavStrat₁ tree σ₁ T) σ₂ tree =
      (∑ t ∈ Finset.range T, efEval (σ₁ t) σ₂ tree) / (T : ℚ) := by
  obtain ⟨hist₁, hhist⟩ := hpr
  have hTQ : (T : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hT)
  have hseq0 : seqProb (avgBehavStrat₁ tree σ₁ T) [] =
      (∑ t ∈ Finset.range T, seqProb (σ₁ t) []) / (T : ℚ) := by
    simp [seqProb, div_self hTQ]
  have hmain := efEval_avgStrat₁_aux tree hhist hσ₁ σ₂ hT tree [] hhist (fun _ => le_rfl) hseq0
  simpa [seqProb] using hmain

omit [Nonempty A₁] [Nonempty A₂] in
/-- Symmetric Average-Strategy Mixture Equivalence for Player 2 (`efEval_avgStrat₂`). -/
theorem efEval_avgStrat₂ [DecidableEq I₂] (tree : EFTree I₁ I₂ A₁ A₂) (hpr : PerfectRecall₂ tree)
    (σ₁ : I₁ → A₁ → ℚ) {σ₂ : ℕ → I₂ → A₂ → ℚ} (hσ₂ : ∀ t, IsBehavStrat (σ₂ t))
    {T : ℕ} (hT : 0 < T) :
    efEval σ₁ (avgBehavStrat₁ tree.flip σ₂ T) tree =
      (∑ t ∈ Finset.range T, efEval σ₁ (σ₂ t) tree) / (T : ℚ) := by
  have h1 := efEval_avgStrat₁ tree.flip hpr hσ₂ σ₁ hT
  simp_rw [efEval_flip] at h1
  rw [Finset.sum_neg_distrib, neg_div] at h1
  linarith

/-! ### Computable Parameter-Free Regret-Matching CFR Self-Play (`cfrSelfPlay`) -/

/-- Single executable CFR self-play step: both players play `Online.blackwellDist` (regret
matching) at every infoset and accumulate instantaneous counterfactual regrets! -/
def cfrStep [DecidableEq I₁] [DecidableEq I₂] (tree : EFTree I₁ I₂ A₁ A₂)
    (state : (I₁ → A₁ → ℚ) × (I₂ → A₂ → ℚ)) :
    (I₁ → A₁ → ℚ) × (I₂ → A₂ → ℚ) :=
  let σ₁ : I₁ → A₁ → ℚ := fun I => blackwellDist (state.1 I)
  let σ₂ : I₂ → A₂ → ℚ := fun J => blackwellDist (state.2 J)
  (fun I a => state.1 I a + cfRegret₁ tree σ₁ σ₂ I a,
   fun J b => state.2 J b + cfRegret₂ tree σ₁ σ₂ J b)

/-- **100% Computable CFR Self-Play Trajectory (`cfrSelfPlay`)** over `ℚ`:
starts from zero cumulative regrets and iterates `cfrStep`. -/
def cfrSelfPlay [DecidableEq I₁] [DecidableEq I₂] (tree : EFTree I₁ I₂ A₁ A₂) :
    ℕ → (I₁ → A₁ → ℚ) × (I₂ → A₂ → ℚ)
  | 0 => (fun _ _ => 0, fun _ _ => 0)
  | t + 1 => cfrStep tree (cfrSelfPlay tree t)

/-- Round-`t` Player-1 behavioral strategy played by `cfrSelfPlay`. -/
def cfrStrat₁ [DecidableEq I₁] [DecidableEq I₂] (tree : EFTree I₁ I₂ A₁ A₂) (t : ℕ) :
    I₁ → A₁ → ℚ :=
  fun I => blackwellDist ((cfrSelfPlay tree t).1 I)

/-- Round-`t` Player-2 behavioral strategy played by `cfrSelfPlay`. -/
def cfrStrat₂ [DecidableEq I₁] [DecidableEq I₂] (tree : EFTree I₁ I₂ A₁ A₂) (t : ℕ) :
    I₂ → A₂ → ℚ :=
  fun J => blackwellDist ((cfrSelfPlay tree t).2 J)

/-- Computable reach-weighted average Player-1 strategy after `T` rounds of CFR self-play. -/
def cfrAvgStrat₁ [DecidableEq I₁] [DecidableEq I₂] (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) :
    I₁ → A₁ → ℚ :=
  avgBehavStrat₁ tree (cfrStrat₁ tree) T

/-- Computable reach-weighted average Player-2 strategy after `T` rounds of CFR self-play. -/
def cfrAvgStrat₂ [DecidableEq I₁] [DecidableEq I₂] (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) :
    I₂ → A₂ → ℚ :=
  avgBehavStrat₁ tree.flip (cfrStrat₂ tree) T

omit [Nonempty A₂] in
theorem cfrStrat₁_isBehavStrat [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (t : ℕ) :
    IsBehavStrat (cfrStrat₁ tree t) :=
  fun _ => ⟨blackwellDist_nonneg _, blackwellDist_sum_one _⟩

omit [Nonempty A₁] in
theorem cfrStrat₂_isBehavStrat [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (t : ℕ) :
    IsBehavStrat (cfrStrat₂ tree t) :=
  fun _ => ⟨blackwellDist_nonneg _, blackwellDist_sum_one _⟩

omit [Nonempty A₂] in
theorem cfrAvgStrat₁_isBehavStrat [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) :
    IsBehavStrat (cfrAvgStrat₁ tree T) :=
  avgBehavStrat₁_isBehavStrat tree (cfrStrat₁_isBehavStrat tree) T

omit [Nonempty A₁] in
theorem cfrAvgStrat₂_isBehavStrat [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) :
    IsBehavStrat (cfrAvgStrat₂ tree T) :=
  avgBehavStrat₁_isBehavStrat tree.flip (cfrStrat₂_isBehavStrat tree) T

omit [Nonempty A₁] [Nonempty A₂] in
theorem cfrSelfPlay_fst_eq_sum [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) (I : I₁) (a : A₁) :
    (cfrSelfPlay tree T).1 I a =
      ∑ t ∈ Finset.range T, cfRegret₁ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) I a := by
  induction T with
  | zero => simp [cfrSelfPlay]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

omit [Nonempty A₁] [Nonempty A₂] in
theorem cfrSelfPlay_snd_eq_sum [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) (J : I₂) (b : A₂) :
    (cfrSelfPlay tree T).2 J b =
      ∑ t ∈ Finset.range T, cfRegret₂ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) J b := by
  induction T with
  | zero => simp [cfrSelfPlay]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

omit [Nonempty A₂] in
/-- **Exact Per-Infoset Zero Blackwell Steering (`cfr_infoset_steering_zero`)**:
When Player 1 plays `blackwellDist (R I)` at infoset `I`, the Blackwell steering inner product
`∑ a, max 0 (R I a) * cfRegret₁ tree σ₁ σ₂ I a` vanishes **identically**! -/
theorem cfr_infoset_steering_zero [DecidableEq I₁] (tree : EFTree I₁ I₂ A₁ A₂)
    (R : I₁ → A₁ → ℚ) (σ₂ : I₂ → A₂ → ℚ) (I : I₁) :
    ∑ a : A₁, max 0 (R I a) * cfRegret₁ tree (fun I' => blackwellDist (R I')) σ₂ I a = 0 := by
  set total := ∑ a : A₁, max 0 (R I a)
  have htot_nn : 0 ≤ total := Finset.sum_nonneg fun a _ => le_max_left 0 _
  by_cases hpos : 0 < total
  · have hfac : ∀ a : A₁, max 0 (R I a) = total * blackwellDist (R I) a := fun a => by
      unfold blackwellDist
      have hpos' : 0 < ∑ u : A₁, max 0 (R I u) := hpos
      simp only [hpos', ↓reduceIte]
      dsimp only [total]
      field_simp [ne_of_gt hpos']
    have hsum1 : ∑ a : A₁, blackwellDist (R I) a = 1 := blackwellDist_sum_one (R I)
    calc ∑ a : A₁, max 0 (R I a) * cfRegret₁ tree (fun I' => blackwellDist (R I')) σ₂ I a
        = total * ∑ a : A₁, blackwellDist (R I) a *
            cfRegret₁ tree (fun I' => blackwellDist (R I')) σ₂ I a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [hfac a, mul_assoc]
      _ = total * 0 := by
          congr 1
          unfold cfRegret₁
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, sub_self]
      _ = 0 := mul_zero total
  · have htot0 : total = 0 := le_antisymm (not_lt.mp hpos) htot_nn
    have hall0 : ∀ a : A₁, max 0 (R I a) = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => le_max_left 0 (R I u))).mp htot0 a
        (Finset.mem_univ a)
    exact Finset.sum_eq_zero fun a _ => by rw [hall0 a, zero_mul]

/-- **Per-Infoset Blackwell Squared-Regret Bound for Player 1 (`cfr_infoset_regret_sq_le`)**:
Direct application of `Online.blackwell_coord_sq_le` yields
`max 0 (R_T(I, a)) ^ 2 ≤ T * |A₁| * (2 * cfBound tree) ^ 2` at every infoset `I` and action `a`! -/
theorem cfr_infoset_regret_sq_le [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) (I : I₁) (a : A₁) :
    max 0 ((cfrSelfPlay tree T).1 I a) ^ 2 ≤
      (T : ℚ) * ((Fintype.card A₁ : ℚ) * (2 * cfBound tree) ^ 2) := by
  let S : ℕ → A₁ → ℚ := fun t a' => (cfrSelfPlay tree t).1 I a'
  let g : ℕ → A₁ → ℚ := fun t a' => cfRegret₁ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) I a'
  have hnorm : ∀ t, ∑ a' : A₁, g t a' ^ 2 ≤ (Fintype.card A₁ : ℚ) * (2 * cfBound tree) ^ 2 := by
    intro t
    calc ∑ a' : A₁, g t a' ^ 2
        ≤ ∑ _a' : A₁, (2 * cfBound tree) ^ 2 := by
          refine Finset.sum_le_sum fun a' _ => ?_
          have hb := abs_cfRegret₁_le (cfrStrat₁_isBehavStrat tree t)
            (cfrStrat₂_isBehavStrat tree t) tree I a'
          have hsq : |g t a'| ^ 2 ≤ (2 * cfBound tree) ^ 2 := by nlinarith [abs_nonneg (g t a')]
          simpa [sq_abs] using hsq
      _ = (Fintype.card A₁ : ℚ) * (2 * cfBound tree) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact blackwell_coord_sq_le S g (fun _ => rfl) (fun _ _ => rfl)
    (fun t => (cfr_infoset_steering_zero tree (cfrSelfPlay tree t).1 (cfrStrat₂ tree t) I).le)
    hnorm T a

/-- Symmetric Per-Infoset Blackwell Squared-Regret Bound for Player 2. -/
theorem cfr_infoset_regret2_sq_le [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (T : ℕ) (J : I₂) (b : A₂) :
    max 0 ((cfrSelfPlay tree T).2 J b) ^ 2 ≤
      (T : ℚ) * ((Fintype.card A₂ : ℚ) * (2 * cfBound tree.flip) ^ 2) := by
  let S : ℕ → A₂ → ℚ := fun t b' => (cfrSelfPlay tree t).2 J b'
  let g : ℕ → A₂ → ℚ := fun t b' => cfRegret₂ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) J b'
  have hnorm : ∀ t, ∑ b' : A₂, g t b' ^ 2 ≤
      (Fintype.card A₂ : ℚ) * (2 * cfBound tree.flip) ^ 2 := by
    intro t
    calc ∑ b' : A₂, g t b' ^ 2
        ≤ ∑ _b' : A₂, (2 * cfBound tree.flip) ^ 2 := by
          refine Finset.sum_le_sum fun b' _ => ?_
          have hb : |g t b'| ≤ 2 * cfBound tree.flip :=
            abs_cfRegret₁_le (cfrStrat₂_isBehavStrat tree t)
              (cfrStrat₁_isBehavStrat tree t) tree.flip J b'
          have hsq : |g t b'| ^ 2 ≤ (2 * cfBound tree.flip) ^ 2 := by
            nlinarith [abs_nonneg (g t b')]
          simpa [sq_abs] using hsq
      _ = (Fintype.card A₂ : ℚ) * (2 * cfBound tree.flip) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact blackwell_coord_sq_le S g (fun _ => rfl) (fun _ _ => rfl)
    (fun t => (cfr_infoset_steering_zero tree.flip (cfrSelfPlay tree t).2 (cfrStrat₁ tree t) J).le)
    hnorm T b

/-- **Computable CFR Iteration Horizon (`cfrHorizon`)**: explicit `O(|I|² |A| B² / ε²)` rational
step count guaranteeing that `(cfrAvgStrat₁ tree T, cfrAvgStrat₂ tree T)` is an `ε`-Nash
equilibrium for EVERY `T ≥ cfrHorizon tree ε`! -/
def cfrHorizon [Fintype I₁] [Fintype I₂] (tree : EFTree I₁ I₂ A₁ A₂) (ε : ℚ) : ℕ :=
  let Imax : ℚ := max (max (Fintype.card I₁ : ℚ) (Fintype.card I₂ : ℚ)) 1
  let Amax : ℚ := max (Fintype.card A₁ : ℚ) (Fintype.card A₂ : ℚ)
  let Bmax : ℚ := 2 * max (cfBound tree) (cfBound tree.flip)
  Nat.floor (4 * Imax ^ 2 * Amax * Bmax ^ 2 / ε ^ 2) + 1

/-- **FLAGSHIP `ℚ`-EXACT CFR CONVERGENCE THEOREM (`cfr_converges_to_eps_nash_rat`)**:
For **EVERY** finite zero-sum perfect-recall extensive-form game `tree : EFTree I₁ I₂ A₁ A₂`
over `ℚ`, **EVERY** tolerance `ε > 0`, and **EVERY** horizon `T ≥ cfrHorizon tree ε`, the
computable reach-weighted average strategies `(cfrAvgStrat₁ tree T, cfrAvgStrat₂ tree T)`
form a rational **`ε`-Nash Equilibrium** of `tree` — **ZERO Sperner, ZERO `ℝ`**! -/
theorem cfr_converges_to_eps_nash_rat [Fintype I₁] [Fintype I₂] [DecidableEq I₁] [DecidableEq I₂]
    (tree : EFTree I₁ I₂ A₁ A₂) (hpr₁ : PerfectRecall₁ tree) (hpr₂ : PerfectRecall₂ tree)
    {ε : ℚ} (hε : 0 < ε) {T : ℕ} (hT : cfrHorizon tree ε ≤ T) :
    IsEpsEFNash tree ε (cfrAvgStrat₁ tree T) (cfrAvgStrat₂ tree T) := by
  set Imax : ℚ := max (max (Fintype.card I₁ : ℚ) (Fintype.card I₂ : ℚ)) 1
  set Amax : ℚ := max (Fintype.card A₁ : ℚ) (Fintype.card A₂ : ℚ)
  set Bmax : ℚ := 2 * max (cfBound tree) (cfBound tree.flip)
  have hImax_ge1 : 1 ≤ Imax := le_max_right _ 1
  have hImax_pos : 0 < Imax := by linarith
  have hI₁_le : (Fintype.card I₁ : ℚ) ≤ Imax :=
    le_trans (le_max_left _ _) (le_max_left _ 1)
  have hI₂_le : (Fintype.card I₂ : ℚ) ≤ Imax :=
    le_trans (le_max_right _ _) (le_max_left _ 1)
  have hA₁_le : (Fintype.card A₁ : ℚ) ≤ Amax := le_max_left _ _
  have hA₂_le : (Fintype.card A₂ : ℚ) ≤ Amax := le_max_right _ _
  have hB₁_nn : 0 ≤ 2 * cfBound tree := by linarith [cfBound_nonneg tree]
  have hB₂_nn : 0 ≤ 2 * cfBound tree.flip := by linarith [cfBound_nonneg tree.flip]
  have hB₁_le : 2 * cfBound tree ≤ Bmax := by
    dsimp [Bmax]; linarith [le_max_left (cfBound tree) (cfBound tree.flip)]
  have hB₂_le : 2 * cfBound tree.flip ≤ Bmax := by
    dsimp [Bmax]; linarith [le_max_right (cfBound tree) (cfBound tree.flip)]
  have hT_pos : 0 < T := lt_of_lt_of_le (Nat.succ_pos _) hT
  have hTQ_pos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hT_pos
  have hT_gt : 4 * Imax ^ 2 * Amax * Bmax ^ 2 / ε ^ 2 < (T : ℚ) := by
    have hfl := Nat.lt_floor_add_one (4 * Imax ^ 2 * Amax * Bmax ^ 2 / ε ^ 2)
    have hTcast : (cfrHorizon tree ε : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT
    have hhor : (cfrHorizon tree ε : ℚ) =
        (Nat.floor (4 * Imax ^ 2 * Amax * Bmax ^ 2 / ε ^ 2) : ℚ) + 1 := by
      unfold cfrHorizon; push_cast; rfl
    linarith
  have hε2_pos : 0 < ε ^ 2 := pow_pos hε 2
  have hT_mul : 4 * Imax ^ 2 * Amax * Bmax ^ 2 ≤ (T : ℚ) * ε ^ 2 :=
    ((div_lt_iff₀ hε2_pos).mp hT_gt).le
  -- Bound every Player-1 infoset's positive regret by `ε * T / (2 * Imax)` (zero `sqrt`!)
  have hreg1_coord : ∀ (I : I₁) (a : A₁),
      max 0 (∑ t ∈ Finset.range T, cfRegret₁ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) I a) ≤
        ε * (T : ℚ) / (2 * Imax) := by
    intro I a
    have hsq := cfr_infoset_regret_sq_le tree T I a
    rw [cfrSelfPlay_fst_eq_sum] at hsq
    set x := max 0
      (∑ t ∈ Finset.range T, cfRegret₁ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) I a)
    have hx_nn : 0 ≤ x := le_max_left 0 _
    have hy_nn : 0 ≤ ε * (T : ℚ) / (2 * Imax) := by positivity
    have hB1_sq : (2 * cfBound tree) ^ 2 ≤ Bmax ^ 2 := by nlinarith
    have hAB_le : (Fintype.card A₁ : ℚ) * (2 * cfBound tree) ^ 2 ≤ Amax * Bmax ^ 2 :=
      mul_le_mul hA₁_le hB1_sq (sq_nonneg _) (le_trans (Nat.cast_nonneg _) hA₁_le)
    have hsq2 : x ^ 2 ≤ (ε * (T : ℚ) / (2 * Imax)) ^ 2 := by
      have hrhs : (ε * (T : ℚ) / (2 * Imax)) ^ 2 = (T : ℚ) ^ 2 * ε ^ 2 / (4 * Imax ^ 2) := by
        field_simp [ne_of_gt hImax_pos]; ring
      rw [hrhs, le_div_iff₀ (by positivity : (0 : ℚ) < 4 * Imax ^ 2)]
      have hstep1 : x ^ 2 ≤ (T : ℚ) * (Amax * Bmax ^ 2) :=
        le_trans hsq (mul_le_mul_of_nonneg_left hAB_le hTQ_pos.le)
      have hstep2 : (T : ℚ) * (Amax * Bmax ^ 2) * (4 * Imax ^ 2) =
          (T : ℚ) * (4 * Imax ^ 2 * Amax * Bmax ^ 2) := by ring
      have hstep3 : (T : ℚ) * (4 * Imax ^ 2 * Amax * Bmax ^ 2) ≤ (T : ℚ) * ((T : ℚ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hT_mul hTQ_pos.le
      nlinarith
    nlinarith
  -- Bound every Player-2 infoset's positive regret by `ε * T / (2 * Imax)`
  have hreg2_coord : ∀ (J : I₂) (b : A₂),
      max 0 (∑ t ∈ Finset.range T, cfRegret₂ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) J b) ≤
        ε * (T : ℚ) / (2 * Imax) := by
    intro J b
    have hsq := cfr_infoset_regret2_sq_le tree T J b
    rw [cfrSelfPlay_snd_eq_sum] at hsq
    set x := max 0 (∑ t ∈ Finset.range T, cfRegret₂ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) J b)
    have hx_nn : 0 ≤ x := le_max_left 0 _
    have hy_nn : 0 ≤ ε * (T : ℚ) / (2 * Imax) := by positivity
    have hB2_sq : (2 * cfBound tree.flip) ^ 2 ≤ Bmax ^ 2 := by nlinarith
    have hAB_le : (Fintype.card A₂ : ℚ) * (2 * cfBound tree.flip) ^ 2 ≤ Amax * Bmax ^ 2 :=
      mul_le_mul hA₂_le hB2_sq (sq_nonneg _) (le_trans (Nat.cast_nonneg _) hA₂_le)
    have hsq2 : x ^ 2 ≤ (ε * (T : ℚ) / (2 * Imax)) ^ 2 := by
      have hrhs : (ε * (T : ℚ) / (2 * Imax)) ^ 2 = (T : ℚ) ^ 2 * ε ^ 2 / (4 * Imax ^ 2) := by
        field_simp [ne_of_gt hImax_pos]; ring
      rw [hrhs, le_div_iff₀ (by positivity : (0 : ℚ) < 4 * Imax ^ 2)]
      have hstep1 : x ^ 2 ≤ (T : ℚ) * (Amax * Bmax ^ 2) :=
        le_trans hsq (mul_le_mul_of_nonneg_left hAB_le hTQ_pos.le)
      have hstep2 : (T : ℚ) * (Amax * Bmax ^ 2) * (4 * Imax ^ 2) =
          (T : ℚ) * (4 * Imax ^ 2 * Amax * Bmax ^ 2) := by ring
      have hstep3 : (T : ℚ) * (4 * Imax ^ 2 * Amax * Bmax ^ 2) ≤ (T : ℚ) * ((T : ℚ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hT_mul hTQ_pos.le
      nlinarith
    nlinarith
  -- Average external regret ≤ `ε / 2` for Player 1 against any deviation `σ₁'`
  set avgVal : ℚ :=
    (∑ t ∈ Finset.range T, efEval (cfrStrat₁ tree t) (cfrStrat₂ tree t) tree) / (T : ℚ)
  have hdev1 : ∀ σ₁' : I₁ → A₁ → ℚ, IsBehavStrat σ₁' →
      efEval σ₁' (cfrAvgStrat₂ tree T) tree ≤ avgVal + ε / 2 := by
    intro σ₁' hσ₁'
    rw [cfrAvgStrat₂, efEval_avgStrat₂ tree hpr₂ σ₁' (cfrStrat₂_isBehavStrat tree) hT_pos]
    have hreg := cfr_external_regret_le_sum_infosets tree hpr₁
      (cfrStrat₁ tree) (cfrStrat₂ tree) hσ₁' T
    have hsum_le : ∑ I : I₁, finMax (fun a : A₁ =>
          max 0 (∑ t ∈ Finset.range T, cfRegret₁ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) I a)) ≤
        (ε / 2) * (T : ℚ) := by
      calc ∑ I : I₁, finMax (fun a : A₁ =>
            max 0 (∑ t ∈ Finset.range T, cfRegret₁ tree (cfrStrat₁ tree t) (cfrStrat₂ tree t) I a))
          ≤ ∑ _I : I₁, (ε * (T : ℚ) / (2 * Imax)) :=
            Finset.sum_le_sum fun I _ => finMax_le_iff.mpr fun a => hreg1_coord I a
        _ = (Fintype.card I₁ : ℚ) * (ε * (T : ℚ) / (2 * Imax)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Imax * (ε * (T : ℚ) / (2 * Imax)) :=
            mul_le_mul_of_nonneg_right hI₁_le (by positivity)
        _ = (ε / 2) * (T : ℚ) := by field_simp [ne_of_gt hImax_pos]
    have hdiv : (∑ t ∈ Finset.range T,
          (efEval σ₁' (cfrStrat₂ tree t) tree -
           efEval (cfrStrat₁ tree t) (cfrStrat₂ tree t) tree)) / (T : ℚ) ≤ ε / 2 :=
      (div_le_iff₀ hTQ_pos).mpr (le_trans hreg hsum_le)
    rw [Finset.sum_sub_distrib, sub_div] at hdiv
    dsimp [avgVal]; linarith
  -- Average external regret ≤ `ε / 2` for Player 2 against any deviation `σ₂'`
  have hdev2 : ∀ σ₂' : I₂ → A₂ → ℚ, IsBehavStrat σ₂' →
      avgVal - ε / 2 ≤ efEval (cfrAvgStrat₁ tree T) σ₂' tree := by
    intro σ₂' hσ₂'
    rw [cfrAvgStrat₁, efEval_avgStrat₁ tree hpr₁ (cfrStrat₁_isBehavStrat tree) σ₂' hT_pos]
    have hreg := cfr_external_regret_le_sum_infosets tree.flip hpr₂
      (cfrStrat₂ tree) (cfrStrat₁ tree) hσ₂' T
    simp_rw [efEval_flip] at hreg
    have hsum_le : ∑ J : I₂, finMax (fun b : A₂ =>
          max 0 (∑ t ∈ Finset.range T,
            cfRegret₁ tree.flip (cfrStrat₂ tree t) (cfrStrat₁ tree t) J b)) ≤
        (ε / 2) * (T : ℚ) := by
      calc ∑ J : I₂, finMax (fun b : A₂ =>
            max 0 (∑ t ∈ Finset.range T,
              cfRegret₁ tree.flip (cfrStrat₂ tree t) (cfrStrat₁ tree t) J b))
          ≤ ∑ _J : I₂, (ε * (T : ℚ) / (2 * Imax)) :=
            Finset.sum_le_sum fun J _ => finMax_le_iff.mpr fun b => hreg2_coord J b
        _ = (Fintype.card I₂ : ℚ) * (ε * (T : ℚ) / (2 * Imax)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ Imax * (ε * (T : ℚ) / (2 * Imax)) :=
            mul_le_mul_of_nonneg_right hI₂_le (by positivity)
        _ = (ε / 2) * (T : ℚ) := by field_simp [ne_of_gt hImax_pos]
    have hdiv : (∑ t ∈ Finset.range T,
          (efEval (cfrStrat₁ tree t) (cfrStrat₂ tree t) tree -
           efEval (cfrStrat₁ tree t) σ₂' tree)) / (T : ℚ) ≤ ε / 2 := by
      have hrew : (∑ t ∈ Finset.range T,
            (efEval (cfrStrat₁ tree t) (cfrStrat₂ tree t) tree -
             efEval (cfrStrat₁ tree t) σ₂' tree)) =
          ∑ t ∈ Finset.range T,
            (-efEval (cfrStrat₁ tree t) σ₂' tree -
             -efEval (cfrStrat₁ tree t) (cfrStrat₂ tree t) tree) :=
        Finset.sum_congr rfl fun t _ => by ring
      rw [hrew]
      exact (div_le_iff₀ hTQ_pos).mpr (le_trans hreg hsum_le)
    rw [Finset.sum_sub_distrib, sub_div] at hdiv
    dsimp [avgVal]; linarith
  -- Combine both sides to obtain full `ε`-Nash equilibrium!
  have h1self := hdev1 (cfrAvgStrat₁ tree T) (cfrAvgStrat₁_isBehavStrat tree T)
  have h2self := hdev2 (cfrAvgStrat₂ tree T) (cfrAvgStrat₂_isBehavStrat tree T)
  refine ⟨cfrAvgStrat₁_isBehavStrat tree T, cfrAvgStrat₂_isBehavStrat tree T,
    fun σ₁' hσ₁' => ?_, fun σ₂' hσ₂' => ?_⟩
  · linarith [hdev1 σ₁' hσ₁', h2self]
  · linarith [hdev2 σ₂' hσ₂', h1self]

end AverageStrategyAndCFR

/-! ## §3 Kernel-Verified Imperfect-Information Benchmark (2-Card Kuhn-Style Poker) -/

section MiniKuhnBenchmark

/-- Uniform 50/50 chance distribution over `Fin 2` (`0 = High`, `1 = Low`). -/
def halfFin2 : Fin 2 → ℚ := fun _ => 1 / 2

theorem halfFin2_isMixed : IsMixed halfFin2 := by
  refine ⟨fun _ => by norm_num [halfFin2], ?_⟩
  simp [halfFin2]

/-- **2-Card Imperfect-Information Kuhn-Style Poker (`miniKuhnTree`)**:
- `I₁ = Bool` (Player 1 sees private card: `true = High`, `false = Low`), `A₁ = Bool`
  (`true = Bet`, `false = Check`).
- `I₂ = Unit` (Player 2 does NOT see Player 1's card — genuine imperfect information!),
  `A₂ = Bool` (`true = Call`, `false = Fold`).
- Chance deals `High` (`0`) or `Low` (`1`) with probability `1/2` each:
  * If P1 **Checks**: showdown at pot `1` (`+1` on `High`, `-1` on `Low`).
  * If P1 **Bets**: P2 chooses `Call` (showdown at pot `2`: `+2` on `High`, `-2` on `Low`)
    or `Fold` (`+1` to P1 regardless of card — enabling P1 to bluff with `Low`!). -/
def miniKuhnTree : EFTree Bool Unit Bool Bool :=
  .chance 2 halfFin2 halfFin2_isMixed fun ω =>
    if ω = 0 then
      -- High card (`true`)
      .p1 true fun a =>
        if a then
          .p2 () fun b => if b then .leaf 2 else .leaf 1
        else
          .leaf 1
    else
      -- Low card (`false`)
      .p1 false fun a =>
        if a then
          .p2 () fun b => if b then .leaf (-2) else .leaf 1
        else
          .leaf (-1)

/-- `miniKuhnTree` satisfies Player-1 Perfect Recall. -/
theorem miniKuhn_perfectRecall₁ : PerfectRecall₁ miniKuhnTree := by
  refine ⟨fun _ => [], fun ω => ?_⟩
  fin_cases ω <;>
    (dsimp [miniKuhnTree, HasPerfectRecall₁];
     refine ⟨rfl, by simp, fun a => ?_⟩;
     cases a <;> simp [HasPerfectRecall₁])

/-- `miniKuhnTree` satisfies Player-2 Perfect Recall. -/
theorem miniKuhn_perfectRecall₂ : PerfectRecall₂ miniKuhnTree := by
  refine ⟨fun _ => [], fun ω => ?_⟩
  fin_cases ω <;>
    (dsimp [miniKuhnTree, EFTree.flip, HasPerfectRecall₁];
     intro a;
     cases a;
     · trivial
     · refine ⟨rfl, by simp, fun b => ?_⟩;
       cases b <;> trivial)

/-- Exact Nash Player-1 bluffing strategy: always `Bet` with `High`, bluff (`Bet`) with `1/3` and
`Check` with `2/3` on `Low`! -/
def miniKuhnStrat₁ : Bool → Bool → ℚ
  | true, true => 1
  | true, false => 0
  | false, true => 1 / 3
  | false, false => 2 / 3

/-- Exact Nash Player-2 calling strategy: `Call` with `2/3`, `Fold` with `1/3`! -/
def miniKuhnStrat₂ : Unit → Bool → ℚ
  | (), true => 2 / 3
  | (), false => 1 / 3

/-- Exact rational equilibrium value of 2-card Kuhn poker: `efEval = 1 / 3`. -/
theorem miniKuhn_eq_value : efEval miniKuhnStrat₁ miniKuhnStrat₂ miniKuhnTree = 1 / 3 := by
  simp [miniKuhnTree, halfFin2, Fin.sum_univ_two, miniKuhnStrat₁, miniKuhnStrat₂]
  norm_num

/-- **Kernel-Verified Exact `0`-Nash Bluffing Equilibrium** of `miniKuhnTree`! -/
theorem miniKuhn_exact_nash :
    IsEpsEFNash miniKuhnTree 0 miniKuhnStrat₁ miniKuhnStrat₂ := by
  have hσ₁ : IsBehavStrat miniKuhnStrat₁ := fun info => by
    cases info <;>
      exact ⟨fun a => by cases a <;> norm_num [miniKuhnStrat₁],
        by norm_num [Fintype.sum_bool, miniKuhnStrat₁]⟩
  have hσ₂ : IsBehavStrat miniKuhnStrat₂ := fun () =>
    ⟨fun b => by cases b <;> norm_num [miniKuhnStrat₂],
      by norm_num [Fintype.sum_bool, miniKuhnStrat₂]⟩
  refine ⟨hσ₁, hσ₂, fun σ₁' hσ₁' => ?_, fun σ₂' hσ₂' => ?_⟩
  · rw [miniKuhn_eq_value]
    have hH : σ₁' true true + σ₁' true false = 1 := by simpa [Fintype.sum_bool] using (hσ₁' true).2
    have hL : σ₁' false true + σ₁' false false = 1 := by
      simpa [Fintype.sum_bool] using (hσ₁' false).2
    have hHnn := (hσ₁' true).1 false
    simp [miniKuhnTree, halfFin2, Fin.sum_univ_two, miniKuhnStrat₂]
    linarith
  · rw [miniKuhn_eq_value]
    have hC : σ₂' () true + σ₂' () false = 1 := by simpa [Fintype.sum_bool] using (hσ₂' ()).2
    simp [miniKuhnTree, halfFin2, Fin.sum_univ_two, miniKuhnStrat₁]
    linarith

/-- **Executable `cfrSelfPlay` Kernel Verification on `miniKuhnTree`**:
Verifies exact rational step-1 counterfactual regrets and step-1 regret-matched strategies
directly in Lean's kernel! Starting from uniform `(1/2, 1/2)` at `t = 0`:
- P1's step-1 counterfactual regret on `(High, Bet)` is `+1/8`, on `(High, Check)` is `-1/8`;
- P2's step-1 counterfactual regret on `((), Call)` is `+1/4`, on `((), Fold)` is `-1/4`;
- Therefore at `t = 1`, `cfrStrat₁` immediately puts weight `1` on `Bet` with `High` and
  `cfrStrat₂` puts weight `1` on `Call`! -/
theorem miniKuhn_cfr_step1_verified :
    (cfrSelfPlay miniKuhnTree 1).1 true true = 1 / 8 ∧
    (cfrSelfPlay miniKuhnTree 1).1 true false = -1 / 8 ∧
    (cfrSelfPlay miniKuhnTree 1).2 () true = 1 / 4 ∧
    (cfrSelfPlay miniKuhnTree 1).2 () false = -1 / 4 ∧
    cfrStrat₁ miniKuhnTree 1 true true = 1 ∧
    cfrStrat₂ miniKuhnTree 1 () true = 1 := by
  have h1 : (cfrSelfPlay miniKuhnTree 1).1 true true = 1 / 8 := by
    simp [cfrSelfPlay, cfrStep, blackwellDist, cfRegret₁, cfVal₁,
      miniKuhnTree, halfFin2, Fin.sum_univ_two]; norm_num
  have h2 : (cfrSelfPlay miniKuhnTree 1).1 true false = -1 / 8 := by
    simp [cfrSelfPlay, cfrStep, blackwellDist, cfRegret₁, cfVal₁,
      miniKuhnTree, halfFin2, Fin.sum_univ_two]; norm_num
  have h3 : (cfrSelfPlay miniKuhnTree 1).2 () true = 1 / 4 := by
    simp [cfrSelfPlay, cfrStep, blackwellDist, cfRegret₂, cfRegret₁, cfVal₁,
      miniKuhnTree, EFTree.flip, halfFin2, Fin.sum_univ_two]; norm_num
  have h4 : (cfrSelfPlay miniKuhnTree 1).2 () false = -1 / 4 := by
    simp [cfrSelfPlay, cfrStep, blackwellDist, cfRegret₂, cfRegret₁, cfVal₁,
      miniKuhnTree, EFTree.flip, halfFin2, Fin.sum_univ_two]; norm_num
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · have hsum1 : ∑ w : Bool, max 0 ((cfrSelfPlay miniKuhnTree 1).1 true w) = 1 / 8 := by
      rw [Fintype.sum_bool, h1, h2]; norm_num
    unfold cfrStrat₁ blackwellDist
    rw [hsum1]
    norm_num [h1]
  · have hsum2 : ∑ w : Bool, max 0 ((cfrSelfPlay miniKuhnTree 1).2 () w) = 1 / 4 := by
      rw [Fintype.sum_bool, h3, h4]; norm_num
    unfold cfrStrat₂ blackwellDist
    rw [hsum2]
    norm_num [h3]

end MiniKuhnBenchmark

end Rati.LogicalInduction.ExtensiveCFR
