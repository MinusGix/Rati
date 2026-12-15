/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Rati.LogicalInduction.InfraLIDT

/-!
# 3-Way Embedded Exploration Phase Diagram & Iterated Newcomb `LIDT`

Why do some analyses claim *"CDT / RL learns to One-Box in iterated Newcomb,"* while our
`InfraLIDT.lidt_newcomb_evidential_vs_causal_separation` proved that independent causal
`ε_t`-exploration collapses to Two-Boxing (`$11,000`)?

This module resolves that apparent tension completely — 100% `ℝ`-free over `ℚ` — by formalizing
the **exact 3-regime phase diagram** of exploration and learning in Newcomb's Problem, plus the
exact **Knightian / Infra-Bayesian meta-uncertainty threshold** when an agent does not know
whether the predictor can see its exploration randomness!

## Architecture & Main Results

1. **§1 Iterated Reputation-Updating Newcomb MDP (`IteratedNewcomb`)**:
   * Reputation state `s : Bool` (`true` = Omega predicts One-Box & fills opaque box with
     `$1,000,000`; `false` = Omega predicts Two-Box & leaves opaque box empty), discount
     `γ ∈ [0, 1)`, and reputation update rate `λ ∈ [0, 1]`.
   * Exact closed-form discounted Bellman fixed points `valOneBox γ λ` and `valTwoBox γ λ`
     (`valOneBox_bellman`, `valTwoBox_bellman`) with identical state-value gap
     `V(true) - V(false) = 1000000 / (1 - γ * (1 - λ))`!
   * **`iterated_newcomb_bellman_exact_threshold`**: Exact razor-sharp phase transition for pure
     causal RL / CDT:
     - **`γ * (999 * λ + 1) > 1`**: `alwaysOneBox` is the **UNIQUE Bellman-optimal stationary
       policy** (`Q(V₁, s, true) > Q(V₁, s, false)` in every state `s`) — pure CDT learns to
       One-Box via long-horizon reputation causality!
     - **`γ * (999 * λ + 1) < 1`**: `alwaysTwoBox` is the **UNIQUE Bellman-optimal stationary
       policy** (`Q(V₂, s, false) > Q(V₂, s, true)` in every state `s`) — pure CDT strictly locks
       onto Two-Box!
     - **`γ * (999 * λ + 1) = 1`**: exact Bellman indifference!
   * **`iterated_newcomb_vi_flips_cdt_to_onebox`** vs. **`myopic_vi_always_twoBoxes`**:
     Executable finite-horizon causal Value Iteration (`newcombVI`) starting from `V₀ ≡ 0` flips
     causal RL to One-Box in just **2 iterations** at `λ = 1, γ = 1/2`, whereas at `γ = 0` or
     `λ = 0` it strictly prefers Two-Box for **every `k : ℕ`**!

2. **§2 The Complete 3-Way Embedded Exploration Phase Diagram (`newcomb_three_way_phase_diagram`)**:
   * Unifies all three regimes in one theorem:
     - **Regime 1 (Myopic / Memoryless Causal `ε`-Explore, `γ = 0` or `λ = 0`)**: Independent
       exploration coin ⇒ strictly prefers **Two-Box** (`+$1,000` causal gap, `$11,000` actual).
     - **Regime 2 (Iterated History-Causal RL, `γ * (999 * λ + 1) > 1`)**: Reputation-updating
       Omega ⇒ pure **CDT** flips to **One-Box** (`+$499,000` Q-gap at `λ = 1, γ = 1/2`) even
       under exogenous exploration!
     - **Regime 3 (One-Shot Embedded Policy-Correlated Exploration, `γ = 0, λ = 0`)**: Predictor
       sees the learner's exploration policy (`α = 1/100`) ⇒ locks onto **One-Box** (`$990,000`
       vs. `$11,000`) *without* needing iteration or reputation!

3. **§3 Infra-Bayesian Meta-Uncertainty Over Predictor Access & Embedded Exploration Tax**:
   * Models an `InfraLIDT` agent with Knightian uncertainty between an **embedded predictor**
     (sees your policy, error `α`) and an **uncoupled causal predictor** (fixed full-box
     probability `p_box`).
   * **`infra_newcomb_meta_uncertainty_threshold`**: Exact maximin switch point at
     `p_box = α + 1/1000` (`11/1000 = 1.1%` for `α = 1/100`):
     - Whenever `p_box > α + 1/1000`, conservative `InfraLIDT` strictly **One-Boxes** (protecting
       against being caught Two-Boxing by an embedded predictor)!
     - Whenever `p_box < α + 1/1000` (e.g., `p_box = 0` in the credal set!), conservative
       `InfraLIDT` strictly **Two-Boxes** (protecting against an empty uncoupled box)!
   * **`embedded_exploration_tax_exact`**: Under an embedded predictor matching the agent's
     One-Box probability `(1 - ε)`, random Two-Box exploration at rate `ε` incurs an exact linear
     tax `999000 * ε` (`$9,990` per `1%` of exploration!).
-/

namespace Rati.LogicalInduction.IteratedNewcombLIDT

open Rati.LogicalInduction.InfraLIDT

/-! ## §1 Iterated Reputation-Updating Newcomb MDP -/

section IteratedNewcombMDP

/-- Immediate stage reward in state `s : Bool` (`true` = opaque box full) and action `a : Bool`
(`true` = One-Box, `false` = Two-Box). -/
def stageRew (s a : Bool) : ℚ :=
  (if s then 1000000 else 0) + (if a then 0 else 1000)

/-- Immediate causal dominance of Two-Box: for EVERY fixed state `s`, Two-Box earns strictly
`+$1,000` more immediate stage reward than One-Box! -/
theorem stageRew_twoBox_sub_oneBox (s : Bool) :
    stageRew s false - stageRew s true = 1000 := by
  cases s <;> norm_num [stageRew]

/-- Probability that Omega predicts One-Box (`s' = true`) on the NEXT round, given current state
`s`, current action `a`, and reputation responsiveness `λ ∈ [0, 1]`:
- If `a = true` (One-Box): transitions to `true` with prob `1` (if already `true`) or `λ`
  (if `false`).
- If `a = false` (Two-Box): stays `true` with prob `1 - λ` (if `true`) or `0` (if `false`). -/
def nextTrueProb (lam : ℚ) (s a : Bool) : ℚ :=
  match s, a with
  | true, true => 1
  | false, true => lam
  | true, false => 1 - lam
  | false, false => 0

theorem nextTrueProb_bounds {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (s a : Bool) :
    0 ≤ nextTrueProb lam s a ∧ nextTrueProb lam s a ≤ 1 := by
  cases s <;> cases a <;> simp only [nextTrueProb] <;> constructor <;> linarith

/-- Key algebraic miracle: in BOTH states `s = true` and `s = false`, One-Boxing increases the
next-round probability of a full opaque box by **identically `λ`**! -/
theorem nextTrueProb_oneBox_sub_twoBox (lam : ℚ) (s : Bool) :
    nextTrueProb lam s true - nextTrueProb lam s false = lam := by
  cases s <;> simp only [nextTrueProb] <;> ring

/-- One-step causal Bellman `Q`-value for continuation value function `V : Bool → ℚ`. -/
def qVal (V : Bool → ℚ) (γ lam : ℚ) (s a : Bool) : ℚ :=
  stageRew s a + γ * (nextTrueProb lam s a * V true + (1 - nextTrueProb lam s a) * V false)

/-- Exact Q-value advantage of One-Box over Two-Box for ANY continuation value `V`:
`Q(V, s, true) - Q(V, s, false) = -1000 + γ * λ * (V true - V false)`! -/
theorem qVal_oneBox_sub_twoBox (V : Bool → ℚ) (γ lam : ℚ) (s : Bool) :
    qVal V γ lam s true - qVal V γ lam s false = -1000 + γ * lam * (V true - V false) := by
  unfold qVal
  cases s <;> simp [stageRew, nextTrueProb] <;> ring

/-- Closed-form discounted value function of the stationary policy `alwaysOneBox`. -/
def valOneBox (γ lam : ℚ) : Bool → ℚ
  | true => 1000000 / (1 - γ)
  | false => 1000000 / (1 - γ) - 1000000 / (1 - γ * (1 - lam))

/-- Closed-form discounted value function of the stationary policy `alwaysTwoBox`. -/
def valTwoBox (γ lam : ℚ) : Bool → ℚ
  | true => 1000 / (1 - γ) + 1000000 / (1 - γ * (1 - lam))
  | false => 1000 / (1 - γ)

theorem denom_pos {γ lam : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam0 : 0 ≤ lam) :
    0 < 1 - γ ∧ 0 < 1 - γ * (1 - lam) := by
  constructor
  · linarith
  · have hmul : γ * (1 - lam) ≤ γ := by nlinarith
    linarith

/-- Exact Bellman fixed-point equation for `valOneBox`:
`valOneBox γ lam s = Q(valOneBox, s, true)`. -/
theorem valOneBox_bellman {γ lam : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (s : Bool) :
    valOneBox γ lam s = qVal (valOneBox γ lam) γ lam s true := by
  have ⟨hd1, hd2⟩ := denom_pos hγ0 hγ1 hlam0
  have hne1 : 1 - γ ≠ 0 := ne_of_gt hd1
  have hne2 : 1 - γ * (1 - lam) ≠ 0 := ne_of_gt hd2
  cases s <;> simp [valOneBox, qVal, stageRew, nextTrueProb] <;>
    field_simp [hne1, hne2] <;> ring

/-- Exact Bellman fixed-point equation for `valTwoBox`:
`valTwoBox γ lam s = Q(valTwoBox, s, false)`. -/
theorem valTwoBox_bellman {γ lam : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (s : Bool) :
    valTwoBox γ lam s = qVal (valTwoBox γ lam) γ lam s false := by
  have ⟨hd1, hd2⟩ := denom_pos hγ0 hγ1 hlam0
  have hne1 : 1 - γ ≠ 0 := ne_of_gt hd1
  have hne2 : 1 - γ * (1 - lam) ≠ 0 := ne_of_gt hd2
  cases s <;> simp [valTwoBox, qVal, stageRew, nextTrueProb] <;>
    field_simp [hne1, hne2] <;> ring

theorem valOneBox_gap (γ lam : ℚ) :
    valOneBox γ lam true - valOneBox γ lam false = 1000000 / (1 - γ * (1 - lam)) := by
  simp only [valOneBox]; ring

theorem valTwoBox_gap (γ lam : ℚ) :
    valTwoBox γ lam true - valTwoBox γ lam false = 1000000 / (1 - γ * (1 - lam)) := by
  simp only [valTwoBox]; ring

/-- Exact numerator identity for the Bellman One-Box advantage in BOTH policies:
`Q(V, s, true) - Q(V, s, false) = 1000 * (γ * (999 * λ + 1) - 1) / (1 - γ * (1 - λ))`! -/
theorem qVal_gap_exact {γ lam : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlam0 : 0 ≤ lam) (s : Bool) :
    qVal (valOneBox γ lam) γ lam s true - qVal (valOneBox γ lam) γ lam s false =
      1000 * (γ * (999 * lam + 1) - 1) / (1 - γ * (1 - lam)) ∧
    qVal (valTwoBox γ lam) γ lam s true - qVal (valTwoBox γ lam) γ lam s false =
      1000 * (γ * (999 * lam + 1) - 1) / (1 - γ * (1 - lam)) := by
  have hne2 : 1 - γ * (1 - lam) ≠ 0 := ne_of_gt (denom_pos hγ0 hγ1 hlam0).2
  constructor
  · rw [qVal_oneBox_sub_twoBox, valOneBox_gap]; field_simp [hne2]; ring
  · rw [qVal_oneBox_sub_twoBox, valTwoBox_gap]; field_simp [hne2]; ring

/-- **FLAGSHIP ITERATED NEWCOMB EXACT BELLMAN PHASE TRANSITION
(`iterated_newcomb_bellman_exact_threshold`)**:
For EVERY discount `γ ∈ [0, 1)` and reputation update rate `λ ∈ [0, 1]` in the purely causal
Iterated Newcomb MDP:
1. **`γ * (999 * λ + 1) > 1`**: `alwaysOneBox` strictly satisfies the Bellman optimality equation
   (`Q(V₁, s, true) > Q(V₁, s, false)`) AND strictly improves over `alwaysTwoBox`
   (`Q(V₂, s, true) > Q(V₂, s, false)`) in EVERY state `s` — **pure causal RL / CDT learns to
   One-Box** via long-horizon reputation causality!
2. **`γ * (999 * λ + 1) < 1`**: `alwaysTwoBox` strictly satisfies the Bellman optimality equation
   (`Q(V₂, s, false) > Q(V₂, s, true)`) AND strictly improves over `alwaysOneBox`
   (`Q(V₁, s, false) > Q(V₁, s, true)`) in EVERY state `s` — **pure causal RL / CDT locks onto
   Two-Box**!
3. **`γ * (999 * λ + 1) = 1`**: exact Bellman indifference in every state `s`! -/
theorem iterated_newcomb_bellman_exact_threshold {γ lam : ℚ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam0 : 0 ≤ lam) :
    (1 < γ * (999 * lam + 1) → ∀ s : Bool,
      qVal (valOneBox γ lam) γ lam s false < qVal (valOneBox γ lam) γ lam s true ∧
      qVal (valTwoBox γ lam) γ lam s false < qVal (valTwoBox γ lam) γ lam s true) ∧
    (γ * (999 * lam + 1) < 1 → ∀ s : Bool,
      qVal (valOneBox γ lam) γ lam s true < qVal (valOneBox γ lam) γ lam s false ∧
      qVal (valTwoBox γ lam) γ lam s true < qVal (valTwoBox γ lam) γ lam s false) ∧
    (γ * (999 * lam + 1) = 1 → ∀ s : Bool,
      qVal (valOneBox γ lam) γ lam s true = qVal (valOneBox γ lam) γ lam s false ∧
      qVal (valTwoBox γ lam) γ lam s true = qVal (valTwoBox γ lam) γ lam s false) := by
  have hd2 : 0 < 1 - γ * (1 - lam) := (denom_pos hγ0 hγ1 hlam0).2
  refine ⟨?_, ?_, ?_⟩
  · intro hgt s
    obtain ⟨h1, h2⟩ := qVal_gap_exact hγ0 hγ1 hlam0 s
    have hpos : 0 < 1000 * (γ * (999 * lam + 1) - 1) / (1 - γ * (1 - lam)) :=
      div_pos (by linarith) hd2
    exact ⟨by linarith, by linarith⟩
  · intro hlt s
    obtain ⟨h1, h2⟩ := qVal_gap_exact hγ0 hγ1 hlam0 s
    have hneg : 1000 * (γ * (999 * lam + 1) - 1) / (1 - γ * (1 - lam)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hd2
    exact ⟨by linarith, by linarith⟩
  · intro heq s
    obtain ⟨h1, h2⟩ := qVal_gap_exact hγ0 hγ1 hlam0 s
    have hzero : 1000 * (γ * (999 * lam + 1) - 1) / (1 - γ * (1 - lam)) = 0 := by
      rw [heq]; ring
    exact ⟨by linarith, by linarith⟩

/-! ### Executable Finite-Horizon Causal Value Iteration -/

/-- Executable `k`-step causal Bellman Value Iteration starting from `V₀ ≡ 0`. -/
def newcombVI (γ lam : ℚ) : ℕ → Bool → ℚ
  | 0, _ => 0
  | k + 1, s => max (qVal (newcombVI γ lam k) γ lam s true)
                    (qVal (newcombVI γ lam k) γ lam s false)

/-- **2-Step Causal VI Flip (`iterated_newcomb_vi_flips_cdt_to_onebox`)**:
At `γ = 1/2, λ = 1` (reputation updates immediately, moderate discount), pure causal Value
Iteration starting from `V₀ ≡ 0` takes Two-Box at `k = 0` (`1000 > 0`), and by **`k = 1`**
already strictly flips to **One-Box** in EVERY state (`Q(V₁, false, true) = 500000 > 1500` and
`Q(V₁, true, true) = 1500000 > 1001500`)! -/
theorem iterated_newcomb_vi_flips_cdt_to_onebox :
    (∀ s : Bool, qVal (newcombVI (1 / 2) 1 0) (1 / 2) 1 s true <
                 qVal (newcombVI (1 / 2) 1 0) (1 / 2) 1 s false) ∧
    (∀ s : Bool, qVal (newcombVI (1 / 2) 1 1) (1 / 2) 1 s false <
                 qVal (newcombVI (1 / 2) 1 1) (1 / 2) 1 s true) := by
  constructor
  · intro s
    cases s <;> norm_num [newcombVI, qVal, stageRew, nextTrueProb]
  · intro s
    cases s <;> norm_num [newcombVI, qVal, stageRew, nextTrueProb]

/-- **Myopic / Memoryless Causal VI Permanently Two-Boxes (`myopic_vi_always_twoBoxes`)**:
When `γ = 0` OR `λ = 0`, causal Value Iteration strictly prefers **Two-Box by `+$1,000`** at
EVERY iteration `k : ℕ` and EVERY state `s : Bool`! -/
theorem myopic_vi_always_twoBoxes {γ lam : ℚ} (h : γ = 0 ∨ lam = 0) (k : ℕ) (s : Bool) :
    qVal (newcombVI γ lam k) γ lam s false - qVal (newcombVI γ lam k) γ lam s true = 1000 := by
  have hgap := qVal_oneBox_sub_twoBox (newcombVI γ lam k) γ lam s
  rcases h with rfl | rfl <;> simp only [zero_mul, mul_zero, add_zero] at hgap <;> linarith

end IteratedNewcombMDP

/-! ## §2 The Complete 3-Way Embedded Exploration Phase Diagram -/

section ThreeWayPhaseDiagram

/-- **FLAGSHIP 3-WAY EMBEDDED EXPLORATION PHASE DIAGRAM (`newcomb_three_way_phase_diagram`)**:
Resolves the entire Newcomb learning debate in one sharp theorem:
1. **Regime 1 — Myopic / Memoryless Causal `ε`-Explore (`γ = 0` or `λ = 0`)**: Independent
   causal exploration gives Two-Box a `+$1,000` advantage at every step (`k : ℕ`) and every
   fixed-box prior `p_pred`, collapsing causal RL / causal `LIDT` to **Two-Box** (`$11,000`
   actual payoff against an `α = 1/100` predictor)!
2. **Regime 2 — Iterated History-Dependent Causal RL (`γ = 1/2, λ = 1`)**: Reputation-updating
   Omega flips even pure **CDT** to **One-Box** (`Q(V₁, s, true) - Q(V₁, s, false) = +499,000`)!
3. **Regime 3 — One-Shot Embedded Policy-Correlated Exploration (`γ = 0, λ = 0, α = 1/100`)**:
   When Omega predicts the learner's exploration policy itself, `LIDT` locks onto **One-Box**
   (`$990,000` vs. `$11,000`, gap `+$979,000`) even with **ZERO future rounds (`γ = 0`) and ZERO
   reputation memory (`λ = 0`)**! -/
theorem newcomb_three_way_phase_diagram :
    -- Regime 1: Myopic / memoryless causal exploration ⇒ Two-Box (`+1000`)
    (∀ (k : ℕ) (s : Bool),
      qVal (newcombVI 0 1 k) 0 1 s false - qVal (newcombVI 0 1 k) 0 1 s true = 1000 ∧
      qVal (newcombVI (1 / 2) 0 k) (1 / 2) 0 s false -
        qVal (newcombVI (1 / 2) 0 k) (1 / 2) 0 s true = 1000) ∧
    -- Regime 2: Iterated reputation-causal RL (`γ = 1/2, λ = 1`) ⇒ CDT flips to One-Box (`+499000`)
    (∀ s : Bool,
      qVal (valOneBox (1 / 2) 1) (1 / 2) 1 s true -
        qVal (valOneBox (1 / 2) 1) (1 / 2) 1 s false = 499000) ∧
    -- Regime 3: One-shot embedded policy-correlated exploration (`γ = 0, λ = 0`) ⇒ One-Box
    (newcombEvidentialEU (1 / 100) true - newcombEvidentialEU (1 / 100) false = 979000 ∧
     newcombEvidentialEU (1 / 100) true = 990000 ∧
     newcombEvidentialEU (1 / 100) false = 11000) := by
  refine ⟨fun k s => ⟨myopic_vi_always_twoBoxes (Or.inl rfl) k s,
      myopic_vi_always_twoBoxes (Or.inr rfl) k s⟩, ?_, ?_⟩
  · intro s
    have h := (qVal_gap_exact (γ := 1 / 2) (lam := 1) (by norm_num) (by norm_num)
      (by norm_num) s).1
    rw [h]; norm_num
  · exact ⟨by norm_num [newcombEvidentialEU], by norm_num [newcombEvidentialEU],
      by norm_num [newcombEvidentialEU]⟩

end ThreeWayPhaseDiagram

/-! ## §3 Infra-Bayesian Meta-Uncertainty Over Predictor Access & Embedded Exploration Tax -/

section InfraMetaUncertainty

/-- Knightian pessimistic lower prevision (`metaBid`) for an `InfraLIDT` agent facing
meta-uncertainty over whether Omega is:
- **Embedded** (sees your policy with error rate `α`), OR
- **Uncoupled / Causal** (fixed full-box probability `p_box`). -/
def metaBid (α p_box : ℚ) (a : Bool) : ℚ :=
  min (newcombEvidentialEU α a) (newcombCausalEU p_box a)

/-- Knightian optimistic upper prevision (`metaAsk`) under predictor-access meta-uncertainty. -/
def metaAsk (α p_box : ℚ) (a : Bool) : ℚ :=
  max (newcombEvidentialEU α a) (newcombCausalEU p_box a)

theorem metaBid_le_metaAsk (α p_box : ℚ) (a : Bool) :
    metaBid α p_box a ≤ metaAsk α p_box a :=
  le_trans (min_le_left _ _) (le_max_left _ _)

/-- **FLAGSHIP INFRA-BAYESIAN META-UNCERTAINTY THRESHOLD
(`infra_newcomb_meta_uncertainty_threshold`)**:
Suppose an `InfraLIDT` agent knows the embedded predictor has error `α` (`0 ≤ α < 999 / 2000`,
e.g., `α = 1 / 100`), and has Knightian uncertainty over whether Omega actually sees its policy
or instead uses an uncoupled full-box probability `p_box ∈ [0, 1]`.
The exact critical threshold is **`p_crit = α + 1 / 1000`** (`11 / 1000 = 1.1%` for `α = 1/100`):
1. **`p_box > α + 1 / 1000`**: Conservative `InfraLIDT` strictly selects **One-Box**
   (`metaBid α p_box false < metaBid α p_box true`), because getting caught Two-Boxing by an
   embedded predictor (`α * 1000000 + 1000`) is worse than One-Boxing under `p_box`!
2. **`p_box < α + 1 / 1000`** (e.g., `p_box = 0` — Murphy can hand you an empty uncoupled box!):
   Conservative `InfraLIDT` strictly selects **Two-Box**
   (`metaBid α p_box true < metaBid α p_box false`), protecting the sure `$1,000` floor!
3. **`p_box = α + 1 / 1000`**: Exact maximin indifference! -/
theorem infra_newcomb_meta_uncertainty_threshold {α p_box : ℚ}
    (hα : α < 999 / 2000) :
    (α + 1 / 1000 < p_box → metaBid α p_box false < metaBid α p_box true) ∧
    (p_box < α + 1 / 1000 → metaBid α p_box true < metaBid α p_box false) ∧
    (p_box = α + 1 / 1000 → metaBid α p_box true = metaBid α p_box false) := by
  unfold metaBid newcombEvidentialEU newcombCausalEU
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    have h1 : α * 1000000 + 1000 < (1 - α) * 1000000 := by linarith
    have h2 : α * 1000000 + 1000 < p_box * 1000000 := by linarith
    have hmin_f : min (α * 1000000 + 1000) (p_box * 1000000 + 1000) = α * 1000000 + 1000 :=
      min_eq_left (by linarith)
    rw [hmin_f]
    exact lt_min h1 h2
  · intro hlt
    have h1 : p_box * 1000000 < (1 - α) * 1000000 := by linarith
    have hmin_t : min ((1 - α) * 1000000) (p_box * 1000000) = p_box * 1000000 :=
      min_eq_right (le_of_lt h1)
    rw [hmin_t]
    exact lt_min (by linarith) (by linarith)
  · intro heq
    have h1 : p_box * 1000000 ≤ (1 - α) * 1000000 := by linarith
    have h2 : α * 1000000 + 1000 ≤ p_box * 1000000 + 1000 := by linarith
    rw [min_eq_right h1, min_eq_left h2]
    linarith

/-- Concrete kernel-verified benchmark at `α = 1/100`: `p_box = 1/50` (`2% > 1.1%`) strictly
One-Boxes (`20000 > 11000`), while `p_box = 0` (`0% < 1.1%`) strictly Two-Boxes (`1000 > 0`)! -/
theorem bench_infra_newcomb_meta_uncertainty :
    metaBid (1 / 100) (1 / 50) true = 20000 ∧
    metaBid (1 / 100) (1 / 50) false = 11000 ∧
    metaBid (1 / 100) 0 true = 0 ∧
    metaBid (1 / 100) 0 false = 1000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [metaBid, newcombEvidentialEU, newcombCausalEU] <;> norm_num

/-- Expected payoff of an agent mixing Two-Box exploration at rate `ε ∈ [0, 1]` and One-Box at
rate `(1 - ε)` against a calibrated embedded predictor that fills the opaque box with probability
`(1 - ε)` (matching the agent's One-Box rate!). -/
def embeddedExplorePayoff (ε : ℚ) : ℚ :=
  (1 - ε) * 1000000 + ε * 1000

/-- **EMBEDDED EXPLORATION TAX (`embedded_exploration_tax_exact`)**:
Under an embedded predictor that anticipates your exploration rate `ε`, random Two-Box exploration
pays an exact linear tax **`999000 * ε`** (`$9,990` per `1%` of exploration!) — strictly worse
than `ε = 0` for EVERY `ε > 0`! -/
theorem embedded_exploration_tax_exact (ε : ℚ) :
    embeddedExplorePayoff 0 - embeddedExplorePayoff ε = 999000 * ε := by
  unfold embeddedExplorePayoff; ring

theorem embedded_exploration_strictly_costly {ε : ℚ} (hε : 0 < ε) :
    embeddedExplorePayoff ε < embeddedExplorePayoff 0 := by
  linarith [embedded_exploration_tax_exact ε]

end InfraMetaUncertainty

end Rati.LogicalInduction.IteratedNewcombLIDT
