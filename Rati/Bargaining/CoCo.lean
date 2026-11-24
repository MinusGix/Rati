/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Rati.Bargaining.Axiomatic
import Rati.Bargaining.Shapley

/-!
# CoCo Value, Strategic Games, and Threat Vulnerability

This module formalizes the strategic-game and CoCo-value portions of Diffractor's bargaining
sequence Posts 1, 2 (scale-shift invariance), and 3 (*Unifying Bargaining Notions 1/2 & 2/2* and
*Less Threat-Dependent Bargaining Solutions 3/2*), completely `ℝ`-free over an arbitrary linearly
ordered field `R` (e.g., `ℚ` or `ℝ`). See `Rati.Bargaining.Axiomatic` for 2-player axiomatic
bargaining (Nash, Kalai–Smorodinsky, Virtual-Currency Bridge, and ROSE Bargaining).

1. **§1 2-Player CoCo Value & Kalai–Kalai Axioms (Posts 1 & 3)**:
   * Canonical Cooperation / Competition decomposition (`coopPayoff`, `compPayoff₁`,
     `compPayoff₂`) and its uniqueness (`decomp_unique`).
   * `IsMaxSurplus`, `IsZeroSumValue`, `HasCoCoValue` (unique via `hasCoCoValue_unique`).
   * All core Kalai–Kalai axioms: `coco_pareto`, `coco_shift_invariance`,
     `coco_collective_scale`, `coco_symmetry`, `coco_payoff_dominance`,
     `coco_action_monotonicity`, and `coco_redundant_strategy_invariance`.
   * **Post 3 Axiomatic Lower-Bound Mechanism (`axioms_force_coco_lower`)**:
     Formalizes Diffractor's exact explanation of why Action Monotonicity + Payoff Dominance
     + Shift Invariance + Pareto Efficiency forces any solution to reward minimax threats.

2. **§2 Worked Examples (Post 1)**:
   * `hotdogGame` (Beach & Airport hotdog sellers over `ℚ`):
     `hotdogGame_cocoValue : HasCoCoValue hotdogGame 100 150`.

3. **§3 `n`-Player CoCo Decomposition & Scale-Shift Invariance (Posts 1 & 2)**:
   * `coalitionCompPayoff`: Diffractor's `2^{n-1}` subgames (`S` vs `N \ S`).
   * `coalitionCompGame_zero_sum`: Every proper `S` vs `N \ S` subgame is strictly zero-sum.
   * `sum_coalitionCompPayoff_eq_self`: Summing a player's payoffs over all `2^{n-1}`
     coalition subgames recovers `U i` identically (proved via `shapleyVal_eq_coalition_diff`
     from `Rati.Bargaining.Shapley`!).
   * `nPlayerCoCo` & `nPlayerCoCo_efficiency`: General `n`-player CoCo value and efficiency.
   * **Post 2 Scale & Shift Invariance of Coalition-Perfect Harsanyi/CoCo Equilibria**:
     `isHarsanyiSplit_scale_invariance`, `isHarsanyiSplit_shift_invariance`, and their
     `IsCoCoSplit` counterparts via `harsanyiSplit_iff_cocoSplit`.

4. **§4 Threat Vulnerability — The Cruciatus Curse & Correlated Equilibria (Post 3)**:
   * `cruciatus_coco_gain` and `cruciatus_exact_half_extortion`: Adding a costless curse
     inflicting pain `D ≥ 0` leaves cooperation unchanged while extorting exact `+D / 2`
     under CoCo (`$1000` curse → `$500` extortion).
   * `IsCorrelatedEquilibrium`, **`correlatedEquilibrium_convex`** (the set of correlated
     equilibria is convex), and **`correlatedEquilibrium_immune_to_strictly_dominated_curse`**
     (any strictly dominated threat receives zero weight in every correlated equilibrium).
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 2-Player CoCo Value & Kalai–Kalai Axioms (Posts 1 & 3) -/

section TwoPlayerCoCo

variable {A B R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A 2-player strategic game with strategy sets `A, B` (pure or mixed) and
transferable utility payoff functions `u₁, u₂ : A → B → R`. -/
structure TwoPlayerGame (A B R : Type*) where
  u₁ : A → B → R
  u₂ : A → B → R

/-- Pure-cooperation component of a 2-player game: `(u₁ + u₂) / 2` for both players. -/
def TwoPlayerGame.coopPayoff (G : TwoPlayerGame A B R) (a : A) (b : B) : R :=
  (G.u₁ a b + G.u₂ a b) / 2

/-- Pure-competition (zero-sum) component for Player 1: `(u₁ - u₂) / 2`. -/
def TwoPlayerGame.compPayoff₁ (G : TwoPlayerGame A B R) (a : A) (b : B) : R :=
  (G.u₁ a b - G.u₂ a b) / 2

/-- Pure-competition (zero-sum) component for Player 2: `(u₂ - u₁) / 2`. -/
def TwoPlayerGame.compPayoff₂ (G : TwoPlayerGame A B R) (a : A) (b : B) : R :=
  (G.u₂ a b - G.u₁ a b) / 2

theorem TwoPlayerGame.compPayoff_zero_sum (G : TwoPlayerGame A B R) (a : A) (b : B) :
    G.compPayoff₁ a b + G.compPayoff₂ a b = 0 := by
  simp only [compPayoff₁, compPayoff₂]; ring

theorem TwoPlayerGame.decomp_reconstruct₁ (G : TwoPlayerGame A B R) (a : A) (b : B) :
    G.coopPayoff a b + G.compPayoff₁ a b = G.u₁ a b := by
  simp only [coopPayoff, compPayoff₁]; ring

theorem TwoPlayerGame.decomp_reconstruct₂ (G : TwoPlayerGame A B R) (a : A) (b : B) :
    G.coopPayoff a b + G.compPayoff₂ a b = G.u₂ a b := by
  simp only [coopPayoff, compPayoff₂]; ring

/-- **Uniqueness of Cooperation/Competition Decomposition (Post 1)**:
Any decomposition of `(u₁, u₂)` into a pure-cooperation game `(c, c)` plus a zero-sum
game `(z₁, z₂)` (`z₁ + z₂ = 0`) MUST be `c = (u₁ + u₂)/2`, `z₁ = (u₁ - u₂)/2`,
`z₂ = (u₂ - u₁)/2`. -/
theorem TwoPlayerGame.decomp_unique (G : TwoPlayerGame A B R)
    (c z₁ z₂ : A → B → R)
    (hz : ∀ a b, z₁ a b + z₂ a b = 0)
    (h1 : ∀ a b, c a b + z₁ a b = G.u₁ a b)
    (h2 : ∀ a b, c a b + z₂ a b = G.u₂ a b) (a : A) (b : B) :
    c a b = G.coopPayoff a b ∧ z₁ a b = G.compPayoff₁ a b ∧ z₂ a b = G.compPayoff₂ a b := by
  have hz' := hz a b
  have h1' := h1 a b
  have h2' := h2 a b
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coopPayoff, compPayoff₁, compPayoff₂] <;> linarith

/-- `M` is the maximum total social surplus `max_{a, b} (u₁(a, b) + u₂(a, b))`. -/
def IsMaxSurplus (G : TwoPlayerGame A B R) (M : R) : Prop :=
  (∃ a b, G.u₁ a b + G.u₂ a b = M) ∧ ∀ a b, G.u₁ a b + G.u₂ a b ≤ M

/-- `v` is the minimax / saddle-point value of a 2-player zero-sum payoff function `f`:
there exists a saddle strategy pair `(a*, b*)` guaranteeing Player 1 at least `v` and
Player 2 at most `v`. -/
def IsZeroSumValue (f : A → B → R) (v : R) : Prop :=
  ∃ a₀ : A, ∃ b₀ : B, (∀ b, v ≤ f a₀ b) ∧ (∀ a, f a b₀ ≤ v)

omit [IsStrictOrderedRing R] in
theorem isMaxSurplus_unique {G : TwoPlayerGame A B R} {M₁ M₂ : R}
    (h1 : IsMaxSurplus G M₁) (h2 : IsMaxSurplus G M₂) : M₁ = M₂ := by
  rcases h1.1 with ⟨a₁, b₁, rfl⟩
  rcases h2.1 with ⟨a₂, b₂, rfl⟩
  exact le_antisymm (h2.2 a₁ b₁) (h1.2 a₂ b₂)

omit [Field R] [IsStrictOrderedRing R] in
theorem isZeroSumValue_unique {f : A → B → R} {v₁ v₂ : R}
    (h1 : IsZeroSumValue f v₁) (h2 : IsZeroSumValue f v₂) : v₁ = v₂ := by
  rcases h1 with ⟨a₁, b₁, ha₁, hb₁⟩
  rcases h2 with ⟨a₂, b₂, ha₂, hb₂⟩
  exact le_antisymm (le_trans (ha₁ b₂) (hb₂ a₁)) (le_trans (ha₂ b₁) (hb₁ a₂))

/-- **2-Player CoCo Value (Kalai & Kalai 2013; Diffractor Post 1)**:
`(c₁, c₂)` is the CoCo value of `G` when `M = max (u₁ + u₂)` is the maximum cooperative
surplus, `v = val (u₁ - u₂)` is the zero-sum competition value, and
`c₁ = (M + v) / 2`, `c₂ = (M - v) / 2` (equivalently `max ((u₁ + u₂)/2) ± val ((u₁ - u₂)/2)`). -/
def HasCoCoValue (G : TwoPlayerGame A B R) (c₁ c₂ : R) : Prop :=
  ∃ M v : R, IsMaxSurplus G M ∧ IsZeroSumValue (fun a b => G.u₁ a b - G.u₂ a b) v ∧
    c₁ = (M + v) / 2 ∧ c₂ = (M - v) / 2

omit [IsStrictOrderedRing R] in
theorem hasCoCoValue_unique {G : TwoPlayerGame A B R} {c₁ c₂ c₁' c₂' : R}
    (h : HasCoCoValue G c₁ c₂) (h' : HasCoCoValue G c₁' c₂') :
    c₁ = c₁' ∧ c₂ = c₂' := by
  rcases h with ⟨M, v, hM, hv, rfl, rfl⟩
  rcases h' with ⟨M', v', hM', hv', rfl, rfl⟩
  rw [isMaxSurplus_unique hM hM', isZeroSumValue_unique hv hv']
  exact ⟨rfl, rfl⟩

/-- **CoCo Axiom 1 — Pareto Efficiency**: CoCo payoffs sum to the maximum total surplus `M`. -/
theorem coco_pareto {G : TwoPlayerGame A B R} {c₁ c₂ M : R}
    (hC : HasCoCoValue G c₁ c₂) (hM : IsMaxSurplus G M) :
    c₁ + c₂ = M := by
  rcases hC with ⟨M', v, hM', _, rfl, rfl⟩
  rw [isMaxSurplus_unique hM' hM]
  ring

/-- **CoCo Axiom 2 — Shift Invariance**: Adding constants `k₁, k₂` to the two players'
payoffs shifts their CoCo values by `(k₁, k₂)`. -/
theorem coco_shift_invariance {G : TwoPlayerGame A B R} {c₁ c₂ : R} (k₁ k₂ : R)
    (hC : HasCoCoValue G c₁ c₂) :
    HasCoCoValue ⟨fun a b => G.u₁ a b + k₁, fun a b => G.u₂ a b + k₂⟩
      (c₁ + k₁) (c₂ + k₂) := by
  rcases hC with ⟨M, v, ⟨⟨aM, bM, hMeq⟩, hMle⟩, ⟨a₀, b₀, ha₀, hb₀⟩, rfl, rfl⟩
  refine ⟨M + (k₁ + k₂), v + (k₁ - k₂), ?_, ?_, by ring, by ring⟩
  · exact ⟨⟨aM, bM, by dsimp; linarith⟩, fun a b => by dsimp; linarith [hMle a b]⟩
  · exact ⟨a₀, b₀, fun b => by dsimp; linarith [ha₀ b], fun a => by dsimp; linarith [hb₀ a]⟩

/-- **Collective Scale Invariance (Currency Conversion)**: Scaling both players' utilities
by the same positive currency factor `λ > 0` scales their CoCo payoffs by `λ`. -/
theorem coco_collective_scale {G : TwoPlayerGame A B R} {c₁ c₂ lam : R}
    (hlam : 0 < lam) (hC : HasCoCoValue G c₁ c₂) :
    HasCoCoValue ⟨fun a b => lam * G.u₁ a b, fun a b => lam * G.u₂ a b⟩
      (lam * c₁) (lam * c₂) := by
  rcases hC with ⟨M, v, ⟨⟨aM, bM, hMeq⟩, hMle⟩, ⟨a₀, b₀, ha₀, hb₀⟩, rfl, rfl⟩
  refine ⟨lam * M, lam * v, ?_, ?_, by ring, by ring⟩
  · exact ⟨⟨aM, bM, by dsimp; nlinarith⟩,
      fun a b => by dsimp; nlinarith [hMle a b]⟩
  · exact ⟨a₀, b₀, fun b => by dsimp; nlinarith [ha₀ b],
      fun a => by dsimp; nlinarith [hb₀ a]⟩

/-- **Symmetry**: Swapping the two players swaps their CoCo values. -/
theorem coco_symmetry {G : TwoPlayerGame A B R} {c₁ c₂ : R}
    (hC : HasCoCoValue G c₁ c₂) :
    HasCoCoValue ⟨fun b a => G.u₂ a b, fun b a => G.u₁ a b⟩ c₂ c₁ := by
  rcases hC with ⟨M, v, ⟨⟨aM, bM, hMeq⟩, hMle⟩, ⟨a₀, b₀, ha₀, hb₀⟩, rfl, rfl⟩
  refine ⟨M, -v, ?_, ?_, by ring, by ring⟩
  · exact ⟨⟨bM, aM, by dsimp; linarith⟩, fun b a => by dsimp; linarith [hMle a b]⟩
  · exact ⟨b₀, a₀, fun a => by dsimp; linarith [hb₀ a], fun b => by dsimp; linarith [ha₀ b]⟩

/-- **CoCo Axiom 3 — Payoff Dominance**: If Player 1 weakly (resp. strictly) beats Player 2
in every outcome cell, Player 1's CoCo value is weakly (resp. strictly) larger. -/
theorem coco_payoff_dominance {G : TwoPlayerGame A B R} {c₁ c₂ : R}
    (hC : HasCoCoValue G c₁ c₂) (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    c₂ ≤ c₁ := by
  rcases hC with ⟨M, v, _, ⟨a₀, b₀, _, hb₀⟩, rfl, rfl⟩
  have hv : 0 ≤ v := le_trans (sub_nonneg.mpr (hdom a₀ b₀)) (hb₀ a₀)
  linarith

theorem coco_payoff_dominance_strict {G : TwoPlayerGame A B R} {c₁ c₂ : R}
    (hC : HasCoCoValue G c₁ c₂) (hdom : ∀ a b, G.u₂ a b < G.u₁ a b) :
    c₂ < c₁ := by
  rcases hC with ⟨M, v, _, ⟨a₀, b₀, _, hb₀⟩, rfl, rfl⟩
  have hv : 0 < v := lt_of_lt_of_le (sub_pos.mpr (hdom a₀ b₀)) (hb₀ a₀)
  linarith

/-- **CoCo Axiom 5 — Action Monotonicity**: Expanding Player 1's action set along an
embedding `ι : A → A'` can never hurt Player 1's CoCo value!
(This is the exact axiom Diffractor diagnoses in Post 3 as the root of threat dependence.) -/
theorem coco_action_monotonicity {A' : Type*}
    {G : TwoPlayerGame A B R} {G' : TwoPlayerGame A' B R}
    (ι : A → A') (h1 : ∀ a b, G'.u₁ (ι a) b = G.u₁ a b)
    (h2 : ∀ a b, G'.u₂ (ι a) b = G.u₂ a b)
    {c₁ c₂ c₁' c₂' : R}
    (hC : HasCoCoValue G c₁ c₂) (hC' : HasCoCoValue G' c₁' c₂') :
    c₁ ≤ c₁' := by
  rcases hC with ⟨M, v, ⟨⟨aM, bM, hMeq⟩, _⟩, ⟨a₀, b₀, ha₀, _⟩, rfl, rfl⟩
  rcases hC' with ⟨M', v', ⟨_, hM'le⟩, ⟨_, b₀', _, hb₀'⟩, rfl, rfl⟩
  have hMM' : M ≤ M' := by
    have := hM'le (ι aM) bM
    rw [h1, h2] at this
    linarith
  have hvv' : v ≤ v' := by
    have hlo := ha₀ b₀'
    have hhi := hb₀' (ι a₀)
    dsimp only at hlo hhi
    rw [h1, h2] at hhi
    linarith
  linarith

/-- **CoCo Axiom 4 — Redundant Strategy Invariance**: Adding an extra strategy for Player 1
whose payoff pair `(u₁, u₂)` is everywhere dominated by a convex mixture of existing
strategies (or already bounded in both surplus `u₁ + u₂ ≤ M` and competition `u₁ - u₂ ≤ v`)
does not change the CoCo value! -/
theorem coco_redundant_strategy_invariance {G : TwoPlayerGame A B R} {c₁ c₂ : R}
    (f₁ f₂ : B → R) (hC : HasCoCoValue G c₁ c₂)
    (hsurp : ∀ b, f₁ b + f₂ b ≤ c₁ + c₂)
    (hcomp : ∃ b₀, (∀ a, G.u₁ a b₀ - G.u₂ a b₀ ≤ c₁ - c₂) ∧ f₁ b₀ - f₂ b₀ ≤ c₁ - c₂) :
    let G' : TwoPlayerGame (Option A) B R :=
      { u₁ := fun a b => Option.elim a (f₁ b) (fun a' => G.u₁ a' b),
        u₂ := fun a b => Option.elim a (f₂ b) (fun a' => G.u₂ a' b) }
    HasCoCoValue G' c₁ c₂ := by
  rcases hC with ⟨M, v, ⟨⟨aM, bM, hMeq⟩, hMle⟩, ⟨a₀, _, ha₀, _⟩, rfl, rfl⟩
  rcases hcomp with ⟨b₀, hb₀, hf₀⟩
  have hM_eq : (M + v) / 2 + (M - v) / 2 = M := by ring
  have hv_eq : (M + v) / 2 - (M - v) / 2 = v := by ring
  rw [hM_eq] at hsurp
  rw [hv_eq] at hb₀ hf₀
  refine ⟨M, v, ?_, ?_, rfl, rfl⟩
  · refine ⟨⟨some aM, bM, hMeq⟩, fun a b => ?_⟩
    cases a with
    | none => exact hsurp b
    | some a' => exact hMle a' b
  · refine ⟨some a₀, b₀, fun b => ha₀ b, fun a => ?_⟩
    cases a with
    | none => exact hf₀
    | some a' => exact hb₀ a'

/-- **Post 3 Axiomatic Mechanism (`axioms_force_coco_lower`)**:
Formalizes Diffractor's exact Post 3 diagnosis of why Kalai–Kalai's axioms force CoCo:
Given a game `G` with CoCo value `(c₁, c₂)` and Player 1's minimax strategy `a*`, consider
the restricted game `G_lock` where Player 1 is locked into `a*` and Player 2 has `B` plus a
"CoCo agreement button" `b_coco` paying `(c₁, c₂)`.
Any solution concept `Φ` satisfying **Pareto efficiency**, **Shift invariance**,
**Payoff dominance**, and **Action monotonicity** (going from `G_lock` back to `G + b_coco`)
MUST award Player 1 at least `c₁`!
This pinpoints Action Monotonicity as the exact axiom that lets unplayed threats extort. -/
theorem axioms_force_coco_lower
    (Φ₁ Φ₂ : ∀ {X Y : Type}, TwoPlayerGame X Y R → R)
    -- Axiom 1: Pareto efficiency
    (hPareto : ∀ {X Y : Type} (H : TwoPlayerGame X Y R) (M : R),
      IsMaxSurplus H M → Φ₁ H + Φ₂ H = M)
    -- Axiom 2: Shift invariance
    (hShift : ∀ {X Y : Type} (H : TwoPlayerGame X Y R) (k₁ k₂ : R),
      Φ₁ ⟨fun a b => H.u₁ a b + k₁, fun a b => H.u₂ a b + k₂⟩ = Φ₁ H + k₁ ∧
      Φ₂ ⟨fun a b => H.u₁ a b + k₁, fun a b => H.u₂ a b + k₂⟩ = Φ₂ H + k₂)
    -- Axiom 3: Payoff dominance
    (hDom : ∀ {X Y : Type} (H : TwoPlayerGame X Y R),
      (∀ a b, H.u₂ a b ≤ H.u₁ a b) → Φ₂ H ≤ Φ₁ H)
    -- Axiom 5: Action monotonicity for Player 1
    (hMono : ∀ {X X' Y : Type} (H : TwoPlayerGame X Y R) (H' : TwoPlayerGame X' Y R)
      (ι : X → X'), (∀ a b, H'.u₁ (ι a) b = H.u₁ a b) →
      (∀ a b, H'.u₂ (ι a) b = H.u₂ a b) → Φ₁ H ≤ Φ₁ H')
    {X Y : Type} (G : TwoPlayerGame X Y R) {c₁ c₂ : R}
    (hC : HasCoCoValue G c₁ c₂) :
    let G_btn : TwoPlayerGame X (Option Y) R :=
      { u₁ := fun a b => Option.elim b c₁ (fun b' => G.u₁ a b'),
        u₂ := fun a b => Option.elim b c₂ (fun b' => G.u₂ a b') }
    c₁ ≤ Φ₁ G_btn := by
  intro G_btn
  rcases hC with ⟨M, v, ⟨_, hMle⟩, ⟨a₀, _, ha₀, _⟩, rfl, rfl⟩
  -- Construct `G_lock`: Player 1 is locked to `Unit` (always playing `a₀`), P2 has `Option Y`.
  let G_lock : TwoPlayerGame Unit (Option Y) R :=
    { u₁ := fun _ b => G_btn.u₁ a₀ b,
      u₂ := fun _ b => G_btn.u₂ a₀ b }
  -- Step 1: `G_lock` has maximum surplus `M` (attained at `b = none`, the CoCo button).
  have hM_lock : IsMaxSurplus G_lock M := by
    refine ⟨⟨(), none, by dsimp [G_lock, G_btn]; ring⟩, fun _ b => ?_⟩
    cases b with
    | none => dsimp [G_lock, G_btn]; linarith
    | some b' => exact hMle a₀ b'
  have hsum_lock : Φ₁ G_lock + Φ₂ G_lock = M := hPareto G_lock M hM_lock
  -- Step 2: Shifting Player 1's payoffs in `G_lock` by `-v` makes P1 dominate P2 everywhere!
  let G_shift : TwoPlayerGame Unit (Option Y) R :=
    { u₁ := fun a b => G_lock.u₁ a b + (-v),
      u₂ := fun a b => G_lock.u₂ a b + 0 }
  have hdom_shift : ∀ a b, G_shift.u₂ a b ≤ G_shift.u₁ a b := by
    intro _ b
    cases b with
    | none => dsimp [G_shift, G_lock, G_btn]; linarith
    | some b' => dsimp [G_shift, G_lock, G_btn]; linarith [ha₀ b']
  have hPhi_dom := hDom G_shift hdom_shift
  have hsh := hShift G_lock (-v) 0
  have hdiff_lock : v ≤ Φ₁ G_lock - Φ₂ G_lock := by linarith [hPhi_dom, hsh.1, hsh.2]
  have hlock_ge : (M + v) / 2 ≤ Φ₁ G_lock := by linarith
  -- Step 3: Action monotonicity restores all of Player 1's actions via `() ↦ a₀`!
  have hmono_step : Φ₁ G_lock ≤ Φ₁ G_btn :=
    hMono G_lock G_btn (fun _ => a₀) (fun _ _ => rfl) (fun _ _ => rfl)
  linarith

end TwoPlayerCoCo

/-! ### §2 Concrete Worked Examples (Post 1) -/

section WorkedExamples

/-- Locations for Diffractor's Beach / Airport hotdog sellers example (Post 1). -/
inductive HotdogLoc
  | beach
  | airport
  deriving DecidableEq

/-- **Beach & Airport Hotdog Sellers (Post 1)**:
Player 1 = Bob, Player 2 = Alice.
- `(Beach, Beach) ↦ (50, 100)`
- `(Beach, Airport) ↦ (100, 100)`
- `(Airport, Beach) ↦ (50, 200)`
- `(Airport, Airport) ↦ (25, 50)` -/
def hotdogGame : TwoPlayerGame HotdogLoc HotdogLoc ℚ where
  u₁
    | .beach, .beach => 50
    | .beach, .airport => 100
    | .airport, .beach => 50
    | .airport, .airport => 25
  u₂
    | .beach, .beach => 100
    | .beach, .airport => 100
    | .airport, .beach => 200
    | .airport, .airport => 50

/-- In the hotdog game, the CoCo value is `(100, 150)`: Bob goes to the Airport,
Alice goes to the Beach (total surplus `250`), and Alice pays Bob `$50`! -/
theorem hotdogGame_cocoValue : HasCoCoValue hotdogGame 100 150 := by
  refine ⟨250, -50, ?_, ?_, by norm_num, by norm_num⟩
  · refine ⟨⟨.airport, .beach, by norm_num [hotdogGame]⟩, fun a b => ?_⟩
    cases a <;> cases b <;> norm_num [hotdogGame]
  · refine ⟨.beach, .beach, fun b => ?_, fun a => ?_⟩
    · cases b <;> norm_num [hotdogGame]
    · cases a <;> norm_num [hotdogGame]

end WorkedExamples

/-! ### §3 `n`-Player CoCo Decomposition & Scale-Shift Invariance (Posts 1 & 2) -/

section NPlayerCoCo

variable {N R : Type*} [Field R] [DecidableEq N]

/-- **Coalition Competition Subgame Payoff (Post 1, lines 233–240)**:
In the `S` vs. `N \ S` subgame of an `n`-player transferable-utility game with payoff vector `U`,
every player `i ∈ S` receives
`((|S| - 1)! (|N| - |S|)! / |N|!) * (∑_{j ∈ S} U j - ∑_{k ∈ N \ S} U k)`,
and every player `j ∈ N \ S` receives the opposite-team symmetric weight. -/
def coalitionCompPayoff (N_set : Finset N) (U : N → R) (S : Finset N) (i : N) : R :=
  if i ∈ S then
    ((((S.card - 1).factorial * (N_set.card - S.card).factorial : ℕ) : R) /
      ((N_set.card.factorial : ℕ) : R)) *
      ((∑ j ∈ S, U j) - (∑ k ∈ N_set \ S, U k))
  else
    ((((N_set.card - S.card - 1).factorial * S.card.factorial : ℕ) : R) /
      ((N_set.card.factorial : ℕ) : R)) *
      ((∑ k ∈ N_set \ S, U k) - (∑ j ∈ S, U j))

/-- Every proper nonempty coalition subgame `S` vs. `N \ S` (`∅ ⊂ S ⊂ N`) is
**strictly zero-sum** (Post 1, line 241)! -/
theorem coalitionCompGame_zero_sum [CharZero R] (N_set : Finset N) (U : N → R)
    {S : Finset N} (hSN : S ⊆ N_set) (hS : S.Nonempty) (hcompl : (N_set \ S).Nonempty) :
    ∑ i ∈ N_set, coalitionCompPayoff N_set U S i = 0 := by
  have hsplit : ∑ i ∈ N_set, coalitionCompPayoff N_set U S i =
      (∑ i ∈ S, coalitionCompPayoff N_set U S i) +
      (∑ i ∈ N_set \ S, coalitionCompPayoff N_set U S i) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSN]
  rw [hsplit]
  have hS_sum : ∑ i ∈ S, coalitionCompPayoff N_set U S i =
      ((S.card : R) *
        ((((S.card - 1).factorial * (N_set.card - S.card).factorial : ℕ) : R) /
          ((N_set.card.factorial : ℕ) : R))) *
        ((∑ j ∈ S, U j) - (∑ k ∈ N_set \ S, U k)) := by
    have hcongr : ∀ i ∈ S, coalitionCompPayoff N_set U S i =
        ((((S.card - 1).factorial * (N_set.card - S.card).factorial : ℕ) : R) /
          ((N_set.card.factorial : ℕ) : R)) *
          ((∑ j ∈ S, U j) - (∑ k ∈ N_set \ S, U k)) := fun i hi => by
      simp [coalitionCompPayoff, hi]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  have hC_sum : ∑ i ∈ N_set \ S, coalitionCompPayoff N_set U S i =
      (((N_set \ S).card : R) *
        ((((N_set.card - S.card - 1).factorial * S.card.factorial : ℕ) : R) /
          ((N_set.card.factorial : ℕ) : R))) *
        ((∑ k ∈ N_set \ S, U k) - (∑ j ∈ S, U j)) := by
    have hcongr : ∀ i ∈ N_set \ S, coalitionCompPayoff N_set U S i =
        ((((N_set.card - S.card - 1).factorial * S.card.factorial : ℕ) : R) /
          ((N_set.card.factorial : ℕ) : R)) *
          ((∑ k ∈ N_set \ S, U k) - (∑ j ∈ S, U j)) := fun i hi => by
      have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [coalitionCompPayoff, hnot]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hS_sum, hC_sum, Finset.card_sdiff_of_subset hSN]
  have hS_ne : S.card ≠ 0 := (Finset.card_pos.mpr hS).ne'
  have hC_ne : N_set.card - S.card ≠ 0 := by
    rw [← Finset.card_sdiff_of_subset hSN]
    exact (Finset.card_pos.mpr hcompl).ne'
  have hfac_S : S.card * (S.card - 1).factorial = S.card.factorial :=
    Nat.mul_factorial_pred hS_ne
  have hfac_C : (N_set.card - S.card) * (N_set.card - S.card - 1).factorial =
      (N_set.card - S.card).factorial :=
    Nat.mul_factorial_pred hC_ne
  have hnum_eq :
      (S.card : R) * (((S.card - 1).factorial * (N_set.card - S.card).factorial : ℕ) : R) =
      ((N_set.card - S.card : ℕ) : R) *
        (((N_set.card - S.card - 1).factorial * S.card.factorial : ℕ) : R) := by
    push_cast
    have h1 : (S.card : R) * ((S.card - 1).factorial : R) = (S.card.factorial : R) := by
      exact_mod_cast hfac_S
    have h2 : ((N_set.card - S.card : ℕ) : R) *
        ((N_set.card - S.card - 1).factorial : R) =
        ((N_set.card - S.card).factorial : R) := by
      exact_mod_cast hfac_C
    calc
      (S.card : R) * (((S.card - 1).factorial : R) * ((N_set.card - S.card).factorial : R))
          = ((S.card : R) * ((S.card - 1).factorial : R)) *
              ((N_set.card - S.card).factorial : R) := by ring
      _ = (S.card.factorial : R) * ((N_set.card - S.card).factorial : R) := by rw [h1]
      _ = (((N_set.card - S.card : ℕ) : R) * ((N_set.card - S.card - 1).factorial : R)) *
            (S.card.factorial : R) := by rw [h2]; ring
      _ = ((N_set.card - S.card : ℕ) : R) *
            (((N_set.card - S.card - 1).factorial : R) * (S.card.factorial : R)) := by ring
  have hden_ne : ((N_set.card.factorial : ℕ) : R) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero N_set.card
  field_simp [hden_ne]
  rw [hnum_eq]
  ring

/-- **Reconstruction of `U i` from the `2^{n-1}` Coalition Subgames (Post 1, lines 223–241)**:
Summing player `i`'s payoff across all `2^{n-1}` coalitions `S ⊆ N_set` containing `i`
(the pure cooperation game `S = N_set` plus all `2^{n-1} - 1` zero-sum `S` vs. `N \ S` games)
recovers `U i` identically!
Proved cleanly in ~15 lines via `shapleyVal_eq_coalition_diff` from `Rati.Bargaining.Shapley`! -/
theorem sum_coalitionCompPayoff_eq_self [CharZero R] (N_set : Finset N) (U : N → R)
    {i : N} (hi : i ∈ N_set) :
    ∑ S ∈ N_set.powerset.filter (fun S => i ∈ S),
      coalitionCompPayoff N_set U S i = U i := by
  let v : Finset N → R := fun A => ∑ j ∈ A, U j
  -- Rewrite the sum into `shapleyVal_eq_coalition_diff v hi`
  have hmatch :
      ∑ S ∈ N_set.powerset.filter (fun S => i ∈ S), coalitionCompPayoff N_set U S i =
      shapleyVal v N_set i := by
    rw [shapleyVal_eq_coalition_diff v hi]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
    simp only [coalitionCompPayoff, hiS, ↓reduceIte, v]
    have hmul : (S.card - 1).factorial * (N_set.card - S.card).factorial =
        (N_set.card - S.card).factorial * (S.card - 1).factorial := Nat.mul_comm _ _
    rw [hmul]
  rw [hmatch]
  -- Evaluate `shapleyVal v N_set i` for the additive game `v A = ∑_{j ∈ A} U j`:
  -- Every marginal contribution is `U i`, and evaluating on the indicator game `δ`
  -- proves the Shapley weights sum to `1`.
  let δ : Finset N → R := fun A => if i ∈ A then 1 else 0
  have hδ_eff : ∑ j ∈ N_set, shapleyVal δ N_set j = δ N_set - δ ∅ :=
    shapleyVal_efficiency δ ⟨i, hi⟩
  have hδ_null : ∀ j ∈ N_set, j ≠ i → shapleyVal δ N_set j = 0 := by
    intro j _ hji
    refine shapleyVal_nullPlayer δ N_set j fun T hT => ?_
    have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
    have hiff : i ∈ insert j T ↔ i ∈ T := by
      simp [Finset.mem_insert, hji.symm]
    simp [δ, hiff]
  have hδ_sum : ∑ j ∈ N_set, shapleyVal δ N_set j = shapleyVal δ N_set i := by
    rw [← Finset.add_sum_erase _ _ hi]
    have hzero : ∑ j ∈ N_set.erase i, shapleyVal δ N_set j = 0 :=
      Finset.sum_eq_zero fun j hj =>
        hδ_null j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    rw [hzero, add_zero]
  have hw_sum : ∑ T ∈ (N_set.erase i).powerset, shapleyWeight (R := R) N_set.card T.card = 1 := by
    have h1 : shapleyVal δ N_set i = 1 := by
      rw [← hδ_sum, hδ_eff]
      simp [δ, hi]
    rw [← h1]
    unfold shapleyVal
    refine Finset.sum_congr rfl fun T hT => ?_
    have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
    simp [δ, hiT]
  unfold shapleyVal
  have hmarg : ∀ T ∈ (N_set.erase i).powerset,
      shapleyWeight (R := R) N_set.card T.card * (v (insert i T) - v T) =
      shapleyWeight (R := R) N_set.card T.card * U i := by
    intro T hT
    have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
    simp only [v, Finset.sum_insert hiT]
    ring
  rw [Finset.sum_congr rfl hmarg, ← Finset.sum_mul, hw_sum, one_mul]

/-- **General `n`-Player CoCo Value (Post 1, line 245)**:
Given the minimax value `Z S` of each coalition `S`'s zero-sum competition against `N_set \ S`
(with `Z N_set` the grand coalition's maximum total surplus), player `i`'s `n`-player CoCo
value is `∑_{i ∈ S ⊆ N_set} ((|N|-|S|)! (|S|-1)! / |N|!) * Z S`. -/
def nPlayerCoCo (Z : Finset N → R) (N_set : Finset N) (i : N) : R :=
  ∑ S ∈ N_set.powerset.filter (fun S => i ∈ S),
    ((((N_set.card - S.card).factorial * (S.card - 1).factorial : ℕ) : R) /
      ((N_set.card.factorial : ℕ) : R)) * Z S

/-- **`n`-Player CoCo Efficiency**: Whenever opposing proper coalitions have opposite zero-sum
values (`Z (N_set \ S) = -Z S` for all `∅ ⊂ S ⊂ N_set`), the `n`-player CoCo values sum
to the grand coalition's maximum surplus `Z N_set`! -/
theorem nPlayerCoCo_efficiency [CharZero R] (Z : Finset N → R) (N_set : Finset N)
    (hN : N_set.Nonempty)
    (hanti : ∀ S ⊆ N_set, S.Nonempty → S ≠ N_set → Z (N_set \ S) = -Z S) :
    ∑ i ∈ N_set, nPlayerCoCo Z N_set i = Z N_set := by
  -- Swap the double sum over `i ∈ N_set` and `S ⊆ N_set` with `i ∈ S`.
  have hswap : ∑ i ∈ N_set, nPlayerCoCo Z N_set i =
      ∑ S ∈ N_set.powerset.filter (fun S => S.Nonempty),
        ((S.card : R) *
          ((((N_set.card - S.card).factorial * (S.card - 1).factorial : ℕ) : R) /
            ((N_set.card.factorial : ℕ) : R))) * Z S := by
    unfold nPlayerCoCo
    have h1 : ∀ i ∈ N_set,
        ∑ S ∈ N_set.powerset.filter (fun S => i ∈ S),
          ((((N_set.card - S.card).factorial * (S.card - 1).factorial : ℕ) : R) /
            ((N_set.card.factorial : ℕ) : R)) * Z S =
        ∑ S ∈ N_set.powerset.filter (fun S => S.Nonempty),
          if i ∈ S then
            ((((N_set.card - S.card).factorial * (S.card - 1).factorial : ℕ) : R) /
              ((N_set.card.factorial : ℕ) : R)) * Z S
          else 0 := by
      intro i hi
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hS, hiS⟩ => ⟨⟨hS, ⟨i, hiS⟩⟩, hiS⟩, fun ⟨⟨hS, _⟩, hiS⟩ => ⟨hS, hiS⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSN : S ⊆ N_set := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    rw [← Finset.sum_filter]
    have hfilt : N_set.filter (fun i => i ∈ S) = S := by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hSN h, h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hswap]
  -- Split off `S = N_set` from the proper nonempty subsets!
  have hN_mem : N_set ∈ N_set.powerset.filter (fun S => S.Nonempty) := by
    rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.Subset.rfl, hN⟩
  rw [← Finset.add_sum_erase _ _ hN_mem]
  have htop :
      ((N_set.card : R) *
        ((((N_set.card - N_set.card).factorial * (N_set.card - 1).factorial : ℕ) : R) /
          ((N_set.card.factorial : ℕ) : R))) * Z N_set = Z N_set := by
    have hfac : N_set.card * (N_set.card - 1).factorial = N_set.card.factorial :=
      Nat.mul_factorial_pred (Finset.card_pos.mpr hN).ne'
    have hfacR : (N_set.card : R) * ((N_set.card - 1).factorial : R) =
        (N_set.card.factorial : R) := by exact_mod_cast hfac
    have hden_ne : ((N_set.card.factorial : ℕ) : R) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero N_set.card
    simp only [Nat.sub_self, Nat.factorial_zero, one_mul]
    field_simp [hden_ne]
    rw [hfacR]
  -- Proper nonempty subsets pair up via `S ↦ N_set \ S`, where weights match and `Z` negates!
  set P := (N_set.powerset.filter (fun S => S.Nonempty)).erase N_set
  have hpair :
      ∑ S ∈ P,
        ((S.card : R) *
          ((((N_set.card - S.card).factorial * (S.card - 1).factorial : ℕ) : R) /
            ((N_set.card.factorial : ℕ) : R))) * Z S =
      -(∑ S ∈ P,
        ((S.card : R) *
          ((((N_set.card - S.card).factorial * (S.card - 1).factorial : ℕ) : R) /
            ((N_set.card.factorial : ℕ) : R))) * Z S) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun S _ => N_set \ S) ?_ ?_ ?_ ?_
    · intro S hS
      have hSne : S ≠ N_set := Finset.ne_of_mem_erase hS
      have hmem := Finset.mem_of_mem_erase hS
      have hSN : S ⊆ N_set := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
      have hSpos : S.Nonempty := (Finset.mem_filter.mp hmem).2
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, Finset.sdiff_subset, ?_⟩
      · intro heq
        rcases hSpos with ⟨x, hx⟩
        have hx' : x ∈ N_set \ S := by rw [heq]; exact hSN hx
        exact (Finset.mem_sdiff.mp hx').2 hx
      · rw [Finset.sdiff_nonempty]
        intro hsub
        exact hSne (Finset.Subset.antisymm hSN hsub)
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ ⊆ N_set :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hS₁)).1
      have h2 : S₂ ⊆ N_set :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hS₂)).1
      have := congrArg (fun X => N_set \ X) heq
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
    · intro S hS
      have hSne : S ≠ N_set := Finset.ne_of_mem_erase hS
      have hmem := Finset.mem_of_mem_erase hS
      have hSN : S ⊆ N_set := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
      have hSpos : S.Nonempty := (Finset.mem_filter.mp hmem).2
      refine ⟨N_set \ S, ?_, Finset.sdiff_sdiff_eq_self hSN⟩
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, Finset.sdiff_subset, ?_⟩
      · intro heq
        rcases hSpos with ⟨x, hx⟩
        have hx' : x ∈ N_set \ S := by rw [heq]; exact hSN hx
        exact (Finset.mem_sdiff.mp hx').2 hx
      · rw [Finset.sdiff_nonempty]
        intro hsub
        exact hSne (Finset.Subset.antisymm hSN hsub)
    · intro S hS
      have hSne : S ≠ N_set := Finset.ne_of_mem_erase hS
      have hmem := Finset.mem_of_mem_erase hS
      have hSN : S ⊆ N_set := Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1
      have hSpos : S.Nonempty := (Finset.mem_filter.mp hmem).2
      have hCpos : (N_set \ S).Nonempty := by
        rw [Finset.sdiff_nonempty]; exact fun h => hSne (Finset.Subset.antisymm hSN h)
      have hcard_c : (N_set \ S).card = N_set.card - S.card := Finset.card_sdiff_of_subset hSN
      have hcard_le : S.card ≤ N_set.card := Finset.card_le_card hSN
      have hcard_sub : N_set.card - (N_set.card - S.card) = S.card := Nat.sub_sub_self hcard_le
      rw [hcard_c, hcard_sub, hanti S hSN hSpos hSne]
      have hfac1 : S.card * (S.card - 1).factorial = S.card.factorial :=
        Nat.mul_factorial_pred (Finset.card_pos.mpr hSpos).ne'
      have hfac2 : (N_set.card - S.card) * (N_set.card - S.card - 1).factorial =
          (N_set.card - S.card).factorial := by
        rw [← hcard_c]; exact Nat.mul_factorial_pred (Finset.card_pos.mpr hCpos).ne'
      have hfac1R : (S.card : R) * ((S.card - 1).factorial : R) = (S.card.factorial : R) := by
        exact_mod_cast hfac1
      have hfac2R : ((N_set.card - S.card : ℕ) : R) *
          ((N_set.card - S.card - 1).factorial : R) =
          ((N_set.card - S.card).factorial : R) := by
        exact_mod_cast hfac2
      have hden_ne : ((N_set.card.factorial : ℕ) : R) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero N_set.card
      push_cast
      field_simp [hden_ne]
      calc
        (S.card : R) * ((N_set.card - S.card).factorial : R) *
            ((S.card - 1).factorial : R) * Z S
            = ((S.card : R) * ((S.card - 1).factorial : R)) *
                ((N_set.card - S.card).factorial : R) * Z S := by ring
        _ = (S.card.factorial : R) * ((N_set.card - S.card).factorial : R) * Z S := by
              rw [hfac1R]
        _ = (S.card.factorial : R) *
              (((N_set.card - S.card : ℕ) : R) * ((N_set.card - S.card - 1).factorial : R)) *
              Z S := by rw [hfac2R]
        _ = Z S * ((N_set.card - S.card : ℕ) : R) * (S.card.factorial : R) *
              ((N_set.card - S.card - 1).factorial : R) := by ring
  set X : R := ∑ S ∈ P,
    ((S.card : R) *
      ((((N_set.card - S.card).factorial * (S.card - 1).factorial : ℕ) : R) /
        ((N_set.card.factorial : ℕ) : R))) * Z S
  have hP_zero : X = 0 := by
    have h2 : (2 : R) * X = 0 := by
      calc
        (2 : R) * X = X + X := by ring
        _ = X + (-X) := by rw [← hpair]
        _ = 0 := add_neg_cancel X
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [htop, hP_zero, add_zero]

/-- **Post 2 Scale Invariance of Coalition-Perfect Harsanyi & CoCo Equilibria**:
Rescaling each player's utility `u S i ↦ c i * u S i` (`c i ≠ 0`) and rescaling virtual
prices inversely `a i ↦ a i / c i` preserves `IsHarsanyiSplit` (and hence `IsCoCoSplit`). -/
theorem isHarsanyiSplit_scale_invariance (a c : N → R) (hc : ∀ i, c i ≠ 0)
    (u : Finset N → N → R) :
    IsHarsanyiSplit (fun i => a i / c i) (fun S i => c i * u S i) ↔
      IsHarsanyiSplit a u := by
  have hterm : ∀ S i,
      (a i / c i) * (c i * u S i - harsanyiThreat (fun A j => c j * u A j) S i) =
      a i * (u S i - harsanyiThreat u S i) := by
    intro S i
    have hthr : harsanyiThreat (fun A j => c j * u A j) S i = c i * harsanyiThreat u S i := by
      unfold harsanyiThreat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by ring
    rw [hthr]
    have hci := hc i
    field_simp [hci]
  simp only [IsHarsanyiSplit, hterm]

theorem isCoCoSplit_scale_invariance [CharZero R] (a c : N → R) (hc : ∀ i, c i ≠ 0)
    (u : Finset N → N → R) :
    IsCoCoSplit (fun i => a i / c i) (fun S i => c i * u S i) ↔
      IsCoCoSplit a u := by
  rw [← harsanyiSplit_iff_cocoSplit, ← harsanyiSplit_iff_cocoSplit]
  exact isHarsanyiSplit_scale_invariance a c hc u

/-- Helper: For any constant utility shift `d`, Harsanyi's threat `t^S_i` for a coalition `S`
with `i ∈ S` equals `d i` when `|S| ≥ 2` and `0` when `S = {i}`! -/
theorem harsanyiThreat_const (d : N → R) {S : Finset N} {i : N} (hi : i ∈ S) :
    harsanyiThreat (fun _ j => d j) S i = if S = {i} then 0 else d i := by
  unfold harsanyiThreat
  have hS_mem : S ∈ S.powerset.filter (fun A => i ∈ A) := by
    rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.Subset.rfl, hi⟩
  have hfull :
      ∑ A ∈ S.powerset.filter (fun A => i ∈ A), ((-1 : R) ^ (S.card - A.card)) =
        if S = {i} then 1 else 0 := by
    have hsub : ({i} : Finset N) ⊆ S := Finset.singleton_subset_iff.mpr hi
    have hfilt : S.powerset.filter (fun A => i ∈ A) =
        S.powerset.filter (fun A => ({i} : Finset N) ⊆ A) := by
      ext A; simp [Finset.singleton_subset_iff]
    rw [hfilt, sum_intermediate_neg_one_pow_top hsub]
    by_cases h : ({i} : Finset N) = S
    · simp [h]
    · have h' : S ≠ {i} := fun heq => h heq.symm
      simp [h, h']
  have hsplit := Finset.add_sum_erase (S.powerset.filter (fun A => i ∈ A))
    (fun A => ((-1 : R) ^ (S.card - A.card))) hS_mem
  have hS_term : ((-1 : R) ^ (S.card - S.card)) = 1 := by simp
  have herase_sum :
      ∑ A ∈ (S.powerset.filter (fun A => i ∈ A)).erase S,
        ((-1 : R) ^ (S.card - A.card + 1)) =
      1 - (if S = {i} then (1 : R) else 0) := by
    have hneg :
        ∑ A ∈ (S.powerset.filter (fun A => i ∈ A)).erase S,
          ((-1 : R) ^ (S.card - A.card + 1)) =
        -(∑ A ∈ (S.powerset.filter (fun A => i ∈ A)).erase S,
          ((-1 : R) ^ (S.card - A.card))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A _ => by rw [pow_succ]; ring
    rw [hneg]
    have : ∑ A ∈ (S.powerset.filter (fun A => i ∈ A)).erase S,
        ((-1 : R) ^ (S.card - A.card)) = (if S = {i} then (1 : R) else 0) - 1 := by
      rw [hS_term] at hsplit
      rw [hfull] at hsplit
      exact eq_sub_of_add_eq' hsplit
    rw [this]; ring
  rw [← Finset.sum_mul, herase_sum]
  split_ifs <;> ring

/-- **Post 2 Shift Invariance of Coalition-Perfect Harsanyi & CoCo Equilibria**:
Shifting every player's utility by a player-specific constant `u S i ↦ u S i + d i`
preserves `IsHarsanyiSplit` (and hence `IsCoCoSplit`)!
(For `|S| = 1`, `i = j` is trivial; for `|S| ≥ 2`, `harsanyiThreat` shifts by `d i`, canceling
the `+ d i` shift identically!) -/
theorem isHarsanyiSplit_shift_invariance (a d : N → R) (u : Finset N → N → R) :
    IsHarsanyiSplit a (fun S i => u S i + d i) ↔ IsHarsanyiSplit a u := by
  have hadd : ∀ S i,
      harsanyiThreat (fun A j => u A j + d j) S i =
      harsanyiThreat u S i + harsanyiThreat (fun _ j => d j) S i := by
    intro S i
    unfold harsanyiThreat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  constructor <;> intro h S i hi j hj
  · by_cases hij : i = j
    · subst hij; rfl
    · have hne_i : S ≠ {i} := fun hS => hij (Finset.mem_singleton.mp (hS ▸ hj)).symm
      have hne_j : S ≠ {j} := fun hS => hij (Finset.mem_singleton.mp (hS ▸ hi))
      have h' := h S i hi j hj
      rw [hadd S i, hadd S j, harsanyiThreat_const d hi, harsanyiThreat_const d hj,
        ite_eq_right_iff.mpr (fun heq => absurd heq hne_i),
        ite_eq_right_iff.mpr (fun heq => absurd heq hne_j)] at h'
      convert h' using 1 <;> ring
  · by_cases hij : i = j
    · subst hij; rfl
    · have hne_i : S ≠ {i} := fun hS => hij (Finset.mem_singleton.mp (hS ▸ hj)).symm
      have hne_j : S ≠ {j} := fun hS => hij (Finset.mem_singleton.mp (hS ▸ hi))
      have h' := h S i hi j hj
      rw [hadd S i, hadd S j, harsanyiThreat_const d hi, harsanyiThreat_const d hj,
        ite_eq_right_iff.mpr (fun heq => absurd heq hne_i),
        ite_eq_right_iff.mpr (fun heq => absurd heq hne_j)]
      convert h' using 1 <;> ring

theorem isCoCoSplit_shift_invariance [CharZero R] (a d : N → R) (u : Finset N → N → R) :
    IsCoCoSplit a (fun S i => u S i + d i) ↔ IsCoCoSplit a u := by
  rw [← harsanyiSplit_iff_cocoSplit, ← harsanyiSplit_iff_cocoSplit]
  exact isHarsanyiSplit_shift_invariance a d u

end NPlayerCoCo

/-! ### §4 Threat Vulnerability: The Cruciatus Curse & Correlated Equilibria (Post 3) -/

section ThreatVulnerability

variable {A B R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Augment a 2-player game `G` by giving Player 1 a "Cruciatus Curse" action (`none`)
that yields `(p₁, p₂)` regardless of Player 2's action. -/
def TwoPlayerGame.addCurse (G : TwoPlayerGame A B R) (p₁ p₂ : R) :
    TwoPlayerGame (Option A) B R where
  u₁ a b := Option.elim a p₁ (fun a' => G.u₁ a' b)
  u₂ a b := Option.elim a p₂ (fun a' => G.u₂ a' b)

/-- **Cruciatus Curse Extortion Theorem (Post 3)**:
Suppose `G` has CoCo value `(c₁, c₂)` (with max surplus `M = c₁ + c₂` and competition value
`v = c₁ - c₂`). Adding a strictly Pareto-inefficient Cruciatus Curse action paying `(p₁, p₂)`
with `p₁ + p₂ ≤ M` (never played in cooperation!) and `p₁ - p₂ ≥ v` (better relative threat)
leaves the cooperative surplus `M` unchanged while shifting Player 1's CoCo payoff UP by
`((p₁ - p₂) - v) / 2` and Player 2's DOWN by the same amount! -/
theorem cruciatus_coco_gain {G : TwoPlayerGame A B R} {c₁ c₂ p₁ p₂ : R}
    (hC : HasCoCoValue G c₁ c₂)
    (hsurp : p₁ + p₂ ≤ c₁ + c₂)
    (hdom_threat : ∀ a b, G.u₁ a b - G.u₂ a b ≤ p₁ - p₂)
    (hB : Nonempty B) :
    let Δ := ((p₁ - p₂) - (c₁ - c₂)) / 2
    HasCoCoValue (G.addCurse p₁ p₂) (c₁ + Δ) (c₂ - Δ) := by
  intro Δ
  rcases hC with ⟨M, v, ⟨⟨aM, bM, hMeq⟩, hMle⟩, _, rfl, rfl⟩
  rcases hB with ⟨b₀⟩
  have hM_eq : (M + v) / 2 + (M - v) / 2 = M := by ring
  rw [hM_eq] at hsurp
  refine ⟨M, p₁ - p₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨some aM, bM, hMeq⟩, fun a b => ?_⟩
    cases a with
    | none => exact hsurp
    | some a' => exact hMle a' b
  · refine ⟨none, b₀, fun _ => le_rfl, fun a => ?_⟩
    cases a with
    | none => exact le_rfl
    | some a' => exact hdom_threat a' b₀
  · dsimp [Δ]; ring
  · dsimp [Δ]; ring

/-- **Post 3 Exact `$500` Extortion Corollary**:
Starting from a `(0, 0)` baseline game, giving Player 1 a costless Cruciatus Curse `(0, -D)`
(`D ≥ 0`) leaves the cooperative outcome unchanged (`M = 0`) while raising Player 1's CoCo
payoff from `0` to `+D / 2` and dropping Player 2's from `0` to `-D / 2`!
(For `D = 1000`, Player 1 extorts `$500` simply for possessing an unused torture button.) -/
theorem cruciatus_exact_half_extortion (D : R) (hD : 0 ≤ D) :
    let G0 : TwoPlayerGame Unit Unit R := ⟨fun _ _ => 0, fun _ _ => 0⟩
    HasCoCoValue G0 0 0 ∧ HasCoCoValue (G0.addCurse 0 (-D)) (D / 2) (-(D / 2)) := by
  intro G0
  have h0 : HasCoCoValue G0 0 0 := by
    refine ⟨0, 0, ⟨⟨(), (), by simp [G0]⟩, fun _ _ => by simp [G0]⟩,
      ⟨(), (), fun _ => by simp [G0], fun _ => by simp [G0]⟩, by ring, by ring⟩
  refine ⟨h0, ?_⟩
  have h := cruciatus_coco_gain h0 (p₁ := 0) (p₂ := -D)
    (by linarith) (fun _ _ => by simp [G0]; linarith) ⟨()⟩
  have h1 : (0 : R) + ((0 - -D) - (0 - 0)) / 2 = D / 2 := by ring
  have h2 : (0 : R) - ((0 - -D) - (0 - 0)) / 2 = -(D / 2) := by ring
  simpa only [h1, h2] using h

/-- **Correlated Equilibrium (Post 3, Kinder Fallback Proposal)**:
A joint probability distribution `μ : A × B → R` over finite action spaces `A, B` such that
neither player can strictly improve expected utility by applying any deviation map
`σ₁ : A → A` or `σ₂ : B → B` to their recommended action. -/
def IsCorrelatedEquilibrium [Fintype A] [Fintype B]
    (G : TwoPlayerGame A B R) (μ : A × B → R) : Prop :=
  (∀ x, 0 ≤ μ x) ∧
  (∑ x : A × B, μ x = 1) ∧
  (∀ σ₁ : A → A,
    ∑ x : A × B, μ x * G.u₁ (σ₁ x.1) x.2 ≤ ∑ x : A × B, μ x * G.u₁ x.1 x.2) ∧
  (∀ σ₂ : B → B,
    ∑ x : A × B, μ x * G.u₂ x.1 (σ₂ x.2) ≤ ∑ x : A × B, μ x * G.u₂ x.1 x.2)

/-- **Convexity of Correlated Equilibria (Post 3, line 46)**:
Any convex mixture `(1 - t) μ + t ν` of two correlated equilibria is a correlated equilibrium! -/
theorem correlatedEquilibrium_convex [Fintype A] [Fintype B]
    {G : TwoPlayerGame A B R} {μ ν : A × B → R} {t : R}
    (hμ : IsCorrelatedEquilibrium G μ) (hν : IsCorrelatedEquilibrium G ν)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsCorrelatedEquilibrium G (fun x => (1 - t) * μ x + t * ν x) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨fun x => add_nonneg (mul_nonneg h1t (hμ.1 x)) (mul_nonneg ht0 (hν.1 x)), ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2.1, hν.2.1]
    ring
  · intro σ₁
    have hsplit : ∀ f : A × B → R,
        ∑ x : A × B, ((1 - t) * μ x + t * ν x) * f x =
        (1 - t) * (∑ x : A × B, μ x * f x) + t * (∑ x : A × B, ν x * f x) := fun f => by
      have hcongr : ∀ x : A × B, ((1 - t) * μ x + t * ν x) * f x =
          (1 - t) * (μ x * f x) + t * (ν x * f x) := fun x => by ring
      simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left (hμ.2.2.1 σ₁) h1t)
      (mul_le_mul_of_nonneg_left (hν.2.2.1 σ₁) ht0)
  · intro σ₂
    have hsplit : ∀ f : A × B → R,
        ∑ x : A × B, ((1 - t) * μ x + t * ν x) * f x =
        (1 - t) * (∑ x : A × B, μ x * f x) + t * (∑ x : A × B, ν x * f x) := fun f => by
      have hcongr : ∀ x : A × B, ((1 - t) * μ x + t * ν x) * f x =
          (1 - t) * (μ x * f x) + t * (ν x * f x) := fun x => by ring
      simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left (hμ.2.2.2 σ₂) h1t)
      (mul_le_mul_of_nonneg_left (hν.2.2.2 σ₂) ht0)

/-- **Correlated Equilibrium Immunity to Strictly Dominated Threats (Post 3)**:
If a Cruciatus Curse action (`none`) is strictly dominated for Player 1 by some regular
action `a₀ : A` (`p₁ < G.u₁ a₀ b` for all `b`), then EVERY correlated equilibrium of
`G.addCurse p₁ p₂` assigns **probability `0`** to `(none, b)` for every `b`!
Hence costly threats cannot shift the correlated-equilibrium fallback set at all. -/
theorem correlatedEquilibrium_immune_to_strictly_dominated_curse
    [Fintype A] [Fintype B]
    {G : TwoPlayerGame A B R} {p₁ p₂ : R} (a₀ : A)
    (hdom : ∀ b : B, p₁ < G.u₁ a₀ b)
    {μ : Option A × B → R}
    (hCE : IsCorrelatedEquilibrium (G.addCurse p₁ p₂) μ) (b : B) :
    μ (none, b) = 0 := by
  -- Consider the deviation map `σ₁` replacing `none ↦ some a₀` and leaving `some a` fixed.
  let σ₁ : Option A → Option A := fun a => Option.elim a (some a₀) some
  have hdev := hCE.2.2.1 σ₁
  have hdiff_nonpos :
      ∑ x : Option A × B,
        μ x * ((G.addCurse p₁ p₂).u₁ (σ₁ x.1) x.2 - (G.addCurse p₁ p₂).u₁ x.1 x.2) ≤ 0 := by
    have heq :
        ∑ x : Option A × B,
          μ x * ((G.addCurse p₁ p₂).u₁ (σ₁ x.1) x.2 - (G.addCurse p₁ p₂).u₁ x.1 x.2) =
        (∑ x : Option A × B, μ x * (G.addCurse p₁ p₂).u₁ (σ₁ x.1) x.2) -
        (∑ x : Option A × B, μ x * (G.addCurse p₁ p₂).u₁ x.1 x.2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hterm_nonneg : ∀ x : Option A × B,
      0 ≤ μ x * ((G.addCurse p₁ p₂).u₁ (σ₁ x.1) x.2 - (G.addCurse p₁ p₂).u₁ x.1 x.2) := by
    rintro ⟨a, b'⟩
    cases a with
    | none =>
      dsimp [σ₁, TwoPlayerGame.addCurse]
      exact mul_nonneg (hCE.1 (none, b')) (sub_nonneg.mpr (hdom b').le)
    | some a' =>
      dsimp [σ₁, TwoPlayerGame.addCurse]
      simp
  have hterm_zero :
      μ (none, b) * ((G.addCurse p₁ p₂).u₁ (σ₁ none) b - (G.addCurse p₁ p₂).u₁ none b) = 0 := by
    have hle_sum :
        μ (none, b) * ((G.addCurse p₁ p₂).u₁ (σ₁ none) b - (G.addCurse p₁ p₂).u₁ none b) ≤
        ∑ x : Option A × B,
          μ x * ((G.addCurse p₁ p₂).u₁ (σ₁ x.1) x.2 - (G.addCurse p₁ p₂).u₁ x.1 x.2) :=
      Finset.single_le_sum (fun x _ => hterm_nonneg x) (Finset.mem_univ (none, b))
    exact le_antisymm (le_trans hle_sum hdiff_nonpos) (hterm_nonneg (none, b))
  dsimp [σ₁, TwoPlayerGame.addCurse] at hterm_zero
  exact (mul_eq_zero.mp hterm_zero).resolve_right (sub_pos.mpr (hdom b)).ne'

end ThreatVulnerability

end Rati.Bargaining
