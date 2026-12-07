/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ThreatCharacterization

/-!
# Two-Sided Multi-Stage Carried Targets & Bilateral Branch-Threat Invariance

This module lifts the one-sided carried-target recursion (`carriedRule`) and exact stage-branch
threat characterization (`addStepBranch_invariant_iff`) to **arbitrary-depth two-sided
`StageGame` trees**, where *both* players move simultaneously at every stage.

## Main Results

1. **§1 Two-Sided Target Plans (`StagePlan`) & Recursive `goAlone₁/₂`**:
   * `StagePlan T`: designates an efficient stage profile `(t₁, t₂)` at every node of `T`.
   * `StagePlan.goAlone₁ Φ π` and `StagePlan.goAlone₂ Φ π`: recursive unilateral go-it-alone
     values relative to the opponent's designated stage move.
   * `TreeRule.follows_ge_goAlone`: any leaf-secure `TreeRule` whose stage Nash equilibria
     follow `π` at every node automatically satisfies `π.goAlone₁ Φ ≤ ρ.rootVal.1` and
     `π.goAlone₂ Φ ≤ ρ.rootVal.2`.
2. **§2 Symmetric Two-Sided Carried-Target Midpoint Recursion (`carriedRule2`)**:
   * On-path (`s₁ = t₁ ∧ s₂ = t₂`): reimburse both sunk costs `(w.1 + c₁ t₁, w.2 + c₂ t₂)`.
   * Player-1 lone deviation (`s₁ ≠ t₁ ∧ s₂ = t₂`): midpoint between `goAlone₁` and
     `min (M' - goAlone₂) (w.1 + c₁ s₁)`.
   * Player-2 lone deviation (`s₁ = t₁ ∧ s₂ ≠ t₂`): symmetric midpoint for Player 2.
   * Simultaneous double deviation (`s₁ ≠ t₁ ∧ s₂ ≠ t₂`): **symmetric derived-default split**
     (fixing `targetRule`'s double-deviation asymmetry!).
   * **`carriedRule2_spec`**: Pareto at every node, `Φ`-secure at every leaf, and **strictly
     subgame-perfect contact-time invariant** at every node of an arbitrary-depth two-sided tree.
3. **§3 Exact Two-Sided Stage-Branch Threat-Resistance Characterization (`↔`)**:
   * `addStageBranch₁`: adds a new stage-0 option `(c_new, H : S₂.α → StageGame R)` for Player 1.
   * **`addStageBranch₁_invariant_iff`**: `(maxSurplusRec, goAlone₁ Φ, goAlone₂ Φ)` is
     invariant **iff** `(c_new, H)` is non-productive across all `s₂` and non-predatory against
     `t₂` — with **zero** restriction on `H`'s harm to Player 2!
   * **`addStageBranch₁_carriedRule2_invariant`**: lifts any valid `carriedRule2` outcome
     untouched across non-productive, non-predatory threat subtrees.
4. **§4 Two-Stage Bilateral Armament → Productive Venture (`bilateralArmingTree`)**:
   * Both players simultaneously choose whether to acquire costly Cruciatus devices (`c₀ > 0`,
     `ε > 0`, `d ≥ 0`) at Stage 0, before a productive Merlin-style Stage-1 move (`v > c₁ > 0`).
   * **`bilateralArming_carriedRule2_spec`**: under `iesdsFixFamily`, `carriedRule2` yields
     `((v - c₁) / 2, (v - c₁) / 2)` (neither player arms!), is Pareto everywhere, leaf-secure
     everywhere, and strictly subgame-perfect CTI across all four Stage-0 branches (neither arms,
     Player 1 arms, Player 2 arms, and mutual arming).
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Two-Sided Target Plans & Recursive `goAlone₁/₂` -/

section StagePlans

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A **two-sided target plan** for an arbitrary-depth `StageGame`: designates a stage profile
`(t₁, t₂)` at every `.step` node (both on-path and off-path). -/
inductive StagePlan {R : Type u} : StageGame R → Type (max 1 u)
  | leaf {A B : FinAct} {G : TwoPlayerGame A.α B.α R} : StagePlan (.leaf A B G)
  | step {S₁ S₂ : FinAct} {c₁ : S₁.α → R} {c₂ : S₂.α → R}
      {cont : S₁.α → S₂.α → StageGame R}
      (t₁ : S₁.α) (t₂ : S₂.α)
      (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) :
      StagePlan (.step S₁ S₂ c₁ c₂ cont)

/-- Player 1's recursive go-it-alone value along `π`: best net payoff from any unilateral
stage-0 choice against `t₂` followed by taking `goAlone₁` in the continuation. -/
def StagePlan.goAlone₁ (Φ : FloorFamily R) : {T : StageGame R} → StagePlan T → R
  | .leaf A B G, .leaf => (Φ.floor A B).val₁ G
  | .step S₁ _ c₁ _ _, .step _ t₂ child =>
    finMax fun s₁ : S₁.α => (child s₁ t₂).goAlone₁ Φ - c₁ s₁

/-- Player 2's recursive go-it-alone value along `π`: best net payoff from any unilateral
stage-0 choice against `t₁` followed by taking `goAlone₂` in the continuation. -/
def StagePlan.goAlone₂ (Φ : FloorFamily R) : {T : StageGame R} → StagePlan T → R
  | .leaf A B G, .leaf => (Φ.floor A B).val₂ G
  | .step _ S₂ _ c₂ _, .step t₁ _ child =>
    finMax fun s₂ : S₂.α => (child t₁ s₂).goAlone₂ Φ - c₂ s₂

theorem StagePlan.goAlone₁_leaf (Φ : FloorFamily R) (A B : FinAct) (G : TwoPlayerGame A.α B.α R) :
    (StagePlan.leaf : StagePlan (.leaf A B G)).goAlone₁ Φ = (Φ.floor A B).val₁ G := rfl

theorem StagePlan.goAlone₂_leaf (Φ : FloorFamily R) (A B : FinAct) (G : TwoPlayerGame A.α B.α R) :
    (StagePlan.leaf : StagePlan (.leaf A B G)).goAlone₂ Φ = (Φ.floor A B).val₂ G := rfl

theorem StagePlan.goAlone₁_step (Φ : FloorFamily R) {S₁ S₂ : FinAct} {c₁ : S₁.α → R}
    {c₂ : S₂.α → R} {cont : S₁.α → S₂.α → StageGame R} (t₁ : S₁.α) (t₂ : S₂.α)
    (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) :
    (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ =
      finMax fun s₁ : S₁.α => (child s₁ t₂).goAlone₁ Φ - c₁ s₁ := rfl

theorem StagePlan.goAlone₂_step (Φ : FloorFamily R) {S₁ S₂ : FinAct} {c₁ : S₁.α → R}
    {c₂ : S₂.α → R} {cont : S₁.α → S₂.α → StageGame R} (t₁ : S₁.α) (t₂ : S₂.α)
    (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) :
    (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₂ Φ =
      finMax fun s₂ : S₂.α => (child t₁ s₂).goAlone₂ Φ - c₂ s₂ := rfl

/-- `π` chooses an efficient stage profile `(t₁, t₂)` at every `.step` node of `T`. -/
def StagePlan.IsEfficientEverywhere : {T : StageGame R} → StagePlan T → Prop
  | .leaf _ _ _, .leaf => True
  | .step S₁ S₂ c₁ c₂ cont, .step t₁ t₂ child =>
    (cont t₁ t₂).maxSurplusRec - c₁ t₁ - c₂ t₂ =
        (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec ∧
      ∀ s₁ s₂, (child s₁ s₂).IsEfficientEverywhere

/-- Every `.step` node of `T` has strictly positive interior slack along `π`:
`goAlone₁ + goAlone₂ < maxSurplusRec`. -/
def StagePlan.HasStrictSlack (Φ : FloorFamily R) : {T : StageGame R} → StagePlan T → Prop
  | .leaf _ _ _, .leaf => True
  | .step S₁ S₂ c₁ c₂ cont, .step t₁ t₂ child =>
    (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ +
        (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₂ Φ <
      (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec ∧
    ∀ s₁ s₂, (child s₁ s₂).HasStrictSlack Φ

/-- A target `w` is valid for `(T, π)`: weakly above leaf floors at leaves, strictly above
`goAlone₁/₂` at every `.step` node. -/
def StagePlan.IsValidTarget (Φ : FloorFamily R) :
    {T : StageGame R} → StagePlan T → (R × R) → Prop
  | .leaf A B G, .leaf, w =>
    (Φ.floor A B).val₁ G ≤ w.1 ∧ (Φ.floor A B).val₂ G ≤ w.2
  | .step _ _ c₁ c₂ _, .step t₁ t₂ child, w =>
    (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ < w.1 ∧
    (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₂ Φ < w.2

/-- `ρ` follows `π`'s designated stage profiles as stage Nash equilibria at every node. -/
def TreeRule.FollowsPlanNash : {T : StageGame R} → TreeRule T → StagePlan T → Prop
  | .leaf _ _ _, .leaf _, .leaf => True
  | .step _ _ c₁ c₂ _, .step v rchild, .step t₁ t₂ pchild =>
    (∀ s₁', (rchild s₁' t₂).rootVal.1 - c₁ s₁' ≤ (rchild t₁ t₂).rootVal.1 - c₁ t₁) ∧
    (∀ s₂', (rchild t₁ s₂').rootVal.2 - c₂ s₂' ≤ (rchild t₁ t₂).rootVal.2 - c₂ t₂) ∧
    ((rchild t₁ t₂).rootVal.1 - c₁ t₁, (rchild t₁ t₂).rootVal.2 - c₂ t₂) = v ∧
    ∀ s₁ s₂, (rchild s₁ s₂).FollowsPlanNash (pchild s₁ s₂)

/-- **Two-sided recursive lower bound**: any leaf-secure `TreeRule` whose stage Nash equilibria
follow `π` automatically pays at least `(π.goAlone₁ Φ, π.goAlone₂ Φ)` at the root (and every
subgame). -/
theorem TreeRule.follows_ge_goAlone (Φ : FloorFamily R) :
    ∀ {T : StageGame R} (ρ : TreeRule T) (π : StagePlan T),
      ρ.IsLeafSecure Φ → ρ.FollowsPlanNash π →
      π.goAlone₁ Φ ≤ ρ.rootVal.1 ∧ π.goAlone₂ Φ ≤ ρ.rootVal.2
  | .leaf _ _ _, .leaf _, .leaf, hS, _ => hS
  | .step _ _ c₁ c₂ _, .step v rchild, .step t₁ t₂ pchild, hS, hF => by
    rcases hF with ⟨hN₁, hN₂, heq, hch⟩
    have hv1 : (rchild t₁ t₂).rootVal.1 - c₁ t₁ = v.1 := congrArg Prod.fst heq
    have hv2 : (rchild t₁ t₂).rootVal.2 - c₂ t₂ = v.2 := congrArg Prod.snd heq
    constructor
    · refine finMax_le_iff.mpr fun s₁ => ?_
      have hih := (follows_ge_goAlone Φ (rchild s₁ t₂) (pchild s₁ t₂) (hS s₁ t₂) (hch s₁ t₂)).1
      have hn := hN₁ s₁
      change _ ≤ v.1
      linarith
    · refine finMax_le_iff.mpr fun s₂ => ?_
      have hih := (follows_ge_goAlone Φ (rchild t₁ s₂) (pchild t₁ s₂) (hS t₁ s₂) (hch t₁ s₂)).2
      have hn := hN₂ s₂
      change _ ≤ v.2
      linarith

end StagePlans

/-! ### §2 Symmetric Two-Sided Carried-Target Midpoint Recursion (`carriedRule2`) -/

section CarriedRule2

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Off-path target after a unilateral deviation by Player 1 (`s₁ ≠ t₁, s₂ = t₂`):
at a leaf, pay `(val₁, M - val₁)`; at a `.step`, pay the midpoint between `goAlone₁` and
`min (M - goAlone₂) (w₁ + cost₁)`. -/
def offPathTarget₁ (Φ : FloorFamily R) :
    {T : StageGame R} → StagePlan T → R → R → R × R
  | .leaf A B G, .leaf, _, _ =>
    let a := (Φ.floor A B).val₁ G
    (a, maxSurplus G - a)
  | .step S' S₂' c₁' c₂' cont', .step t₁' t₂' ch', w₁, cost₁ =>
    let T' := StageGame.step S' S₂' c₁' c₂' cont'
    let p' : StagePlan T' := StagePlan.step t₁' t₂' ch'
    let a := p'.goAlone₁ Φ
    let b := min (T'.maxSurplusRec - p'.goAlone₂ Φ) (w₁ + cost₁)
    let w₁' := (a + b) / 2
    (w₁', T'.maxSurplusRec - w₁')

/-- Off-path target after a unilateral deviation by Player 2 (`s₁ = t₁, s₂ ≠ t₂`):
exact symmetric mirror of `offPathTarget₁`. -/
def offPathTarget₂ (Φ : FloorFamily R) :
    {T : StageGame R} → StagePlan T → R → R → R × R
  | .leaf A B G, .leaf, _, _ =>
    let a₂ := (Φ.floor A B).val₂ G
    (maxSurplus G - a₂, a₂)
  | .step S' S₂' c₁' c₂' cont', .step t₁' t₂' ch', w₂, cost₂ =>
    let T' := StageGame.step S' S₂' c₁' c₂' cont'
    let p' : StagePlan T' := StagePlan.step t₁' t₂' ch'
    let a₂ := p'.goAlone₂ Φ
    let b₂ := min (T'.maxSurplusRec - p'.goAlone₁ Φ) (w₂ + cost₂)
    let w₂' := (a₂ + b₂) / 2
    (T'.maxSurplusRec - w₂', w₂')

/-- Symmetric derived-default split of `T` along `π` (used on simultaneous double deviations
`s₁ ≠ t₁ ∧ s₂ ≠ t₂` — completely symmetric between both players!). -/
def symmetricSplitTarget (Φ : FloorFamily R) {T : StageGame R} (π : StagePlan T) : R × R :=
  let d₁ := π.goAlone₁ Φ
  let d₂ := π.goAlone₂ Φ
  let rem := T.maxSurplusRec - d₁ - d₂
  (d₁ + rem / 2, d₂ + rem / 2)

/-- **Two-sided carried-target midpoint recursive rule (`carriedRule2`)**:
* On-path (`s₁ = t₁ ∧ s₂ = t₂`): reimburse both sunk costs `(w.1 + c₁ t₁, w.2 + c₂ t₂)`.
* Player-1 lone deviation (`s₁ ≠ t₁ ∧ s₂ = t₂`): `offPathTarget₁`.
* Player-2 lone deviation (`s₁ = t₁ ∧ s₂ ≠ t₂`): `offPathTarget₂`.
* Double deviation (`s₁ ≠ t₁ ∧ s₂ ≠ t₂`): `symmetricSplitTarget`. -/
def carriedRule2 (Φ : FloorFamily R) :
    {T : StageGame R} → StagePlan T → (R × R) → TreeRule T
  | .leaf _ _ _, .leaf, w => .leaf w
  | .step _ _ c₁ c₂ _, .step t₁ t₂ child, w =>
    .step w fun s₁ s₂ =>
      carriedRule2 Φ (child s₁ s₂)
        (if s₁ = t₁ ∧ s₂ = t₂ then (w.1 + c₁ t₁, w.2 + c₂ t₂)
         else if s₂ = t₂ then offPathTarget₁ Φ (child s₁ s₂) w.1 (c₁ s₁)
         else if s₁ = t₁ then offPathTarget₂ Φ (child s₁ s₂) w.2 (c₂ s₂)
         else symmetricSplitTarget Φ (child s₁ s₂))

theorem carriedRule2_rootVal (Φ : FloorFamily R) {T : StageGame R}
    (π : StagePlan T) (w : R × R) : (carriedRule2 Φ π w).rootVal = w := by
  cases π <;> rfl

theorem StagePlan.isValidTarget_of_lt (Φ : FloorFamily R) {T : StageGame R}
    (p : StagePlan T) {w : R × R} (h1 : p.goAlone₁ Φ < w.1) (h2 : p.goAlone₂ Φ < w.2) :
    p.IsValidTarget Φ w := by
  cases p with
  | leaf => exact ⟨h1.le, h2.le⟩
  | step _ _ _ => exact ⟨h1, h2⟩

theorem offPathTarget₁_spec (Φ : FloorFamily R) {T : StageGame R} (p : StagePlan T)
    (w₁ cost₁ : R) (hSlack : p.HasStrictSlack Φ) (hdet : p.goAlone₁ Φ < w₁ + cost₁) :
    let w' := offPathTarget₁ Φ p w₁ cost₁
    w'.1 + w'.2 = T.maxSurplusRec ∧ p.IsValidTarget Φ w' ∧ w'.1 - cost₁ < w₁ := by
  cases p with
  | @leaf A B G =>
    have hadd := (Φ.floor A B).add_le_maxSurplus G
    change (Φ.floor A B).val₁ G < w₁ + cost₁ at hdet
    refine ⟨by simp [offPathTarget₁, StageGame.maxSurplusRec], ⟨le_rfl, ?_⟩, ?_⟩
    · simp only [offPathTarget₁]; linarith
    · simp only [offPathTarget₁]; linarith
  | @step S' S₂' c₁' c₂' cont' t₁' t₂' ch' =>
    set T' := StageGame.step S' S₂' c₁' c₂' cont'
    set p' : StagePlan T' := StagePlan.step t₁' t₂' ch'
    set a := p'.goAlone₁ Φ
    set b := min (T'.maxSurplusRec - p'.goAlone₂ Φ) (w₁ + cost₁)
    have hslack1 : a + p'.goAlone₂ Φ < T'.maxSurplusRec := hSlack.1
    have hab : a < b := lt_min (by linarith) hdet
    set w₁' := (a + b) / 2
    have hw1_gt : a < w₁' := by change a < (a + b) / 2; linarith
    have hw1_lt_b : w₁' < b := by change (a + b) / 2 < b; linarith
    have hb1 : b ≤ T'.maxSurplusRec - p'.goAlone₂ Φ := min_le_left _ _
    have hb2 : b ≤ w₁ + cost₁ := min_le_right _ _
    refine ⟨by change w₁' + (T'.maxSurplusRec - w₁') = T'.maxSurplusRec; ring,
      ⟨hw1_gt, by change p'.goAlone₂ Φ < T'.maxSurplusRec - w₁'; linarith⟩,
      by change w₁' - cost₁ < w₁; linarith⟩

theorem offPathTarget₂_spec (Φ : FloorFamily R) {T : StageGame R} (p : StagePlan T)
    (w₂ cost₂ : R) (hSlack : p.HasStrictSlack Φ) (hdet : p.goAlone₂ Φ < w₂ + cost₂) :
    let w' := offPathTarget₂ Φ p w₂ cost₂
    w'.1 + w'.2 = T.maxSurplusRec ∧ p.IsValidTarget Φ w' ∧ w'.2 - cost₂ < w₂ := by
  cases p with
  | @leaf A B G =>
    have hadd := (Φ.floor A B).add_le_maxSurplus G
    change (Φ.floor A B).val₂ G < w₂ + cost₂ at hdet
    refine ⟨by simp [offPathTarget₂, StageGame.maxSurplusRec], ⟨?_, le_rfl⟩, ?_⟩
    · simp only [offPathTarget₂]; linarith
    · simp only [offPathTarget₂]; linarith
  | @step S' S₂' c₁' c₂' cont' t₁' t₂' ch' =>
    set T' := StageGame.step S' S₂' c₁' c₂' cont'
    set p' : StagePlan T' := StagePlan.step t₁' t₂' ch'
    set a₂ := p'.goAlone₂ Φ
    set b₂ := min (T'.maxSurplusRec - p'.goAlone₁ Φ) (w₂ + cost₂)
    have hslack1 : p'.goAlone₁ Φ + a₂ < T'.maxSurplusRec := hSlack.1
    have hab : a₂ < b₂ := lt_min (by linarith) hdet
    set w₂' := (a₂ + b₂) / 2
    have hw2_gt : a₂ < w₂' := by change a₂ < (a₂ + b₂) / 2; linarith
    have hw2_lt_b : w₂' < b₂ := by change (a₂ + b₂) / 2 < b₂; linarith
    have hb1 : b₂ ≤ T'.maxSurplusRec - p'.goAlone₁ Φ := min_le_left _ _
    have hb2 : b₂ ≤ w₂ + cost₂ := min_le_right _ _
    refine ⟨by change (T'.maxSurplusRec - w₂') + w₂' = T'.maxSurplusRec; ring,
      ⟨by change p'.goAlone₁ Φ < T'.maxSurplusRec - w₂'; linarith, hw2_gt⟩,
      by change w₂' - cost₂ < w₂; linarith⟩

theorem symmetricSplitTarget_spec (Φ : FloorFamily R) {T : StageGame R} (p : StagePlan T)
    (hSlack : p.HasStrictSlack Φ) :
    let w' := symmetricSplitTarget Φ p
    w'.1 + w'.2 = T.maxSurplusRec ∧ p.IsValidTarget Φ w' := by
  cases p with
  | @leaf A B G =>
    have hadd := (Φ.floor A B).add_le_maxSurplus G
    refine ⟨by unfold symmetricSplitTarget; dsimp only; ring, ?_, ?_⟩
    · change (Φ.floor A B).val₁ G ≤ (Φ.floor A B).val₁ G +
        (maxSurplus G - (Φ.floor A B).val₁ G - (Φ.floor A B).val₂ G) / 2
      linarith
    · change (Φ.floor A B).val₂ G ≤ (Φ.floor A B).val₂ G +
        (maxSurplus G - (Φ.floor A B).val₁ G - (Φ.floor A B).val₂ G) / 2
      linarith
  | @step S' S₂' c₁' c₂' cont' t₁' t₂' ch' =>
    have hslack1 := hSlack.1
    refine ⟨by unfold symmetricSplitTarget; dsimp only; ring, ?_, ?_⟩
    · unfold symmetricSplitTarget; dsimp only; linarith
    · unfold symmetricSplitTarget; dsimp only; linarith

/-- **Main two-sided recursive theorem for `carriedRule2`**:
Whenever `π : StagePlan T` is efficient everywhere and every `.step` node has strict interior
slack (`goAlone₁ + goAlone₂ < maxSurplusRec`), for *any* root target `w` exhausting
`T.maxSurplusRec` with `π.IsValidTarget Φ w`, `carriedRule2 Φ π w` is:
1. **Pareto at every node** (on-path, lone-deviation, and double-deviation!),
2. **`Φ`-secure at every leaf**, and
3. **Strictly subgame-perfect contact-time invariant** at every node! -/
theorem carriedRule2_spec (Φ : FloorFamily R) :
    ∀ {T : StageGame R} (π : StagePlan T) (w : R × R),
      π.IsEfficientEverywhere → π.HasStrictSlack Φ →
      w.1 + w.2 = T.maxSurplusRec → π.IsValidTarget Φ w →
      (carriedRule2 Φ π w).IsParetoEverywhere ∧
      (carriedRule2 Φ π w).IsLeafSecure Φ ∧
      (carriedRule2 Φ π w).IsStrictSubgameCTI
  | .leaf _ _ _, .leaf, w, _, _, hsum, hvalid => by
    rcases hvalid with ⟨h1, h2⟩
    exact ⟨hsum, ⟨h1, h2⟩, trivial⟩
  | .step S₁ S₂ c₁ c₂ cont, .step t₁ t₂ child, w,
      hEffAll, hSlackAll, hsum, hvalid => by
    rcases hEffAll with ⟨hEff, hEffC⟩
    rcases hSlackAll with ⟨_, hSlackC⟩
    rcases hvalid with ⟨hw1, hw2⟩
    have hchild : ∀ s₁ s₂,
        let w' :=
          if s₁ = t₁ ∧ s₂ = t₂ then (w.1 + c₁ t₁, w.2 + c₂ t₂)
          else if s₂ = t₂ then offPathTarget₁ Φ (child s₁ s₂) w.1 (c₁ s₁)
          else if s₁ = t₁ then offPathTarget₂ Φ (child s₁ s₂) w.2 (c₂ s₂)
          else symmetricSplitTarget Φ (child s₁ s₂)
        (carriedRule2 Φ (child s₁ s₂) w').IsParetoEverywhere ∧
        (carriedRule2 Φ (child s₁ s₂) w').IsLeafSecure Φ ∧
        (carriedRule2 Φ (child s₁ s₂) w').IsStrictSubgameCTI ∧
        (s₁ ≠ t₁ → s₂ = t₂ → w'.1 - c₁ s₁ < w.1) ∧
        (s₁ = t₁ → s₂ ≠ t₂ → w'.2 - c₂ s₂ < w.2) := by
      intro s₁ s₂
      dsimp only
      by_cases e₁ : s₁ = t₁
      · by_cases e₂ : s₂ = t₂
        · subst e₁; subst e₂
          have hgo₁ : (child s₁ s₂).goAlone₁ Φ - c₁ s₁ ≤
              (StagePlan.step (c₁ := c₁) (c₂ := c₂) s₁ s₂ child).goAlone₁ Φ :=
            le_finMax (fun s => (child s s₂).goAlone₁ Φ - c₁ s) s₁
          have hgo₂ : (child s₁ s₂).goAlone₂ Φ - c₂ s₂ ≤
              (StagePlan.step (c₁ := c₁) (c₂ := c₂) s₁ s₂ child).goAlone₂ Φ :=
            le_finMax (fun s => (child s₁ s).goAlone₂ Φ - c₂ s) s₂
          have hw1' : (child s₁ s₂).goAlone₁ Φ < w.1 + c₁ s₁ := by linarith
          have hw2' : (child s₁ s₂).goAlone₂ Φ < w.2 + c₂ s₂ := by linarith
          have hsum' : (w.1 + c₁ s₁) + (w.2 + c₂ s₂) = (cont s₁ s₂).maxSurplusRec := by linarith
          have hrec := carriedRule2_spec Φ (child s₁ s₂) (w.1 + c₁ s₁, w.2 + c₂ s₂)
            (hEffC s₁ s₂) (hSlackC s₁ s₂) hsum'
            (StagePlan.isValidTarget_of_lt Φ (child s₁ s₂) hw1' hw2')
          simp only [and_self, ↓reduceIte]
          exact ⟨hrec.1, hrec.2.1, hrec.2.2, fun h _ => absurd rfl h, fun _ h => absurd rfl h⟩
        · subst e₁
          simp only [e₂, and_false, ↓reduceIte]
          have hgo₂ : (child s₁ s₂).goAlone₂ Φ - c₂ s₂ ≤
              (StagePlan.step (c₁ := c₁) (c₂ := c₂) s₁ t₂ child).goAlone₂ Φ :=
            le_finMax (fun s => (child s₁ s).goAlone₂ Φ - c₂ s) s₂
          have hdet₂ : (child s₁ s₂).goAlone₂ Φ < w.2 + c₂ s₂ := by linarith
          have hprops := offPathTarget₂_spec Φ (child s₁ s₂) w.2 (c₂ s₂) (hSlackC s₁ s₂) hdet₂
          have hrec := carriedRule2_spec Φ (child s₁ s₂)
            (offPathTarget₂ Φ (child s₁ s₂) w.2 (c₂ s₂))
            (hEffC s₁ s₂) (hSlackC s₁ s₂) hprops.1 hprops.2.1
          exact ⟨hrec.1, hrec.2.1, hrec.2.2, fun h _ => absurd rfl h, fun _ _ => hprops.2.2⟩
      · by_cases e₂ : s₂ = t₂
        · subst e₂
          simp only [e₁, false_and, ↓reduceIte]
          have hgo₁ : (child s₁ s₂).goAlone₁ Φ - c₁ s₁ ≤
              (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ s₂ child).goAlone₁ Φ :=
            le_finMax (fun s => (child s s₂).goAlone₁ Φ - c₁ s) s₁
          have hdet₁ : (child s₁ s₂).goAlone₁ Φ < w.1 + c₁ s₁ := by linarith
          have hprops := offPathTarget₁_spec Φ (child s₁ s₂) w.1 (c₁ s₁) (hSlackC s₁ s₂) hdet₁
          have hrec := carriedRule2_spec Φ (child s₁ s₂)
            (offPathTarget₁ Φ (child s₁ s₂) w.1 (c₁ s₁))
            (hEffC s₁ s₂) (hSlackC s₁ s₂) hprops.1 hprops.2.1
          exact ⟨hrec.1, hrec.2.1, hrec.2.2, fun _ _ => hprops.2.2, fun h _ => False.elim h⟩
        · simp only [e₁, e₂, and_self, ↓reduceIte]
          have hprops := symmetricSplitTarget_spec Φ (child s₁ s₂) (hSlackC s₁ s₂)
          have hrec := carriedRule2_spec Φ (child s₁ s₂) (symmetricSplitTarget Φ (child s₁ s₂))
            (hEffC s₁ s₂) (hSlackC s₁ s₂) hprops.1 hprops.2
          exact ⟨hrec.1, hrec.2.1, hrec.2.2, fun _ h => False.elim h, fun h _ => False.elim h⟩
    refine ⟨⟨hsum, fun s₁ s₂ => (hchild s₁ s₂).1⟩, fun s₁ s₂ => (hchild s₁ s₂).2.1,
      ⟨⟨t₁, t₂, fun s₁' hne => ?_, fun s₂' hne => ?_, ?_⟩, fun s₁ s₂ => (hchild s₁ s₂).2.2.1⟩⟩
    · simp only [carriedRule2_rootVal, hne, false_and, and_self, ↓reduceIte]
      have hdet := (hchild s₁' t₂).2.2.2.1 hne rfl
      simp only [hne, false_and, ↓reduceIte] at hdet
      linarith
    · simp only [carriedRule2_rootVal, hne, and_false, and_self, ↓reduceIte]
      have hdet := (hchild t₁ s₂').2.2.2.2 rfl hne
      simp only [hne, and_false, ↓reduceIte] at hdet
      linarith
    · simp [carriedRule2_rootVal]

end CarriedRule2

/-! ### §3 Exact Two-Sided Stage-Branch Threat-Resistance Characterization (`↔`) -/

section TwoSidedBranchCharacterization

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Add a new stage-0 option `none` (at cost `c_new`, entering subtree `H s₂` for each
opponent choice `s₂ : S₂.α`) for Player 1 at a two-sided `.step` node. -/
def addStageBranch₁ (S₁ S₂ : FinAct) (c₁ : S₁.α → R) (c₂ : S₂.α → R)
    (cont : S₁.α → S₂.α → StageGame R) (c_new : R) (H : S₂.α → StageGame R) : StageGame R :=
  .step (finAct (Option S₁.α)) S₂
    (fun s => match s with | some a => c₁ a | none => c_new) c₂
    (fun s s₂ => match s with | some a => cont a s₂ | none => H s₂)

/-- Lift a two-sided `StagePlan` across `addStageBranch₁`, keeping target `(some t₁, t₂)`. -/
def liftStagePlan₁ {S₁ S₂ : FinAct} (c₁ : S₁.α → R) (c₂ : S₂.α → R)
    {cont : S₁.α → S₂.α → StageGame R} (c_new : R) {H : S₂.α → StageGame R}
    (t₁ : S₁.α) (t₂ : S₂.α)
    (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) (pH : ∀ s₂, StagePlan (H s₂)) :
    StagePlan (addStageBranch₁ S₁ S₂ c₁ c₂ cont c_new H) :=
  .step (some t₁) t₂ fun s s₂ => match s with
    | some a => child a s₂
    | none => pH s₂

omit [IsStrictOrderedRing R] in
/-- **Exact two-sided non-productivity (`↔`)**: adding stage branch `(c_new, H)`
leaves `maxSurplusRec` invariant iff
`∀ s₂, (H s₂).maxSurplusRec - c_new - c₂ s₂ ≤ T.maxSurplusRec`. -/
theorem addStageBranch₁_maxSurplus_eq_iff (S₁ S₂ : FinAct) (c₁ : S₁.α → R) (c₂ : S₂.α → R)
    (cont : S₁.α → S₂.α → StageGame R) (c_new : R) (H : S₂.α → StageGame R) :
    (addStageBranch₁ S₁ S₂ c₁ c₂ cont c_new H).maxSurplusRec =
        (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec ↔
      ∀ s₂ : S₂.α, (H s₂).maxSurplusRec - c_new - c₂ s₂ ≤
        (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec := by
  have heq : (addStageBranch₁ S₁ S₂ c₁ c₂ cont c_new H).maxSurplusRec =
      max (finMax fun s₂ : S₂.α => (H s₂).maxSurplusRec - c_new - c₂ s₂)
          (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨s₁, s₂⟩ => ?_
      cases s₁ with
      | none =>
        exact le_max_of_le_left
          (le_finMax (fun s₂ : S₂.α => (H s₂).maxSurplusRec - c_new - c₂ s₂) s₂)
      | some a =>
        exact le_max_of_le_right
          (le_finMax (fun s : S₁.α × S₂.α => (cont s.1 s.2).maxSurplusRec - c₁ s.1 - c₂ s.2)
            (a, s₂))
    · refine max_le ?_ ?_
      · refine finMax_le_iff.mpr fun s₂ => ?_
        exact le_finMax
          (fun s : Option S₁.α × S₂.α =>
            (match s.1 with | some a => cont a s.2 | none => H s.2).maxSurplusRec -
              (match s.1 with | some a => c₁ a | none => c_new) - c₂ s.2) (none, s₂)
      · refine finMax_le_iff.mpr fun ⟨a, s₂⟩ => ?_
        exact le_finMax
          (fun s : Option S₁.α × S₂.α =>
            (match s.1 with | some a => cont a s.2 | none => H s.2).maxSurplusRec -
              (match s.1 with | some a => c₁ a | none => c_new) - c₂ s.2) (some a, s₂)
  rw [heq, max_eq_right_iff, finMax_le_iff]

/-- **Exact two-sided non-predation characterization (`↔`)**: adding stage branch `(c_new, H)`
leaves `goAlone₁ Φ` invariant iff `(pH t₂).goAlone₁ Φ - c_new ≤ π.goAlone₁ Φ`. -/
theorem addStageBranch₁_goAlone₁_eq_iff (Φ : FloorFamily R) (S₁ S₂ : FinAct) (c₁ : S₁.α → R)
    (c₂ : S₂.α → R) (cont : S₁.α → S₂.α → StageGame R) (c_new : R) (H : S₂.α → StageGame R)
    (t₁ : S₁.α) (t₂ : S₂.α)
    (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) (pH : ∀ s₂, StagePlan (H s₂)) :
    (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₁ Φ =
        (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ ↔
      (pH t₂).goAlone₁ Φ - c_new ≤
        (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ := by
  have hfun : (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₁ Φ =
      finMax fun s : Option S₁.α =>
        match s with
        | some a => (child a t₂).goAlone₁ Φ - c₁ a
        | none => (pH t₂).goAlone₁ Φ - c_new := by
    unfold liftStagePlan₁ addStageBranch₁
    rw [StagePlan.goAlone₁_step]
    congr 1
    funext s
    cases s <;> rfl
  have heq : (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₁ Φ =
      max ((pH t₂).goAlone₁ Φ - c_new)
          ((StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ) := by
    rw [hfun]
    apply le_antisymm
    · refine finMax_le_iff.mpr fun s => ?_
      cases s with
      | none => exact le_max_left _ _
      | some a =>
        exact le_max_of_le_right
          (le_finMax (fun s₁ : S₁.α => (child s₁ t₂).goAlone₁ Φ - c₁ s₁) a)
    · refine max_le ?_ ?_
      · exact le_finMax (fun s : Option S₁.α =>
          match s with
          | some a => (child a t₂).goAlone₁ Φ - c₁ a
          | none => (pH t₂).goAlone₁ Φ - c_new) none
      · refine finMax_le_iff.mpr fun a => ?_
        exact le_finMax (fun s : Option S₁.α =>
          match s with
          | some a => (child a t₂).goAlone₁ Φ - c₁ a
          | none => (pH t₂).goAlone₁ Φ - c_new) (some a)
  rw [heq]
  exact max_eq_right_iff

/-- Player 2's `goAlone₂` is **unconditionally invariant** under adding any Player-1 stage-0
branch `(c_new, H)` — no matter how destructive `H` is to Player 2! -/
theorem liftStagePlan₁_goAlone₂ (Φ : FloorFamily R) {S₁ S₂ : FinAct} (c₁ : S₁.α → R)
    (c₂ : S₂.α → R) {cont : S₁.α → S₂.α → StageGame R} (c_new : R) {H : S₂.α → StageGame R}
    (t₁ : S₁.α) (t₂ : S₂.α)
    (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) (pH : ∀ s₂, StagePlan (H s₂)) :
    (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₂ Φ =
      (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₂ Φ := rfl

/-- **Exact two-sided extensive-form branch-threat invariance (`↔`)**:
Adding `(c_new, H)` for Player 1 leaves `(maxSurplusRec, goAlone₁ Φ, goAlone₂ Φ)` invariant
**iff** `(c_new, H)` is non-productive across all `s₂` and non-predatory against `t₂` — with
**zero** restriction on `H`'s harm to Player 2! -/
theorem addStageBranch₁_invariant_iff (Φ : FloorFamily R) (S₁ S₂ : FinAct) (c₁ : S₁.α → R)
    (c₂ : S₂.α → R) (cont : S₁.α → S₂.α → StageGame R) (c_new : R) (H : S₂.α → StageGame R)
    (t₁ : S₁.α) (t₂ : S₂.α)
    (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) (pH : ∀ s₂, StagePlan (H s₂)) :
    ((addStageBranch₁ S₁ S₂ c₁ c₂ cont c_new H).maxSurplusRec =
        (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec ∧
      (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₁ Φ =
        (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ ∧
      (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₂ Φ =
        (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₂ Φ) ↔
    ((∀ s₂ : S₂.α, (H s₂).maxSurplusRec - c_new - c₂ s₂ ≤
        (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec) ∧
      (pH t₂).goAlone₁ Φ - c_new ≤
        (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ) := by
  rw [addStageBranch₁_maxSurplus_eq_iff, addStageBranch₁_goAlone₁_eq_iff, liftStagePlan₁_goAlone₂]
  simp

/-- **Corollary (Two-sided carried-target invariance)**: every valid `carriedRule2` root
outcome `w` remains supported with the exact same root payoff, Pareto everywhere, leaf-secure
everywhere, and strictly subgame-perfect CTI everywhere after adding any non-productive,
non-predatory threat branch `(c_new, H)`. -/
theorem addStageBranch₁_carriedRule2_invariant (Φ : FloorFamily R) (S₁ S₂ : FinAct)
    (c₁ : S₁.α → R) (c₂ : S₂.α → R) (cont : S₁.α → S₂.α → StageGame R)
    (c_new : R) (H : S₂.α → StageGame R) (t₁ : S₁.α) (t₂ : S₂.α)
    (child : ∀ s₁ s₂, StagePlan (cont s₁ s₂)) (pH : ∀ s₂, StagePlan (H s₂))
    (hnp : ∀ s₂ : S₂.α, (H s₂).maxSurplusRec - c_new - c₂ s₂ ≤
      (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec)
    (hnpr : (pH t₂).goAlone₁ Φ - c_new ≤
      (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).goAlone₁ Φ)
    (hEff : (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).IsEfficientEverywhere)
    (hSlack : (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).HasStrictSlack Φ)
    (hEffH : ∀ s₂, (pH s₂).IsEfficientEverywhere) (hSlackH : ∀ s₂, (pH s₂).HasStrictSlack Φ)
    (w : R × R) (hsum : w.1 + w.2 = (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec)
    (hvalid : (StagePlan.step (c₁ := c₁) (c₂ := c₂) t₁ t₂ child).IsValidTarget Φ w) :
    let ρ' := carriedRule2 Φ (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH) w
    ρ'.rootVal = w ∧ ρ'.IsParetoEverywhere ∧ ρ'.IsLeafSecure Φ ∧ ρ'.IsStrictSubgameCTI := by
  have hM := (addStageBranch₁_maxSurplus_eq_iff S₁ S₂ c₁ c₂ cont c_new H).mpr hnp
  have hG₁ := (addStageBranch₁_goAlone₁_eq_iff Φ S₁ S₂ c₁ c₂ cont c_new H t₁ t₂ child pH).mpr hnpr
  have hG₂ := liftStagePlan₁_goAlone₂ Φ c₁ c₂ c_new t₁ t₂ child pH
  have hEff' : (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).IsEfficientEverywhere := by
    refine ⟨?_, fun s s₂ => ?_⟩
    · change (cont t₁ t₂).maxSurplusRec - c₁ t₁ - c₂ t₂ =
        (addStageBranch₁ S₁ S₂ c₁ c₂ cont c_new H).maxSurplusRec
      rw [hM]; exact hEff.1
    · cases s with
      | some a => exact hEff.2 a s₂
      | none => exact hEffH s₂
  have hSlack' : (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).HasStrictSlack Φ := by
    refine ⟨?_, fun s s₂ => ?_⟩
    · change (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₁ Φ +
          (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₂ Φ <
        (addStageBranch₁ S₁ S₂ c₁ c₂ cont c_new H).maxSurplusRec
      rw [hM, hG₁, hG₂]; exact hSlack.1
    · cases s with
      | some a => exact hSlack.2 a s₂
      | none => exact hSlackH s₂
  have hvalid' : (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).IsValidTarget Φ w := by
    change (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₁ Φ < w.1 ∧
      (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH).goAlone₂ Φ < w.2
    rw [hG₁, hG₂]; exact hvalid
  have hspec := carriedRule2_spec Φ (liftStagePlan₁ c₁ c₂ c_new t₁ t₂ child pH) w
    hEff' hSlack' (by rw [hM]; exact hsum) hvalid'
  exact ⟨carriedRule2_rootVal _ _ _, hspec.1, hspec.2.1, hspec.2.2⟩

end TwoSidedBranchCharacterization

/-! ### §4 Two-Stage Bilateral Armament → Productive Venture Benchmark -/

section BilateralArmament

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Leaf game after both players chose whether to arm (`armed₁, armed₂ : Bool`) and whether both
invested in a mutual exchange (`built : Bool`):
* Each player chooses `(give, threaten) : Bool × Bool`:
  - `give` delivers a good worth `v / 2` to the *other* player (when `built = true`).
  - `threaten` executes a costly threat (`-ε` to actor, `-d` to opponent, active when armed). -/
def bilateralLeaf (v ε d : R) (armed₁ armed₂ built : Bool) :
    TwoPlayerGame (Bool × Bool) (Bool × Bool) R where
  u₁ x y :=
    (if built && y.1 then v / 2 else 0) -
    (if armed₁ && x.2 then ε else 0) -
    (if armed₂ && y.2 then d else 0)
  u₂ x y :=
    (if built && x.1 then v / 2 else 0) -
    (if armed₂ && y.2 then ε else 0) -
    (if armed₁ && x.2 then d else 0)

theorem bilateralLeaf_maxSurplus (v ε d : R) (hv : 0 ≤ v) (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (a₁ a₂ built : Bool) :
    maxSurplus (bilateralLeaf v ε d a₁ a₂ built) = if built then v else 0 := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ⟨⟨g₁, t₁⟩, ⟨g₂, t₂⟩⟩ => ?_
    cases a₁ <;> cases a₂ <;> cases built <;> cases g₁ <;> cases t₁ <;> cases g₂ <;> cases t₂ <;>
      simp [bilateralLeaf] <;> linarith
  · cases built with
    | false =>
      exact le_trans (by simp [bilateralLeaf])
        (le_finMax (fun p : (Bool × Bool) × (Bool × Bool) =>
          (bilateralLeaf v ε d a₁ a₂ false).u₁ p.1 p.2 +
          (bilateralLeaf v ε d a₁ a₂ false).u₂ p.1 p.2) ((true, false), (true, false)))
    | true =>
      exact le_trans (by simp [bilateralLeaf])
        (le_finMax (fun p : (Bool × Bool) × (Bool × Bool) =>
          (bilateralLeaf v ε d a₁ a₂ true).u₁ p.1 p.2 +
          (bilateralLeaf v ε d a₁ a₂ true).u₂ p.1 p.2) ((true, false), (true, false)))

theorem bilateralLeaf_iesdsFix (v ε d : R) (hv : 0 ≤ v) (hε : 0 < ε)
    (a₁ a₂ built : Bool) :
    iesdsFixSec₁ (bilateralLeaf v ε d a₁ a₂ built) = 0 ∧
    iesdsFixSec₂ (bilateralLeaf v ε d a₁ a₂ built) = 0 := by
  let G := bilateralLeaf v ε d a₁ a₂ built
  let N := Fintype.card (Bool × Bool) + Fintype.card (Bool × Bool)
  have hA1 : ∀ x ∈ (iesdsSets G 1).1, a₁ = true → x.2 = false := by
    intro ⟨g₁, t₁⟩ hx ha₁
    rw [iesdsSets, mem_undomStep₁_iff] at hx
    cases t₁ with
    | false => rfl
    | true =>
      exfalso; apply hx.2
      refine ⟨(g₁, false), Finset.mem_univ _, fun ⟨g₂, t₂⟩ _ => ?_⟩
      cases a₂ <;> cases built <;> cases g₂ <;> cases t₂ <;>
        simp [G, bilateralLeaf, ha₁] <;> linarith
  have hB1 : ∀ y ∈ (iesdsSets G 1).2, a₂ = true → y.2 = false := by
    intro ⟨g₂, t₂⟩ hy ha₂
    rw [iesdsSets, mem_undomStep₂_iff] at hy
    cases t₂ with
    | false => rfl
    | true =>
      exfalso; apply hy.2
      refine ⟨(g₂, false), Finset.mem_univ _, fun ⟨g₁, t₁⟩ _ => ?_⟩
      cases a₁ <;> cases built <;> cases g₁ <;> cases t₁ <;>
        simp [G, bilateralLeaf, ha₂] <;> linarith
  have hsurvA : ∀ k, (false, false) ∈ (iesdsSets G k).1 := by
    intro k
    induction k with
    | zero => exact Finset.mem_univ _
    | succ m ih =>
      rw [iesdsSets, mem_undomStep₁_iff]
      refine ⟨ih, ?_⟩
      rintro ⟨⟨g₁', t₁'⟩, _, hlt⟩
      obtain ⟨⟨g₂, t₂⟩, hy⟩ := (iesdsSets_nonempty G m).2
      have h := hlt (g₂, t₂) hy
      cases a₁ <;> cases a₂ <;> cases built <;> cases t₁' <;> cases g₂ <;> cases t₂ <;>
        simp [G, bilateralLeaf] at h <;> linarith
  have hsurvB : ∀ k, (false, false) ∈ (iesdsSets G k).2 := by
    intro k
    induction k with
    | zero => exact Finset.mem_univ _
    | succ m ih =>
      rw [iesdsSets, mem_undomStep₂_iff]
      refine ⟨ih, ?_⟩
      rintro ⟨⟨g₂', t₂'⟩, _, hlt⟩
      obtain ⟨⟨g₁, t₁⟩, hx⟩ := (iesdsSets_nonempty G m).1
      have h := hlt (g₁, t₁) hx
      cases a₁ <;> cases a₂ <;> cases built <;> cases t₂' <;> cases g₁ <;> cases t₁ <;>
        simp [G, bilateralLeaf] at h <;> linarith
  have hcard : N = 8 := by decide
  have hsubA : (iesdsFix G).1 ⊆ (iesdsSets G 1).1 := by
    intro x hx
    have h8 : x ∈ (iesdsSets G 8).1 := by simpa [iesdsFix, N, hcard] using hx
    exact (iesdsSets_step_subset G 1).1 ((iesdsSets_step_subset G 2).1
      ((iesdsSets_step_subset G 3).1 ((iesdsSets_step_subset G 4).1
        ((iesdsSets_step_subset G 5).1 ((iesdsSets_step_subset G 6).1
          ((iesdsSets_step_subset G 7).1 h8))))))
  have hsubB : (iesdsFix G).2 ⊆ (iesdsSets G 1).2 := by
    intro y hy
    have h8 : y ∈ (iesdsSets G 8).2 := by simpa [iesdsFix, N, hcard] using hy
    exact (iesdsSets_step_subset G 1).2 ((iesdsSets_step_subset G 2).2
      ((iesdsSets_step_subset G 3).2 ((iesdsSets_step_subset G 4).2
        ((iesdsSets_step_subset G 5).2 ((iesdsSets_step_subset G 6).2
          ((iesdsSets_step_subset G 7).2 h8))))))
  constructor
  · unfold iesdsFixSec₁ iesdsSec₁
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ⟨g₁, t₁⟩ _ => ?_
      have hle : (iesdsSets G N).2.inf' (iesdsSets_nonempty G N).2 (fun y => G.u₁ (g₁, t₁) y) ≤
          G.u₁ (g₁, t₁) (false, false) :=
        Finset.inf'_le (fun y => G.u₁ (g₁, t₁) y) (hsurvB N)
      refine le_trans hle ?_
      cases a₁ <;> cases a₂ <;> cases built <;> cases t₁ <;>
        simp [G, bilateralLeaf] <;> linarith
    · have hinf : (0 : R) ≤ (iesdsFix G).2.inf' (iesdsSets_nonempty G N).2
          (fun y => G.u₁ (false, false) y) := by
        refine Finset.le_inf' _ _ fun ⟨g₂, t₂⟩ hy => ?_
        cases ha₂ : a₂
        · cases built <;> cases g₂ <;> simp [G, bilateralLeaf, ha₂]; linarith
        · have ht₂ := hB1 (g₂, t₂) (hsubB hy) ha₂
          simp only at ht₂
          cases built <;> cases g₂ <;> simp [G, bilateralLeaf, ha₂, ht₂]; linarith
      exact le_trans hinf (Finset.le_sup'
        (fun x => (iesdsFix G).2.inf' (iesdsSets_nonempty G N).2 fun y => G.u₁ x y) (hsurvA N))
  · unfold iesdsFixSec₂ iesdsSec₂
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ⟨g₂, t₂⟩ _ => ?_
      have hle : (iesdsSets G N).1.inf' (iesdsSets_nonempty G N).1 (fun x => G.u₂ x (g₂, t₂)) ≤
          G.u₂ (false, false) (g₂, t₂) :=
        Finset.inf'_le (fun x => G.u₂ x (g₂, t₂)) (hsurvA N)
      refine le_trans hle ?_
      cases a₁ <;> cases a₂ <;> cases built <;> cases t₂ <;>
        simp [G, bilateralLeaf] <;> linarith
    · have hinf : (0 : R) ≤ (iesdsFix G).1.inf' (iesdsSets_nonempty G N).1
          (fun x => G.u₂ x (false, false)) := by
        refine Finset.le_inf' _ _ fun ⟨g₁, t₁⟩ hx => ?_
        cases ha₁ : a₁
        · cases built <;> cases g₁ <;> simp [G, bilateralLeaf, ha₁]; linarith
        · have ht₁ := hA1 (g₁, t₁) (hsubA hx) ha₁
          simp only at ht₁
          cases built <;> cases g₁ <;> simp [G, bilateralLeaf, ha₁, ht₁]; linarith
      exact le_trans hinf (Finset.le_sup'
        (fun y => (iesdsFix G).1.inf' (iesdsSets_nonempty G N).1 fun x => G.u₂ x y) (hsurvB N))

/-- **Two-stage Bilateral Armament → Mutual Exchange (`bilateralArmingTree`)**:
* Stage 0 (two-sided): both players simultaneously choose whether to arm (`c₀ > 0` each).
* Stage 1 (two-sided): both players simultaneously choose whether to contribute `c₁ / 2` each
  to a mutual exchange worth `v` (`v > c₁ > 0`, realized only if *both* contribute!). -/
def bilateralArmingTree (v ε d c₀ c₁ : R) : StageGame R :=
  .step (finAct Bool) (finAct Bool)
    (fun a₁ => if a₁ then c₀ else 0) (fun a₂ => if a₂ then c₀ else 0)
    fun a₁ a₂ =>
      .step (finAct Bool) (finAct Bool)
        (fun b₁ => if b₁ then c₁ / 2 else 0) (fun b₂ => if b₂ then c₁ / 2 else 0)
        fun b₁ b₂ => .leaf (finAct (Bool × Bool)) (finAct (Bool × Bool))
          (bilateralLeaf v ε d a₁ a₂ (b₁ && b₂))

/-- Efficient two-sided plan: neither player arms at Stage 0 (`false, false`), and both
contribute to the mutual exchange at Stage 1 (`true, true`) in *every* Stage-0 branch. -/
def bilateralArmingPlan (v ε d c₀ c₁ : R) : StagePlan (bilateralArmingTree v ε d c₀ c₁) :=
  .step false false fun _ _ => .step true true fun _ _ => .leaf

private theorem iesdsFixFamily_floor_val₁ {A B : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [Nonempty B] [DecidableEq B] (G : TwoPlayerGame A B R) :
    (iesdsFixFamily.floor (finAct A) (finAct B)).val₁ G = iesdsFixSec₁ G := rfl

private theorem iesdsFixFamily_floor_val₂ {A B : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype B] [Nonempty B] [DecidableEq B] (G : TwoPlayerGame A B R) :
    (iesdsFixFamily.floor (finAct A) (finAct B)).val₂ G = iesdsFixSec₂ G := rfl

/-- **Bilateral Armament resolved by `carriedRule2` + `iesdsFixFamily`**:
For any `0 < c₁ < v`, `0 < c₀`, `0 < ε`, `0 ≤ d`, `carriedRule2` yields the symmetric root
outcome `((v - c₁) / 2, (v - c₁) / 2)` (neither player arms!), is Pareto at every node,
`iesdsFixFamily`-secure at every leaf, and **strictly subgame-perfect CTI** across all four
Stage-0 branches (disarmed, P1 armed, P2 armed, and mutually armed)! -/
theorem bilateralArming_carriedRule2_spec (v ε d c₀ c₁ : R)
    (hε : 0 < ε) (hd : 0 ≤ d) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcv : c₁ < v) :
    let ρ := carriedRule2 iesdsFixFamily (bilateralArmingPlan v ε d c₀ c₁)
      ((v - c₁) / 2, (v - c₁) / 2)
    ρ.rootVal = ((v - c₁) / 2, (v - c₁) / 2) ∧
    ρ.IsParetoEverywhere ∧
    ρ.IsLeafSecure iesdsFixFamily ∧
    ρ.IsStrictSubgameCTI := by
  have hv : 0 ≤ v := by linarith
  let sub : Bool → Bool → StageGame R := fun a₁ a₂ =>
    .step (finAct Bool) (finAct Bool)
      (fun b₁ => if b₁ then c₁ / 2 else 0) (fun b₂ => if b₂ then c₁ / 2 else 0)
      fun b₁ b₂ => .leaf (finAct (Bool × Bool)) (finAct (Bool × Bool))
        (bilateralLeaf v ε d a₁ a₂ (b₁ && b₂))
  let subP : ∀ a₁ a₂, StagePlan (sub a₁ a₂) := fun _ _ => .step true true fun _ _ => .leaf
  have hM_sub : ∀ a₁ a₂, (sub a₁ a₂).maxSurplusRec = v - c₁ := by
    intro a₁ a₂
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨b₁, b₂⟩ => ?_
      change maxSurplus (bilateralLeaf v ε d a₁ a₂ (b₁ && b₂)) - _ - _ ≤ _
      rw [bilateralLeaf_maxSurplus v ε d hv hε.le hd]
      cases b₁ <;> cases b₂ <;> simp <;> linarith
    · have hle : (StageGame.leaf (finAct (Bool × Bool)) (finAct (Bool × Bool))
            (bilateralLeaf v ε d a₁ a₂ (true && true))).maxSurplusRec -
            (if true then c₁ / 2 else 0) - (if true then c₁ / 2 else 0) ≤
          (sub a₁ a₂).maxSurplusRec :=
        le_finMax
          (fun s : Bool × Bool =>
            (StageGame.leaf (finAct (Bool × Bool)) (finAct (Bool × Bool))
              (bilateralLeaf v ε d a₁ a₂ (s.1 && s.2))).maxSurplusRec -
              (if s.1 then c₁ / 2 else 0) - (if s.2 then c₁ / 2 else 0)) (true, true)
      have hval : (StageGame.leaf (finAct (Bool × Bool)) (finAct (Bool × Bool))
          (bilateralLeaf v ε d a₁ a₂ (true && true))).maxSurplusRec -
          (if true then c₁ / 2 else 0) - (if true then c₁ / 2 else 0) = v - c₁ := by
        change maxSurplus (bilateralLeaf v ε d a₁ a₂ true) - c₁ / 2 - c₁ / 2 = v - c₁
        rw [bilateralLeaf_maxSurplus v ε d hv hε.le hd]
        simp; ring
      linarith
  have hM_root : (bilateralArmingTree v ε d c₀ c₁).maxSurplusRec = v - c₁ := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨a₁, a₂⟩ => ?_
      change (sub a₁ a₂).maxSurplusRec - _ - _ ≤ _
      rw [hM_sub a₁ a₂]
      cases a₁ <;> cases a₂ <;> simp <;> linarith
    · have hle := le_finMax
        (fun s : Bool × Bool => (sub s.1 s.2).maxSurplusRec -
          (if s.1 then c₀ else 0) - (if s.2 then c₀ else 0)) (false, false)
      rw [hM_sub false false] at hle
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hle
      exact hle
  have hgo1_sub : ∀ a₁ a₂, (subP a₁ a₂).goAlone₁ iesdsFixFamily = 0 := by
    intro a₁ a₂
    dsimp only [subP]
    rw [StagePlan.goAlone₁_step, finMax_bool, StagePlan.goAlone₁_leaf, StagePlan.goAlone₁_leaf]
    simp only [Bool.and_self, Bool.false_and, ↓reduceIte, Bool.false_eq_true, sub_zero]
    rw [iesdsFixFamily_floor_val₁, iesdsFixFamily_floor_val₁,
      (bilateralLeaf_iesdsFix v ε d hv hε a₁ a₂ true).1,
      (bilateralLeaf_iesdsFix v ε d hv hε a₁ a₂ false).1]
    exact max_eq_right (by linarith)
  have hgo2_sub : ∀ a₁ a₂, (subP a₁ a₂).goAlone₂ iesdsFixFamily = 0 := by
    intro a₁ a₂
    dsimp only [subP]
    rw [StagePlan.goAlone₂_step, finMax_bool, StagePlan.goAlone₂_leaf, StagePlan.goAlone₂_leaf]
    simp only [Bool.and_self, Bool.and_false, ↓reduceIte, Bool.false_eq_true, sub_zero]
    rw [iesdsFixFamily_floor_val₂, iesdsFixFamily_floor_val₂,
      (bilateralLeaf_iesdsFix v ε d hv hε a₁ a₂ true).2,
      (bilateralLeaf_iesdsFix v ε d hv hε a₁ a₂ false).2]
    exact max_eq_right (by linarith)
  have hgo1_root : (bilateralArmingPlan v ε d c₀ c₁).goAlone₁ iesdsFixFamily = 0 := by
    unfold bilateralArmingPlan bilateralArmingTree
    rw [StagePlan.goAlone₁_step, finMax_bool]
    have ht : (subP true false).goAlone₁ iesdsFixFamily = 0 := hgo1_sub true false
    have hf : (subP false false).goAlone₁ iesdsFixFamily = 0 := hgo1_sub false false
    dsimp only [subP, sub] at ht hf
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
    rw [ht, hf]
    exact max_eq_right (by linarith)
  have hgo2_root : (bilateralArmingPlan v ε d c₀ c₁).goAlone₂ iesdsFixFamily = 0 := by
    unfold bilateralArmingPlan bilateralArmingTree
    rw [StagePlan.goAlone₂_step, finMax_bool]
    have ht : (subP false true).goAlone₂ iesdsFixFamily = 0 := hgo2_sub false true
    have hf : (subP false false).goAlone₂ iesdsFixFamily = 0 := hgo2_sub false false
    dsimp only [subP, sub] at ht hf
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
    rw [ht, hf]
    exact max_eq_right (by linarith)
  have hEff : (bilateralArmingPlan v ε d c₀ c₁).IsEfficientEverywhere := by
    refine ⟨?_, fun a₁ a₂ => ⟨?_, fun _ _ => trivial⟩⟩
    · change (sub false false).maxSurplusRec - 0 - 0 =
        (bilateralArmingTree v ε d c₀ c₁).maxSurplusRec
      rw [hM_sub false false, hM_root]; ring
    · change maxSurplus (bilateralLeaf v ε d a₁ a₂ (true && true)) - c₁ / 2 - c₁ / 2 =
        (sub a₁ a₂).maxSurplusRec
      rw [Bool.and_self, bilateralLeaf_maxSurplus v ε d hv hε.le hd, hM_sub a₁ a₂]
      simp; ring
  have hSlack : (bilateralArmingPlan v ε d c₀ c₁).HasStrictSlack iesdsFixFamily := by
    refine ⟨?_, fun a₁ a₂ => ⟨?_, fun _ _ => trivial⟩⟩
    · change (bilateralArmingPlan v ε d c₀ c₁).goAlone₁ iesdsFixFamily +
        (bilateralArmingPlan v ε d c₀ c₁).goAlone₂ iesdsFixFamily <
        (bilateralArmingTree v ε d c₀ c₁).maxSurplusRec
      rw [hgo1_root, hgo2_root, hM_root]; linarith
    · change (subP a₁ a₂).goAlone₁ iesdsFixFamily + (subP a₁ a₂).goAlone₂ iesdsFixFamily <
        (sub a₁ a₂).maxSurplusRec
      rw [hgo1_sub a₁ a₂, hgo2_sub a₁ a₂, hM_sub a₁ a₂]; linarith
  have hspec := carriedRule2_spec iesdsFixFamily (bilateralArmingPlan v ε d c₀ c₁)
    ((v - c₁) / 2, (v - c₁) / 2) hEff hSlack (by rw [hM_root]; ring)
    ⟨by
      change (bilateralArmingPlan v ε d c₀ c₁).goAlone₁ iesdsFixFamily < (v - c₁) / 2
      rw [hgo1_root]; linarith,
     by
      change (bilateralArmingPlan v ε d c₀ c₁).goAlone₂ iesdsFixFamily < (v - c₁) / 2
      rw [hgo2_root]; linarith⟩
  exact ⟨carriedRule2_rootVal _ _ _, hspec.1, hspec.2.1, hspec.2.2⟩

end BilateralArmament

end Rati.Bargaining
