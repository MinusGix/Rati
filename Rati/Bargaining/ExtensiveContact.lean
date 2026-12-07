/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ContactTime

/-!
# Extensive-Form Contact-Time Invariance: Contingent Plans & Multi-Stage Recursion

This module extends `Rati/Bargaining/ContactTime.lean` from single-stage product actions
`(S₁ × A, S₂ × B)` to **arbitrary-depth extensive-form trees with contingent plans** and
**multi-stage subgame-perfect contact-time invariance**.

## Structure

1. **§1 Multi-Stage Game Trees (`StageGame`) & Contingent-Plan Strategies**:
   * `FinAct`: bundled finite nonempty decidable action type.
   * `StageGame R`: inductive tree of unilateral sunk-cost stages `(S₁, S₂, cost₁, cost₂, cont)`
     terminating in arbitrary finite normal-form leaf games `TwoPlayerGame A.α B.α R` (branches
     need not share action types).
   * `StageGame.Strat₁`, `StageGame.Strat₂`: dependent Sigma–Pi contingent-plan strategy trees,
     with canonical normal-form flattening `StageGame.toNormalForm`.
   * **Bellman dynamic-programming identities**:
     - `StageGame.maxSurplus_toNormalForm`: `maxSurplus T.toNormalForm = T.maxSurplusRec`.
     - `StageGame.security₁_toNormalForm` / `security₂_toNormalForm`: flattened maximin security
       equals recursive Bellman maximin `T.secRec₁` / `T.secRec₂`.
2. **§2 One-Stage Contingent Plans (`PreContact.fullExt`)**:
   * Explicit closed-loop full game `PreContact.fullExt` over `(S₁ × (S₂ → A), S₂ × (S₁ → B))`.
   * `maxSurplus_fullExt` (`= maxSurplus P.full`), `security₁_fullExt`, `security₂_fullExt`,
     `security₁_fullExt_oneSided` (coinciding with `P.goAlone₁`), and `security₁_full_le_fullExt` /
     `security₂_full_le_fullExt`.
3. **§3 Contingent-Plan Breakdown of ROSE & Flattened vs. Subgame-Recursive `undomFloor`**:
   * `burnThreatPre v d`: 1-sided zero-cost stage where `cont true` splits `2v` and `cont false`
     is `(v, v)` plus a strictly dominated suicidal burn button `(-d, -d)`.
   * **`rose2_not_recursion_consistent_contingent`**: backward substitution gives `(v, v)` while
     `rose2Rule (burnThreatPre v d).fullExt = (v / 2, 3 * v / 2)` — breaking
     `rose2_recursion_consistent` as soon as `|B| ≥ 2`.
   * **`rose2_contingent_not_burn_resistant`**: a strictly dominated suicidal burn button that
     ROSE ignores inside `cont false` becomes a profitable cross-stage conditional threat in
     `fullExt` (`cleanPre v` gives `(v, v)` vs. `burnThreatPre v d` giving `(v / 2, 3 * v / 2)`).
   * **`undomFloor_flattened_vs_subgame`**: in `fullExt`, the off-path burn plan is only weakly
     dominated, so flattened `undomFloor` drops Player 1's security to `0`, whereas
     subgame-recursive `undomFloor` eliminates `(-d, -d)` inside `cont false` and secures `v`.
4. **§4 Multi-Stage Trees, `TreeRule`, & Recursive Floor Emergence**:
   * `FloorFamily R` (`maximinFamily`, `iesdsFamily k`, `undomFamily`), subgame-recursive floors
     `StageGame.floorRec₁/₂`, universal feasibility `StageGame.floorRec_add_le_maxSurplusRec`.
   * `TreeRule T`: history-aware multi-stage rule specifying payoffs at every contact time.
   * `TreeRule.IsParetoEverywhere`, `TreeRule.IsLeafSecure`, `TreeRule.IsWeakSubgameCTI`,
     `TreeRule.IsStrictSubgameCTI`.
   * **`TreeRule.subgameCTI_ge_floorRec`**: leaf floor-security + weak subgame-perfect
     contact-time invariance automatically imply Bellman floor-security at every ancestor node.
   * **`multiStage_destructive_earns_nothing`**: generalizes derived threat-resistance to
     arbitrary-depth destructive subtrees `H` with `H.maxSurplusRec ≤ 0` and cost `c > 0`.
5. **§5 Carried-Target / Minimal-Deterrence Recursion & 2-Stage Cruciatus → Merlin**:
   * `OneSidedTree`: one-sided arbitrary-depth trees with carried-target midpoint recursion
     `carriedRule` — Pareto everywhere, leaf-secure everywhere, non-vindictive off-path, and
     **strictly** contact-time invariant at every node whenever strict interior slack holds
     (`carriedRule_spec`).
   * **2-stage Cruciatus → Merlin (`cruciatusMerlinTree`)**:
     - Maximal punishment (`targetRule`-style crushing Player 1 to `0` off-path) fails strong
       off-path invariance (`maxPunish_cruciatusMerlin_strict_requires_pos`).
     - `carriedRule` under `undomFamily` yields root payoff `((v - c₁) / 2, (v - c₁) / 2)`
       (acquired Cruciatus earns `0`), is Pareto everywhere, `undomFamily`-secure at every leaf,
       and has a **strict** (hence unique) stage equilibrium at Stage 0, on-path Stage 1, and
       off-path Stage 1 (`cruciatusMerlin_carriedRule_spec`).
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Multi-Stage Game Trees (`StageGame`) & Bellman Dynamic Programming -/

section StageGames

/-- A bundled finite, nonempty, decidable action type. Bundling instances avoids carrying
typeclass arguments inside recursive inductive constructors (`StageGame`, `TreeRule`). -/
structure FinAct where
  α : Type
  [fintype : Fintype α]
  [nonempty : Nonempty α]
  [decEq : DecidableEq α]

attribute [instance] FinAct.fintype FinAct.nonempty FinAct.decEq

/-- Convenience constructor for `FinAct`. -/
abbrev finAct (α : Type) [Fintype α] [Nonempty α] [DecidableEq α] : FinAct := ⟨α⟩

/-- An arbitrary-depth two-player extensive-form game with simultaneous unilateral sunk-cost
stages and arbitrary finite normal-form leaf games. -/
inductive StageGame (R : Type u) : Type (max 1 u)
  | leaf (A B : FinAct) (G : TwoPlayerGame A.α B.α R) : StageGame R
  | step (S₁ S₂ : FinAct) (cost₁ : S₁.α → R) (cost₂ : S₂.α → R)
      (cont : S₁.α → S₂.α → StageGame R) : StageGame R

/-- Player 1's closed-loop contingent-plan strategy type on `T`. -/
def StageGame.Strat₁ {R : Type u} : StageGame R → Type
  | .leaf A _ _ => A.α
  | .step S₁ S₂ _ _ cont => (s₁ : S₁.α) × (∀ s₂ : S₂.α, (cont s₁ s₂).Strat₁)

/-- Player 2's closed-loop contingent-plan strategy type on `T`. -/
def StageGame.Strat₂ {R : Type u} : StageGame R → Type
  | .leaf _ B _ => B.α
  | .step S₁ S₂ _ _ cont => (s₂ : S₂.α) × (∀ s₁ : S₁.α, (cont s₁ s₂).Strat₂)

noncomputable instance StageGame.instFintypeStrat₁ {R : Type u} :
    (T : StageGame R) → Fintype T.Strat₁
  | .leaf A _ _ => A.fintype
  | .step S₁ S₂ _ _ cont =>
    letI : ∀ s₁ s₂, Fintype (cont s₁ s₂).Strat₁ := fun s₁ s₂ => instFintypeStrat₁ (cont s₁ s₂)
    inferInstanceAs (Fintype ((s₁ : S₁.α) × (∀ s₂ : S₂.α, (cont s₁ s₂).Strat₁)))

noncomputable instance StageGame.instFintypeStrat₂ {R : Type u} :
    (T : StageGame R) → Fintype T.Strat₂
  | .leaf _ B _ => B.fintype
  | .step S₁ S₂ _ _ cont =>
    letI : ∀ s₁ s₂, Fintype (cont s₁ s₂).Strat₂ := fun s₁ s₂ => instFintypeStrat₂ (cont s₁ s₂)
    inferInstanceAs (Fintype ((s₂ : S₂.α) × (∀ s₁ : S₁.α, (cont s₁ s₂).Strat₂)))

instance StageGame.instNonemptyStrat₁ {R : Type u} :
    (T : StageGame R) → Nonempty T.Strat₁
  | .leaf A _ _ => A.nonempty
  | .step S₁ _ _ _ cont =>
    letI : ∀ s₁ s₂, Nonempty (cont s₁ s₂).Strat₁ := fun s₁ s₂ => instNonemptyStrat₁ (cont s₁ s₂)
    ⟨⟨Classical.arbitrary S₁.α, fun s₂ => Classical.arbitrary (cont _ s₂).Strat₁⟩⟩

instance StageGame.instNonemptyStrat₂ {R : Type u} :
    (T : StageGame R) → Nonempty T.Strat₂
  | .leaf _ B _ => B.nonempty
  | .step _ S₂ _ _ cont =>
    letI : ∀ s₁ s₂, Nonempty (cont s₁ s₂).Strat₂ := fun s₁ s₂ => instNonemptyStrat₂ (cont s₁ s₂)
    ⟨⟨Classical.arbitrary S₂.α, fun s₁ => Classical.arbitrary (cont s₁ _).Strat₂⟩⟩

/-- Evaluate a pair of contingent-plan strategies on `T`, deducting sunk costs at each stage. -/
def StageGame.eval {R : Type u} [Sub R] :
    (T : StageGame R) → T.Strat₁ → T.Strat₂ → R × R
  | .leaf _ _ G, a, b => (G.u₁ a b, G.u₂ a b)
  | .step _ _ c₁ c₂ cont, ⟨s₁, f₁⟩, ⟨s₂, f₂⟩ =>
    let p := (cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)
    (p.1 - c₁ s₁, p.2 - c₂ s₂)

/-- The canonical normal-form flattening of `T` over closed-loop contingent-plan strategies. -/
def StageGame.toNormalForm {R : Type u} [Sub R] (T : StageGame R) :
    TwoPlayerGame T.Strat₁ T.Strat₂ R where
  u₁ x y := (T.eval x y).1
  u₂ x y := (T.eval x y).2

section Bellman

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Recursive maximum social surplus of `T`. -/
def StageGame.maxSurplusRec : StageGame R → R
  | .leaf _ _ G => maxSurplus G
  | .step S₁ S₂ c₁ c₂ cont =>
    finMax fun s : S₁.α × S₂.α => (cont s.1 s.2).maxSurplusRec - c₁ s.1 - c₂ s.2

/-- Recursive Bellman maximin security level for Player 1. -/
def StageGame.secRec₁ : StageGame R → R
  | .leaf _ _ G => G.security₁
  | .step S₁ S₂ c₁ _ cont =>
    finMax fun s₁ : S₁.α => (finMin fun s₂ : S₂.α => (cont s₁ s₂).secRec₁) - c₁ s₁

/-- Recursive Bellman maximin security level for Player 2. -/
def StageGame.secRec₂ : StageGame R → R
  | .leaf _ _ G => G.security₂
  | .step S₁ S₂ _ c₂ cont =>
    finMax fun s₂ : S₂.α => (finMin fun s₁ : S₁.α => (cont s₁ s₂).secRec₂) - c₂ s₂

/-- **Bellman surplus theorem**: the maximum surplus of the flattened contingent-plan game
equals recursive `maxSurplusRec`. -/
theorem StageGame.maxSurplus_toNormalForm (T : StageGame R) :
    maxSurplus T.toNormalForm = T.maxSurplusRec := by
  induction T with
  | leaf A B G => rfl
  | step S₁ S₂ c₁ c₂ cont ih =>
    apply le_antisymm
    · refine finMax_le_iff.mpr fun p => ?_
      rcases p with ⟨⟨s₁, f₁⟩, ⟨s₂, f₂⟩⟩
      have h1 : (cont s₁ s₂).toNormalForm.u₁ (f₁ s₂) (f₂ s₁) +
          (cont s₁ s₂).toNormalForm.u₂ (f₁ s₂) (f₂ s₁) ≤ (cont s₁ s₂).maxSurplusRec := by
        rw [← ih s₁ s₂]
        exact le_finMax
          (fun q : (cont s₁ s₂).Strat₁ × (cont s₁ s₂).Strat₂ =>
            (cont s₁ s₂).toNormalForm.u₁ q.1 q.2 + (cont s₁ s₂).toNormalForm.u₂ q.1 q.2)
          (f₁ s₂, f₂ s₁)
      have h2 : (cont s₁ s₂).maxSurplusRec - c₁ s₁ - c₂ s₂ ≤
          finMax (fun s : S₁.α × S₂.α => (cont s.1 s.2).maxSurplusRec - c₁ s.1 - c₂ s.2) :=
        le_finMax (fun s : S₁.α × S₂.α => (cont s.1 s.2).maxSurplusRec - c₁ s.1 - c₂ s.2) (s₁, s₂)
      change ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).1 - c₁ s₁ +
        (((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).2 - c₂ s₂) ≤
        finMax (fun s : S₁.α × S₂.α => (cont s.1 s.2).maxSurplusRec - c₁ s.1 - c₂ s.2)
      change ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).1 +
        ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).2 ≤ _ at h1
      linarith
    · refine finMax_le_iff.mpr fun s => ?_
      rcases s with ⟨s₁, s₂⟩
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := finMax_exists
        (fun q : (cont s₁ s₂).Strat₁ × (cont s₁ s₂).Strat₂ =>
          (cont s₁ s₂).toNormalForm.u₁ q.1 q.2 + (cont s₁ s₂).toNormalForm.u₂ q.1 q.2)
      let f₁ : ∀ s₂' : S₂.α, (cont s₁ s₂').Strat₁ :=
        fun s₂' => if h : s₂' = s₂ then h ▸ x₁ else Classical.arbitrary _
      let f₂ : ∀ s₁' : S₁.α, (cont s₁' s₂).Strat₂ :=
        fun s₁' => if h : s₁' = s₁ then h ▸ x₂ else Classical.arbitrary _
      have hle : (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₁ ⟨s₁, f₁⟩ ⟨s₂, f₂⟩ +
          (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₂ ⟨s₁, f₁⟩ ⟨s₂, f₂⟩ ≤
          maxSurplus (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm :=
        le_finMax
          (fun q : (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₁ ×
              (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₂ =>
            (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₁ q.1 q.2 +
            (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₂ q.1 q.2)
          (⟨s₁, f₁⟩, ⟨s₂, f₂⟩)
      have heval : (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₁ ⟨s₁, f₁⟩ ⟨s₂, f₂⟩ +
          (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₂ ⟨s₁, f₁⟩ ⟨s₂, f₂⟩ =
          (cont s₁ s₂).maxSurplusRec - c₁ s₁ - c₂ s₂ := by
        rw [← ih s₁ s₂]
        have hx' : maxSurplus (cont s₁ s₂).toNormalForm =
            ((cont s₁ s₂).eval x₁ x₂).1 + ((cont s₁ s₂).eval x₁ x₂).2 := hx
        rw [hx']
        change ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).1 - c₁ s₁ +
          (((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).2 - c₂ s₂) = _
        have hf₁ : f₁ s₂ = x₁ := by simp [f₁]
        have hf₂ : f₂ s₁ = x₂ := by simp [f₂]
        rw [hf₁, hf₂]
        ring
      change (cont s₁ s₂).maxSurplusRec - c₁ s₁ - c₂ s₂ ≤ _
      linarith

/-- **Bellman maximin theorem (Player 1)**: Player 1's pure maximin security on the flattened
contingent-plan game equals recursive Bellman maximin `T.secRec₁`. -/
theorem StageGame.security₁_toNormalForm (T : StageGame R) :
    T.toNormalForm.security₁ = T.secRec₁ := by
  induction T with
  | leaf A B G => rfl
  | step S₁ S₂ c₁ c₂ cont ih =>
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨s₁, f₁⟩ => ?_
      obtain ⟨s₂, hs₂⟩ := finMin_exists (fun s₂' : S₂.α => (cont s₁ s₂').secRec₁)
      obtain ⟨y₀, hy₀⟩ := finMin_exists
        (fun y : (cont s₁ s₂).Strat₂ => (cont s₁ s₂).toNormalForm.u₁ (f₁ s₂) y)
      let f₂ : ∀ s₁' : S₁.α, (cont s₁' s₂).Strat₂ :=
        fun s₁' => if h : s₁' = s₁ then h ▸ y₀ else Classical.arbitrary _
      have h1 : finMin (fun y : (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₂ =>
          (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₁ ⟨s₁, f₁⟩ y) ≤
          ((cont s₁ s₂).eval (f₁ s₂) y₀).1 - c₁ s₁ := by
        have h := finMin_le (fun y : (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₂ =>
          (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₁ ⟨s₁, f₁⟩ y) ⟨s₂, f₂⟩
        have hf₂ : f₂ s₁ = y₀ := by simp [f₂]
        simpa [StageGame.toNormalForm, StageGame.eval, hf₂] using h
      have h2 : ((cont s₁ s₂).eval (f₁ s₂) y₀).1 ≤ (cont s₁ s₂).secRec₁ := by
        rw [← ih s₁ s₂]
        change (cont s₁ s₂).toNormalForm.u₁ (f₁ s₂) y₀ ≤ _
        rw [← hy₀]
        exact le_finMax (fun x => finMin fun y => (cont s₁ s₂).toNormalForm.u₁ x y) (f₁ s₂)
      have h3 : (finMin fun s₂' : S₂.α => (cont s₁ s₂').secRec₁) - c₁ s₁ ≤
          (StageGame.step S₁ S₂ c₁ c₂ cont).secRec₁ :=
        le_finMax (fun s₁' : S₁.α => (finMin fun s₂' : S₂.α => (cont s₁' s₂').secRec₁) - c₁ s₁') s₁
      rw [hs₂] at h3
      linarith
    · refine finMax_le_iff.mpr fun s₁ => ?_
      have hex : ∀ s₂ : S₂.α, ∃ x : (cont s₁ s₂).Strat₁,
          (cont s₁ s₂).secRec₁ = finMin fun y => (cont s₁ s₂).toNormalForm.u₁ x y := by
        intro s₂
        rw [← ih s₁ s₂]
        exact finMax_exists (fun x => finMin fun y => (cont s₁ s₂).toNormalForm.u₁ x y)
      choose f₁ hf₁ using hex
      have hmin : (finMin fun s₂ : S₂.α => (cont s₁ s₂).secRec₁) - c₁ s₁ ≤
          finMin (fun y : (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₂ =>
            (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₁ ⟨s₁, f₁⟩ y) := by
        refine le_finMin_iff.mpr fun ⟨s₂, f₂⟩ => ?_
        have h1 : finMin (fun s₂' : S₂.α => (cont s₁ s₂').secRec₁) ≤ (cont s₁ s₂).secRec₁ :=
          finMin_le (fun s₂' : S₂.α => (cont s₁ s₂').secRec₁) s₂
        have h2 : (cont s₁ s₂).secRec₁ ≤ ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).1 := by
          rw [hf₁ s₂]
          exact finMin_le (fun y => (cont s₁ s₂).toNormalForm.u₁ (f₁ s₂) y) (f₂ s₁)
        change _ ≤ ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).1 - c₁ s₁
        linarith
      exact le_trans hmin (le_finMax (fun x => finMin fun y =>
        (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₁ x y) ⟨s₁, f₁⟩)

/-- **Bellman maximin theorem (Player 2)**. -/
theorem StageGame.security₂_toNormalForm (T : StageGame R) :
    T.toNormalForm.security₂ = T.secRec₂ := by
  induction T with
  | leaf A B G => rfl
  | step S₁ S₂ c₁ c₂ cont ih =>
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨s₂, f₂⟩ => ?_
      obtain ⟨s₁, hs₁⟩ := finMin_exists (fun s₁' : S₁.α => (cont s₁' s₂).secRec₂)
      obtain ⟨x₀, hx₀⟩ := finMin_exists
        (fun x : (cont s₁ s₂).Strat₁ => (cont s₁ s₂).toNormalForm.u₂ x (f₂ s₁))
      let f₁ : ∀ s₂' : S₂.α, (cont s₁ s₂').Strat₁ :=
        fun s₂' => if h : s₂' = s₂ then h ▸ x₀ else Classical.arbitrary _
      have h1 : finMin (fun x : (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₁ =>
          (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₂ x ⟨s₂, f₂⟩) ≤
          ((cont s₁ s₂).eval x₀ (f₂ s₁)).2 - c₂ s₂ := by
        have h := finMin_le (fun x : (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₁ =>
          (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₂ x ⟨s₂, f₂⟩) ⟨s₁, f₁⟩
        have hf₁ : f₁ s₂ = x₀ := by simp [f₁]
        simpa [StageGame.toNormalForm, StageGame.eval, hf₁] using h
      have h2 : ((cont s₁ s₂).eval x₀ (f₂ s₁)).2 ≤ (cont s₁ s₂).secRec₂ := by
        rw [← ih s₁ s₂]
        change (cont s₁ s₂).toNormalForm.u₂ x₀ (f₂ s₁) ≤ _
        rw [← hx₀]
        exact le_finMax (fun y => finMin fun x => (cont s₁ s₂).toNormalForm.u₂ x y) (f₂ s₁)
      have h3 : (finMin fun s₁' : S₁.α => (cont s₁' s₂).secRec₂) - c₂ s₂ ≤
          (StageGame.step S₁ S₂ c₁ c₂ cont).secRec₂ :=
        le_finMax (fun s₂' : S₂.α => (finMin fun s₁' : S₁.α => (cont s₁' s₂').secRec₂) - c₂ s₂') s₂
      rw [hs₁] at h3
      linarith
    · refine finMax_le_iff.mpr fun s₂ => ?_
      have hex : ∀ s₁ : S₁.α, ∃ y : (cont s₁ s₂).Strat₂,
          (cont s₁ s₂).secRec₂ = finMin fun x => (cont s₁ s₂).toNormalForm.u₂ x y := by
        intro s₁
        rw [← ih s₁ s₂]
        exact finMax_exists (fun y => finMin fun x => (cont s₁ s₂).toNormalForm.u₂ x y)
      choose f₂ hf₂ using hex
      have hmin : (finMin fun s₁ : S₁.α => (cont s₁ s₂).secRec₂) - c₂ s₂ ≤
          finMin (fun x : (StageGame.step S₁ S₂ c₁ c₂ cont).Strat₁ =>
            (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₂ x ⟨s₂, f₂⟩) := by
        refine le_finMin_iff.mpr fun ⟨s₁, f₁⟩ => ?_
        have h1 : finMin (fun s₁' : S₁.α => (cont s₁' s₂).secRec₂) ≤ (cont s₁ s₂).secRec₂ :=
          finMin_le (fun s₁' : S₁.α => (cont s₁' s₂).secRec₂) s₁
        have h2 : (cont s₁ s₂).secRec₂ ≤ ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).2 := by
          rw [hf₂ s₁]
          exact finMin_le (fun x => (cont s₁ s₂).toNormalForm.u₂ x (f₂ s₁)) (f₁ s₂)
        change _ ≤ ((cont s₁ s₂).eval (f₁ s₂) (f₂ s₁)).2 - c₂ s₂
        linarith
      exact le_trans hmin (le_finMax (fun y => finMin fun x =>
        (StageGame.step S₁ S₂ c₁ c₂ cont).toNormalForm.u₂ x y) ⟨s₂, f₂⟩)

end Bellman

end StageGames

/-! ### §2 One-Stage Contingent Plans (`PreContact.fullExt`) -/

section ContingentPreContact

variable {S₁ S₂ A B R : Type*}

/-- The closed-loop (contingent-plan) full game of a `PreContact` stage: each player picks
their stage-0 action *and* a continuation action conditioned on the opponent's stage-0 action. -/
def PreContact.fullExt [Sub R] (P : PreContact S₁ S₂ A B R) :
    TwoPlayerGame (S₁ × (S₂ → A)) (S₂ × (S₁ → B)) R where
  u₁ x y := (P.cont x.1 y.1).u₁ (x.2 y.1) (y.2 x.1) - P.cost₁ x.1
  u₂ x y := (P.cont x.1 y.1).u₂ (x.2 y.1) (y.2 x.1) - P.cost₂ y.1

variable [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]
variable [DecidableEq S₁] [DecidableEq S₂]
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
/-- Contingent plans do not change the maximum total surplus. -/
theorem PreContact.maxSurplus_fullExt (P : PreContact S₁ S₂ A B R) :
    maxSurplus P.fullExt = maxSurplus P.full := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun p => ?_
    exact le_finMax (fun q : (S₁ × A) × (S₂ × B) => P.full.u₁ q.1 q.2 + P.full.u₂ q.1 q.2)
      ((p.1.1, p.1.2 p.2.1), (p.2.1, p.2.2 p.1.1))
  · refine finMax_le_iff.mpr fun q => ?_
    exact le_finMax
      (fun p : (S₁ × (S₂ → A)) × (S₂ × (S₁ → B)) => P.fullExt.u₁ p.1 p.2 + P.fullExt.u₂ p.1 p.2)
      ((q.1.1, fun _ => q.1.2), (q.2.1, fun _ => q.2.2))

/-- Bellman formula for Player 1's security on `P.fullExt`. -/
theorem PreContact.security₁_fullExt (P : PreContact S₁ S₂ A B R) :
    P.fullExt.security₁ =
      finMax fun s₁ => (finMin fun s₂ => (P.cont s₁ s₂).security₁) - P.cost₁ s₁ := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ⟨s₁, f₁⟩ => ?_
    obtain ⟨s₂, hs₂⟩ := finMin_exists (fun s₂' => (P.cont s₁ s₂').security₁)
    obtain ⟨b₀, hb₀⟩ := finMin_exists (fun b => (P.cont s₁ s₂).u₁ (f₁ s₂) b)
    have h1 : finMin (fun y : S₂ × (S₁ → B) => P.fullExt.u₁ (s₁, f₁) y) ≤
        (P.cont s₁ s₂).u₁ (f₁ s₂) b₀ - P.cost₁ s₁ :=
      finMin_le (fun y : S₂ × (S₁ → B) => P.fullExt.u₁ (s₁, f₁) y) (s₂, fun _ => b₀)
    have h2 : (P.cont s₁ s₂).u₁ (f₁ s₂) b₀ ≤ (P.cont s₁ s₂).security₁ := by
      rw [← hb₀]
      exact le_finMax (fun a => finMin fun b => (P.cont s₁ s₂).u₁ a b) (f₁ s₂)
    have h3 : (finMin fun s₂' => (P.cont s₁ s₂').security₁) - P.cost₁ s₁ ≤
        finMax fun s₁' => (finMin fun s₂' => (P.cont s₁' s₂').security₁) - P.cost₁ s₁' :=
      le_finMax (fun s₁' => (finMin fun s₂' => (P.cont s₁' s₂').security₁) - P.cost₁ s₁') s₁
    rw [hs₂] at h3
    linarith
  · refine finMax_le_iff.mpr fun s₁ => ?_
    have hex : ∀ s₂, ∃ a, (P.cont s₁ s₂).security₁ = finMin fun b => (P.cont s₁ s₂).u₁ a b :=
      fun s₂ => finMax_exists (fun a => finMin fun b => (P.cont s₁ s₂).u₁ a b)
    choose f₁ hf₁ using hex
    have hmin : (finMin fun s₂ => (P.cont s₁ s₂).security₁) - P.cost₁ s₁ ≤
        finMin fun y : S₂ × (S₁ → B) => P.fullExt.u₁ (s₁, f₁) y := by
      refine le_finMin_iff.mpr fun ⟨s₂, f₂⟩ => ?_
      have h1 : finMin (fun s₂' => (P.cont s₁ s₂').security₁) ≤ (P.cont s₁ s₂).security₁ :=
        finMin_le (fun s₂' => (P.cont s₁ s₂').security₁) s₂
      have h2 : (P.cont s₁ s₂).security₁ ≤ (P.cont s₁ s₂).u₁ (f₁ s₂) (f₂ s₁) := by
        rw [hf₁ s₂]
        exact finMin_le (fun b => (P.cont s₁ s₂).u₁ (f₁ s₂) b) (f₂ s₁)
      change _ ≤ (P.cont s₁ s₂).u₁ (f₁ s₂) (f₂ s₁) - P.cost₁ s₁
      linarith
    exact le_trans hmin (le_finMax (fun x => finMin fun y => P.fullExt.u₁ x y) (s₁, f₁))

/-- Bellman formula for Player 2's security on `P.fullExt`. -/
theorem PreContact.security₂_fullExt (P : PreContact S₁ S₂ A B R) :
    P.fullExt.security₂ =
      finMax fun s₂ => (finMin fun s₁ => (P.cont s₁ s₂).security₂) - P.cost₂ s₂ := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ⟨s₂, f₂⟩ => ?_
    obtain ⟨s₁, hs₁⟩ := finMin_exists (fun s₁' => (P.cont s₁' s₂).security₂)
    obtain ⟨a₀, ha₀⟩ := finMin_exists (fun a => (P.cont s₁ s₂).u₂ a (f₂ s₁))
    have h1 : finMin (fun x : S₁ × (S₂ → A) => P.fullExt.u₂ x (s₂, f₂)) ≤
        (P.cont s₁ s₂).u₂ a₀ (f₂ s₁) - P.cost₂ s₂ :=
      finMin_le (fun x : S₁ × (S₂ → A) => P.fullExt.u₂ x (s₂, f₂)) (s₁, fun _ => a₀)
    have h2 : (P.cont s₁ s₂).u₂ a₀ (f₂ s₁) ≤ (P.cont s₁ s₂).security₂ := by
      rw [← ha₀]
      exact le_finMax (fun b => finMin fun a => (P.cont s₁ s₂).u₂ a b) (f₂ s₁)
    have h3 : (finMin fun s₁' => (P.cont s₁' s₂).security₂) - P.cost₂ s₂ ≤
        finMax fun s₂' => (finMin fun s₁' => (P.cont s₁' s₂').security₂) - P.cost₂ s₂' :=
      le_finMax (fun s₂' => (finMin fun s₁' => (P.cont s₁' s₂').security₂) - P.cost₂ s₂') s₂
    rw [hs₁] at h3
    linarith
  · refine finMax_le_iff.mpr fun s₂ => ?_
    have hex : ∀ s₁, ∃ b, (P.cont s₁ s₂).security₂ = finMin fun a => (P.cont s₁ s₂).u₂ a b :=
      fun s₁ => finMax_exists (fun b => finMin fun a => (P.cont s₁ s₂).u₂ a b)
    choose f₂ hf₂ using hex
    have hmin : (finMin fun s₁ => (P.cont s₁ s₂).security₂) - P.cost₂ s₂ ≤
        finMin fun x : S₁ × (S₂ → A) => P.fullExt.u₂ x (s₂, f₂) := by
      refine le_finMin_iff.mpr fun ⟨s₁, f₁⟩ => ?_
      have h1 : finMin (fun s₁' => (P.cont s₁' s₂).security₂) ≤ (P.cont s₁ s₂).security₂ :=
        finMin_le (fun s₁' => (P.cont s₁' s₂).security₂) s₁
      have h2 : (P.cont s₁ s₂).security₂ ≤ (P.cont s₁ s₂).u₂ (f₁ s₂) (f₂ s₁) := by
        rw [hf₂ s₁]
        exact finMin_le (fun a => (P.cont s₁ s₂).u₂ a (f₂ s₁)) (f₁ s₂)
      change _ ≤ (P.cont s₁ s₂).u₂ (f₁ s₂) (f₂ s₁) - P.cost₂ s₂
      linarith
    exact le_trans hmin (le_finMax (fun y => finMin fun x => P.fullExt.u₂ x y) (s₂, f₂))

/-- For a one-sided pre-contact stage, Player 1's contingent-plan security on `P.fullExt`
coincides identically with `P.goAlone₁`. -/
theorem PreContact.security₁_fullExt_oneSided [Subsingleton S₂] (P : PreContact S₁ S₂ A B R)
    (t₂ : S₂) : P.fullExt.security₁ = P.goAlone₁ t₂ := by
  rw [P.security₁_fullExt]
  unfold PreContact.goAlone₁
  congr 1
  funext s₁
  rw [finMin_of_subsingleton _ t₂]

omit [IsStrictOrderedRing R] in
/-- Contingent plans never lower Player 1's security compared to product actions. -/
theorem PreContact.security₁_full_le_fullExt (P : PreContact S₁ S₂ A B R) :
    P.full.security₁ ≤ P.fullExt.security₁ := by
  refine finMax_le_iff.mpr fun ⟨s₁, a⟩ => ?_
  have h : finMin (fun y : S₂ × B => P.full.u₁ (s₁, a) y) ≤
      finMin (fun y : S₂ × (S₁ → B) => P.fullExt.u₁ (s₁, fun _ => a) y) :=
    le_finMin_iff.mpr fun ⟨s₂, f₂⟩ =>
      finMin_le (fun y : S₂ × B => P.full.u₁ (s₁, a) y) (s₂, f₂ s₁)
  exact le_trans h (le_finMax (fun x => finMin fun y => P.fullExt.u₁ x y) (s₁, fun _ => a))

omit [IsStrictOrderedRing R] in
/-- Contingent plans never lower Player 2's security compared to product actions. -/
theorem PreContact.security₂_full_le_fullExt (P : PreContact S₁ S₂ A B R) :
    P.full.security₂ ≤ P.fullExt.security₂ := by
  refine finMax_le_iff.mpr fun ⟨s₂, b⟩ => ?_
  have h : finMin (fun x : S₁ × A => P.full.u₂ x (s₂, b)) ≤
      finMin (fun x : S₁ × (S₂ → A) => P.fullExt.u₂ x (s₂, fun _ => b)) :=
    le_finMin_iff.mpr fun ⟨s₁, f₁⟩ =>
      finMin_le (fun x : S₁ × A => P.full.u₂ x (s₂, b)) (s₁, f₁ s₂)
  exact le_trans h (le_finMax (fun y => finMin fun x => P.fullExt.u₂ x y) (s₂, fun _ => b))

end ContingentPreContact

/-! ### §3 Contingent-Plan Breakdown of ROSE & Flattened vs. Subgame `undomFloor` -/

section ContingentCounterexample

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Continuation after `true`: Player 2 chooses between `(0, 2v)` and `(2v, 0)`. -/
def splitCont (v : R) : TwoPlayerGame Unit Bool R where
  u₁ _ b := if b then 0 else 2 * v
  u₂ _ b := if b then 2 * v else 0

/-- Continuation after `false` without a burn button: constant `(v, v)`. -/
def safeCont (v : R) : TwoPlayerGame Unit Bool R where
  u₁ _ _ := v
  u₂ _ _ := v

/-- Continuation after `false` with a strictly dominated suicidal burn button `(-d, -d)`. -/
def burnCont (v d : R) : TwoPlayerGame Unit Bool R where
  u₁ _ b := if b then v else -d
  u₂ _ b := if b then v else -d

/-- Clean 1-sided zero-cost stage (`S₁ = Bool, S₂ = Unit, A = Unit, B = Bool`). -/
def cleanPre (v : R) : PreContact Bool Unit Unit Bool R where
  cont s _ := if s then splitCont v else safeCont v
  cost₁ _ := 0
  cost₂ _ := 0

/-- Same stage with a strictly dominated suicidal burn button `(-d, -d)` added in `cont false`. -/
def burnThreatPre (v d : R) : PreContact Bool Unit Unit Bool R where
  cont s _ := if s then splitCont v else burnCont v d
  cost₁ _ := 0
  cost₂ _ := 0

omit [Field R] [IsStrictOrderedRing R] in
private theorem finMax_boolFun (f : (Bool → Bool) → R) :
    finMax f = max (max (f fun _ => true) (f fun _ => false))
      (max (f fun b => b) (f fun b => !b)) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun g => ?_
    cases h1 : g true <;> cases h2 : g false
    · have hg : g = (fun _ => false) := by funext b; cases b <;> assumption
      rw [hg]; exact le_max_of_le_left (le_max_right _ _)
    · have hg : g = (fun b => !b) := by funext b; cases b <;> assumption
      rw [hg]; exact le_max_of_le_right (le_max_right _ _)
    · have hg : g = (fun b => b) := by funext b; cases b <;> assumption
      rw [hg]; exact le_max_of_le_right (le_max_left _ _)
    · have hg : g = (fun _ => true) := by funext b; cases b <;> assumption
      rw [hg]; exact le_max_of_le_left (le_max_left _ _)
  · exact max_le (max_le (le_finMax f _) (le_finMax f _))
      (max_le (le_finMax f _) (le_finMax f _))

private theorem rose2_passive₁ {B : Type*} [Fintype B] [Nonempty B]
    (G : TwoPlayerGame Unit B R) :
    rose2₁ G = finMax (fun b => G.u₁ () b + G.u₂ () b) - finMax (fun b => G.u₂ () b) ∧
    rose2₂ G = finMax (fun b => G.u₂ () b) := by
  have hI₁ : initROSE₁ G =
      finMax (fun b => G.u₁ () b + G.u₂ () b) - finMax (fun b => G.u₂ () b) := by
    unfold initROSE₁
    rw [finMax_of_subsingleton _ ()]
    rfl
  have hI₂ : initROSE₂ G = finMax (fun b => G.u₂ () b) := by
    unfold initROSE₂
    congr 1; funext b
    unfold extractSurp₂
    rw [finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
    ring
  have hM : maxSurplus G = finMax (fun b => G.u₁ () b + G.u₂ () b) := by
    unfold maxSurplus
    rw [finMax_curry (fun a b => G.u₁ a b + G.u₂ a b), finMax_of_subsingleton _ ()]
  constructor
  · unfold rose2₁ yieldROSE₁; rw [hI₁, hI₂, hM]; ring
  · unfold rose2₂ yieldROSE₂; rw [hI₁, hI₂, hM]; ring

theorem rose2Rule_splitCont (v : R) (hv : 0 ≤ v) : rose2Rule (splitCont v) = (0, 2 * v) := by
  obtain ⟨h1, h2⟩ := rose2_passive₁ (splitCont v)
  have m1 : finMax (fun b => (splitCont v).u₂ () b) = 2 * v := by
    rw [finMax_bool]; simp [splitCont]; linarith
  have m2 : finMax (fun b => (splitCont v).u₁ () b + (splitCont v).u₂ () b) = 2 * v := by
    rw [finMax_bool]; simp [splitCont]
  refine Prod.ext ?_ ?_
  · change rose2₁ _ = 0; rw [h1, m1, m2]; ring
  · change rose2₂ _ = 2 * v; rw [h2, m1]

theorem rose2Rule_burnCont (v d : R) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    rose2Rule (burnCont v d) = (v, v) := by
  obtain ⟨h1, h2⟩ := rose2_passive₁ (burnCont v d)
  have m1 : finMax (fun b => (burnCont v d).u₂ () b) = v := by
    rw [finMax_bool]; simp [burnCont]; linarith
  have m2 : finMax (fun b => (burnCont v d).u₁ () b + (burnCont v d).u₂ () b) = 2 * v := by
    rw [finMax_bool]
    have hle : -d + -d ≤ v + v := by linarith
    simp [burnCont, max_eq_left hle]; ring
  refine Prod.ext ?_ ?_
  · change rose2₁ _ = v; rw [h1, m1, m2]; ring
  · change rose2₂ _ = v; rw [h2, m1]

/-- Backward substitution of ROSE on `burnThreatPre v d` ignores the suicidal burn button
inside `cont false` and evaluates to `(v, v)`. -/
theorem rose2_burnThreatPre_reduced (v d : R) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    rose2Rule ((burnThreatPre v d).reduced (historyBlind rose2Rule)) = (v, v) := by
  obtain ⟨h1, h2⟩ :=
    rose2_passive ((burnThreatPre v d).reduced (historyBlind rose2Rule)) ()
  have hs : rose2Rule (splitCont v) = (0, 2 * v) := rose2Rule_splitCont v hv
  have hb : rose2Rule (burnCont v d) = (v, v) := rose2Rule_burnCont v d hv hd
  have m1 : finMax (fun s =>
      ((burnThreatPre v d).reduced (historyBlind rose2Rule)).u₁ s ()) = v := by
    rw [finMax_bool]
    simp [PreContact.reduced, PreContact.net₁, historyBlind, burnThreatPre, hs, hb, hv]
  have m2 : finMax (fun s => ((burnThreatPre v d).reduced (historyBlind rose2Rule)).u₁ s () +
      ((burnThreatPre v d).reduced (historyBlind rose2Rule)).u₂ s ()) = 2 * v := by
    rw [finMax_bool]
    have heq : v + v = 2 * v := by ring
    simp [PreContact.reduced, PreContact.net₁, PreContact.net₂, historyBlind, burnThreatPre,
      hs, hb, heq]
  refine Prod.ext ?_ ?_
  · change rose2₁ _ = v; rw [h1, m1]
  · change rose2₂ _ = v; rw [h2, m1, m2]; ring

/-- On the full contingent-plan game `burnThreatPre.fullExt`, Player 2 leverages the off-path
suicidal burn button `(-d, -d)` via the contingent plan `f_threat := fun s => s`, raising
`initROSE₂` from `v` to `2v` and shifting ROSE from `(v, v)` to `(v / 2, 3 * v / 2)`. -/
theorem rose2_burnThreatPre_fullExt (v d : R) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    rose2Rule (burnThreatPre v d).fullExt = (v / 2, 3 * v / 2) := by
  let G := (burnThreatPre v d).fullExt
  have hM : maxSurplus G = 2 * v := by
    rw [PreContact.maxSurplus_fullExt, PreContact.maxSurplus_full,
      finMax_curry (fun s₁ s₂ => maxSurplus ((burnThreatPre v d).cont s₁ s₂) -
        (burnThreatPre v d).cost₁ s₁ - (burnThreatPre v d).cost₂ s₂),
      finMax_bool, finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
    have ms1 : maxSurplus (splitCont v) = 2 * v := by
      unfold maxSurplus
      rw [finMax_curry (fun a b => (splitCont v).u₁ a b + (splitCont v).u₂ a b),
        finMax_of_subsingleton _ (), finMax_bool]
      simp [splitCont]
    have ms2 : maxSurplus (burnCont v d) = 2 * v := by
      unfold maxSurplus
      rw [finMax_curry (fun a b => (burnCont v d).u₁ a b + (burnCont v d).u₂ a b),
        finMax_of_subsingleton _ (), finMax_bool]
      have hle : -d + -d ≤ v + v := by linarith
      simp [burnCont, max_eq_left hle]; ring
    simp [burnThreatPre, ms1, ms2]
  have hI₁ : initROSE₁ G = v := by
    unfold initROSE₁
    rw [finMax_curry (fun s₁ f₁ => extractSurp₁ G (s₁, f₁)), finMax_bool,
      finMax_of_subsingleton _ (fun _ => ()), finMax_of_subsingleton _ (fun _ => ())]
    have eT : extractSurp₁ G (true, fun _ => ()) = 0 := by
      unfold extractSurp₁
      rw [finMax_curry (fun u f =>
            G.u₁ (true, fun _ => ()) (u, f) + G.u₂ (true, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun,
        finMax_curry (fun u f => G.u₂ (true, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun]
      have h2v : (0 : R) ≤ 2 * v := by linarith
      simp [G, PreContact.fullExt, burnThreatPre, splitCont, max_eq_left h2v]
    have eF : extractSurp₁ G (false, fun _ => ()) = v := by
      unfold extractSurp₁
      rw [finMax_curry (fun u f =>
            G.u₁ (false, fun _ => ()) (u, f) + G.u₂ (false, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun,
        finMax_curry (fun u f => G.u₂ (false, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun]
      have h1 : -d + -d ≤ v + v := by linarith
      have h2 : -d ≤ v := by linarith
      simp [G, PreContact.fullExt, burnThreatPre, burnCont,
        max_eq_left h1, max_eq_right h1, max_eq_left h2, max_eq_right h2]
    rw [eT, eF, max_eq_right hv]
  have hI₂ : initROSE₂ G = 2 * v := by
    unfold initROSE₂
    rw [finMax_curry (fun u f => extractSurp₂ G (u, f)), finMax_of_subsingleton _ (),
      finMax_boolFun]
    have calc_ext : ∀ g : Bool → Bool,
        extractSurp₂ G ((), g) =
          max ((if g true then 0 else 2 * v) + (if g true then 2 * v else 0))
              ((if g false then v else -d) + (if g false then v else -d)) -
          max (if g true then 0 else 2 * v) (if g false then v else -d) := by
      intro g
      unfold extractSurp₂
      rw [finMax_curry (fun s f => G.u₁ (s, f) ((), g) + G.u₂ (s, f) ((), g)),
        finMax_bool, finMax_of_subsingleton _ (fun _ => ()), finMax_of_subsingleton _ (fun _ => ()),
        finMax_curry (fun s f => G.u₁ (s, f) ((), g)),
        finMax_bool, finMax_of_subsingleton _ (fun _ => ()), finMax_of_subsingleton _ (fun _ => ())]
      simp [G, PreContact.fullExt, burnThreatPre, splitCont, burnCont]
    rw [calc_ext, calc_ext, calc_ext, calc_ext]
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    have h2 : -d ≤ 0 := by linarith
    have h3 : -d ≤ 2 * v := by linarith
    have h4 : v ≤ 2 * v := by linarith
    have h5 : -d + -d ≤ 2 * v := by linarith
    have h6 : v + v = 2 * v := by ring
    simp only [zero_add, add_zero, h6, max_self, max_eq_right hv, max_eq_left h2,
      max_eq_left h3, max_eq_left h4, max_eq_left h5]
    have eq1 : (2 * v - v : R) = v := by ring
    have eq2 : (2 * v - 2 * v : R) = 0 := by ring
    have eq3 : (2 * v - 0 : R) = 2 * v := by ring
    rw [eq1, eq2, eq3, max_eq_left hv, max_eq_left (by linarith : (0 : R) ≤ 2 * v),
      max_eq_right h4]
  refine Prod.ext ?_ ?_
  · change rose2₁ G = v / 2
    unfold rose2₁ yieldROSE₁; rw [hI₁, hI₂, hM]; ring
  · change rose2₂ G = 3 * v / 2
    unfold rose2₂ yieldROSE₂; rw [hI₁, hI₂, hM]; ring

/-- Without the burn button (`cleanPre v`), `rose2` on the full contingent-plan game gives
`(v, v)` — proving that adding the strictly dominated burn button `(-d, -d)` strictly helps
Player 2 in `fullExt`. -/
theorem rose2_cleanPre_fullExt (v : R) (hv : 0 ≤ v) :
    rose2Rule (cleanPre v).fullExt = (v, v) := by
  let G := (cleanPre v).fullExt
  have hM : maxSurplus G = 2 * v := by
    rw [PreContact.maxSurplus_fullExt, PreContact.maxSurplus_full,
      finMax_curry (fun s₁ s₂ => maxSurplus ((cleanPre v).cont s₁ s₂) -
        (cleanPre v).cost₁ s₁ - (cleanPre v).cost₂ s₂),
      finMax_bool, finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
    have ms1 : maxSurplus (splitCont v) = 2 * v := by
      unfold maxSurplus
      rw [finMax_curry (fun a b => (splitCont v).u₁ a b + (splitCont v).u₂ a b),
        finMax_of_subsingleton _ (), finMax_bool]
      simp [splitCont]
    have ms2 : maxSurplus (safeCont v) = 2 * v := by
      unfold maxSurplus
      rw [finMax_curry (fun a b => (safeCont v).u₁ a b + (safeCont v).u₂ a b),
        finMax_of_subsingleton _ (), finMax_bool]
      simp [safeCont]; ring
    simp [cleanPre, ms1, ms2]
  have hI₁ : initROSE₁ G = v := by
    unfold initROSE₁
    rw [finMax_curry (fun s₁ f₁ => extractSurp₁ G (s₁, f₁)), finMax_bool,
      finMax_of_subsingleton _ (fun _ => ()), finMax_of_subsingleton _ (fun _ => ())]
    have eT : extractSurp₁ G (true, fun _ => ()) = 0 := by
      unfold extractSurp₁
      rw [finMax_curry (fun u f =>
            G.u₁ (true, fun _ => ()) (u, f) + G.u₂ (true, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun,
        finMax_curry (fun u f => G.u₂ (true, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun]
      have h2v : (0 : R) ≤ 2 * v := by linarith
      simp [G, PreContact.fullExt, cleanPre, splitCont, max_eq_left h2v]
    have eF : extractSurp₁ G (false, fun _ => ()) = v := by
      unfold extractSurp₁
      rw [finMax_curry (fun u f =>
            G.u₁ (false, fun _ => ()) (u, f) + G.u₂ (false, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun,
        finMax_curry (fun u f => G.u₂ (false, fun _ => ()) (u, f)),
        finMax_of_subsingleton _ (), finMax_boolFun]
      simp [G, PreContact.fullExt, cleanPre, safeCont]
    rw [eT, eF, max_eq_right hv]
  have hI₂ : initROSE₂ G = v := by
    unfold initROSE₂
    rw [finMax_curry (fun u f => extractSurp₂ G (u, f)), finMax_of_subsingleton _ (),
      finMax_boolFun]
    have calc_ext : ∀ g : Bool → Bool,
        extractSurp₂ G ((), g) =
          max ((if g true then 0 else 2 * v) + (if g true then 2 * v else 0)) (v + v) -
          max (if g true then 0 else 2 * v) v := by
      intro g
      unfold extractSurp₂
      rw [finMax_curry (fun s f => G.u₁ (s, f) ((), g) + G.u₂ (s, f) ((), g)),
        finMax_bool, finMax_of_subsingleton _ (fun _ => ()), finMax_of_subsingleton _ (fun _ => ()),
        finMax_curry (fun s f => G.u₁ (s, f) ((), g)),
        finMax_bool, finMax_of_subsingleton _ (fun _ => ()), finMax_of_subsingleton _ (fun _ => ())]
      simp [G, PreContact.fullExt, cleanPre, splitCont, safeCont]
    rw [calc_ext, calc_ext, calc_ext, calc_ext]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h4 : v ≤ 2 * v := by linarith
    have h6 : v + v = 2 * v := by ring
    simp only [zero_add, add_zero, h6, max_self, max_eq_right hv, max_eq_left h4]
    have eq1 : (2 * v - v : R) = v := by ring
    have eq2 : (2 * v - 2 * v : R) = 0 := by ring
    rw [eq1, eq2, max_eq_left hv]
  refine Prod.ext ?_ ?_
  · change rose2₁ G = v; unfold rose2₁ yieldROSE₁; rw [hI₁, hI₂, hM]; ring
  · change rose2₂ G = v; unfold rose2₂ yieldROSE₂; rw [hI₁, hI₂, hM]; ring

/-- **Contingent-plan breakdown of ROSE recursion consistency**: for any `v > 0` and `d ≥ 0`,
backward substitution of ROSE (`(v, v)`) disagrees with ROSE on the full contingent-plan game
(`(v / 2, 3 * v / 2)`). -/
theorem rose2_not_recursion_consistent_contingent (v d : R) (hv : 0 < v) (hd : 0 ≤ d) :
    rose2Rule ((burnThreatPre v d).reduced (historyBlind rose2Rule)) ≠
      rose2Rule (burnThreatPre v d).fullExt := by
  rw [rose2_burnThreatPre_reduced v d hv.le hd, rose2_burnThreatPre_fullExt v d hv.le hd]
  intro h
  have h1 : v = v / 2 := congrArg Prod.fst h
  linarith

/-- **ROSE loses threat-resistance under extensive-form lifting**: adding a strictly dominated
suicidal burn button `(-d, -d)` inside `cont false` leaves `rose2` unchanged inside `cont false`
(`(v, v)`), yet strictly increases Player 2's payoff on `fullExt` from `v` to `3 * v / 2`. -/
theorem rose2_contingent_not_burn_resistant (v d : R) (hv : 0 < v) (hd : 0 ≤ d) :
    (rose2Rule (cleanPre v).fullExt).2 < (rose2Rule (burnThreatPre v d).fullExt).2 := by
  rw [rose2_cleanPre_fullExt v hv.le, rose2_burnThreatPre_fullExt v d hv.le hd]
  change v < 3 * v / 2
  linarith

/-- **Normal-form vs. subgame-recursive `undomFloor` separation**: in `(burnThreatPre v d).fullExt`,
the off-path burn plan `f_threat := fun s => s` ties `fun _ => true` on `s₁ = true`, so it is
only *weakly* dominated and survives flattened `undomFloor` — dropping Player 1's flattened
`undomFloor` security to `0`, whereas subgame-recursive `undomFloor` eliminates `(-d, -d)`
inside `cont false` and guarantees Player 1 `v > 0`. -/
theorem undomFloor_flattened_vs_subgame (v d : R) (hv : 0 < v) (hd : 0 < d) :
    iesdsSec₁ (burnThreatPre v d).fullExt 1 = 0 ∧
    finMax (fun s₁ => iesdsSec₁ ((burnThreatPre v d).cont s₁ ()) 1) = v := by
  let G := (burnThreatPre v d).fullExt
  have hf_surv : ((), (fun s : Bool => s)) ∈ (iesdsSets G 1).2 := by
    classical
    simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨⟨_, g'⟩, hdom⟩
    have hlt := hdom (true, fun _ => ()) trivial
    simp only [G, PreContact.fullExt, burnThreatPre, splitCont, ↓reduceIte, sub_zero] at hlt
    cases h : g' true with
    | true => simp [h] at hlt
    | false => simp [h] at hlt; linarith
  have hflat : iesdsSec₁ G 1 = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ⟨s₁, f₁⟩ _ => ?_
      have hle : (iesdsSets G 1).2.inf' (iesdsSets_nonempty G 1).2 (fun y => G.u₁ (s₁, f₁) y) ≤
          G.u₁ (s₁, f₁) ((), fun s => s) :=
        Finset.inf'_le (fun y => G.u₁ (s₁, f₁) y) hf_surv
      cases s₁
      · have hv_eq : G.u₁ (false, f₁) ((), fun s => s) = -d := by
          simp [G, PreContact.fullExt, burnThreatPre, burnCont]
        linarith
      · have hv_eq : G.u₁ (true, f₁) ((), fun s => s) = 0 := by
          simp [G, PreContact.fullExt, burnThreatPre, splitCont]
        linarith
    · have hsec0 : (0 : R) ≤ G.security₁ := by
        rw [PreContact.security₁_fullExt, finMax_bool, finMin_of_subsingleton _ (),
          finMin_of_subsingleton _ ()]
        have hsT : (splitCont v).security₁ = 0 := by
          unfold TwoPlayerGame.security₁
          rw [finMax_of_subsingleton _ (), finMin_bool]
          simp [splitCont]; linarith
        refine le_max_of_le_left ?_
        simp [burnThreatPre, hsT]
      exact le_trans hsec0 (security₁_le_iesdsSec₁ G 1)
  have hsub : finMax (fun s₁ => iesdsSec₁ ((burnThreatPre v d).cont s₁ ()) 1) = v := by
    rw [finMax_bool]
    have hT : iesdsSec₁ (splitCont v) 1 = 0 := by
      have hsurv : true ∈ (iesdsSets (splitCont v) 1).2 := by
        classical
        simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨b', hdom⟩
        have hlt := hdom () trivial
        cases b' with
        | true => simp [splitCont] at hlt
        | false => simp [splitCont] at hlt; linarith
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun _ _ => ?_
        exact le_trans (Finset.inf'_le _ hsurv) (by simp [splitCont])
      · have hs0 : (0 : R) ≤ (splitCont v).security₁ := by
          unfold TwoPlayerGame.security₁
          rw [finMax_of_subsingleton _ (), finMin_bool]
          simp [splitCont]; linarith
        exact le_trans hs0 (security₁_le_iesdsSec₁ (splitCont v) 1)
    have hF : iesdsSec₁ (burnCont v d) 1 = v := by
      have hsub2 : ∀ b ∈ (iesdsSets (burnCont v d) 1).2, b = true := by
        classical
        intro b hb
        simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        cases b with
        | true => rfl
        | false =>
          exfalso
          apply hb
          refine ⟨true, fun _ _ => ?_⟩
          simp [burnCont]; linarith
      obtain ⟨u₀, hu₀⟩ := (iesdsSets_nonempty (burnCont v d) 1).1
      obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty (burnCont v d) 1).2
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun _ _ => ?_
        have hbt := hsub2 b₀ hb₀
        exact le_trans (Finset.inf'_le _ hb₀) (by simp [burnCont, hbt])
      · have hinf : v ≤ (iesdsSets (burnCont v d) 1).2.inf'
            (iesdsSets_nonempty (burnCont v d) 1).2 (fun b => (burnCont v d).u₁ u₀ b) :=
          Finset.le_inf' _ _ fun b hb => by rw [hsub2 b hb]; simp [burnCont]
        exact le_trans hinf (Finset.le_sup'
          (fun a => (iesdsSets (burnCont v d) 1).2.inf'
            (iesdsSets_nonempty (burnCont v d) 1).2 fun b => (burnCont v d).u₁ a b) hu₀)
    simp only [burnThreatPre, ↓reduceIte, Bool.false_eq_true]
    rw [hT, hF, max_eq_right hv.le]
  exact ⟨hflat, hsub⟩

end ContingentCounterexample

/-! ### §4 Multi-Stage `TreeRule`, Subgame-Recursive Floors, & Multi-Stage Threat-Resistance -/

section MultiStage

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A uniform choice of continuation floor across all bundled finite leaf types `(A, B)`. -/
structure FloorFamily (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  floor : ∀ (A B : FinAct), ContinuationFloor A.α B.α R

/-- Pure maximin as a `FloorFamily`. -/
def maximinFamily : FloorFamily R where
  floor _ _ := maximinFloor

/-- `k`-round pure IESDS as a `FloorFamily`. -/
noncomputable def iesdsFamily (k : ℕ) : FloorFamily R where
  floor _ _ := iesdsFloor k

/-- 1-round undominated-opponent security as a `FloorFamily`. -/
noncomputable abbrev undomFamily : FloorFamily R := iesdsFamily 1

/-- Subgame-recursive floor for Player 1 on an arbitrary-depth `StageGame`. -/
def StageGame.floorRec₁ (Φ : FloorFamily R) : StageGame R → R
  | .leaf A B G => (Φ.floor A B).val₁ G
  | .step S₁ S₂ c₁ _ cont =>
    finMax fun s₁ : S₁.α => (finMin fun s₂ : S₂.α => (cont s₁ s₂).floorRec₁ Φ) - c₁ s₁

/-- Subgame-recursive floor for Player 2 on an arbitrary-depth `StageGame`. -/
def StageGame.floorRec₂ (Φ : FloorFamily R) : StageGame R → R
  | .leaf A B G => (Φ.floor A B).val₂ G
  | .step S₁ S₂ _ c₂ cont =>
    finMax fun s₂ : S₂.α => (finMin fun s₁ : S₁.α => (cont s₁ s₂).floorRec₂ Φ) - c₂ s₂

/-- **Universal feasibility of subgame-recursive floors**: for every `StageGame` and every
`FloorFamily`, the two recursive floors fit inside `maxSurplusRec`. -/
theorem StageGame.floorRec_add_le_maxSurplusRec (Φ : FloorFamily R) (T : StageGame R) :
    T.floorRec₁ Φ + T.floorRec₂ Φ ≤ T.maxSurplusRec := by
  induction T with
  | leaf A B G => exact (Φ.floor A B).add_le_maxSurplus G
  | step S₁ S₂ c₁ c₂ cont ih =>
    obtain ⟨s₁, hs₁⟩ := finMax_exists
      (fun s₁' : S₁.α => (finMin fun s₂' : S₂.α => (cont s₁' s₂').floorRec₁ Φ) - c₁ s₁')
    obtain ⟨s₂, hs₂⟩ := finMax_exists
      (fun s₂' : S₂.α => (finMin fun s₁' : S₁.α => (cont s₁' s₂').floorRec₂ Φ) - c₂ s₂')
    have h1 : (StageGame.step S₁ S₂ c₁ c₂ cont).floorRec₁ Φ ≤
        (cont s₁ s₂).floorRec₁ Φ - c₁ s₁ := by
      change finMax _ ≤ _; rw [hs₁]
      have := finMin_le (fun s₂' : S₂.α => (cont s₁ s₂').floorRec₁ Φ) s₂
      linarith
    have h2 : (StageGame.step S₁ S₂ c₁ c₂ cont).floorRec₂ Φ ≤
        (cont s₁ s₂).floorRec₂ Φ - c₂ s₂ := by
      change finMax _ ≤ _; rw [hs₂]
      have := finMin_le (fun s₁' : S₁.α => (cont s₁' s₂).floorRec₂ Φ) s₁
      linarith
    have h3 := ih s₁ s₂
    have h4 : (cont s₁ s₂).maxSurplusRec - c₁ s₁ - c₂ s₂ ≤
        (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec :=
      le_finMax (fun s : S₁.α × S₂.α => (cont s.1 s.2).maxSurplusRec - c₁ s.1 - c₂ s.2) (s₁, s₂)
    linarith

/-- A **multi-stage history-aware bargaining rule** on `T`: specifies the gross payoff pair at
the root of `T`, and recursively a rule for every continuation `cont s₁ s₂`. Because `child`
is nested inside its ancestors, it automatically has access to the entire path from the root. -/
inductive TreeRule {R : Type u} : StageGame R → Type (max 1 u)
  | leaf {A B : FinAct} {G : TwoPlayerGame A.α B.α R} (val : R × R) :
      TreeRule (.leaf A B G)
  | step {S₁ S₂ : FinAct} {c₁ : S₁.α → R} {c₂ : S₂.α → R}
      {cont : S₁.α → S₂.α → StageGame R}
      (val : R × R) (child : ∀ s₁ s₂, TreeRule (cont s₁ s₂)) :
      TreeRule (.step S₁ S₂ c₁ c₂ cont)

/-- Gross payoff pair assigned at the root of `T`. -/
def TreeRule.rootVal : {T : StageGame R} → TreeRule T → R × R
  | _, .leaf v => v
  | _, .step v _ => v

/-- `ρ` is feasible (never exceeds `maxSurplusRec`) at every node of `T`. -/
def TreeRule.IsFeasibleEverywhere : {T : StageGame R} → TreeRule T → Prop
  | .leaf _ _ G, .leaf v => v.1 + v.2 ≤ maxSurplus G
  | .step S₁ S₂ c₁ c₂ cont, .step v child =>
    v.1 + v.2 ≤ (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec ∧
      ∀ s₁ s₂, (child s₁ s₂).IsFeasibleEverywhere

/-- `ρ` is Pareto (exhausts `maxSurplusRec`) at every node of `T`. -/
def TreeRule.IsParetoEverywhere : {T : StageGame R} → TreeRule T → Prop
  | .leaf _ _ G, .leaf v => v.1 + v.2 = maxSurplus G
  | .step S₁ S₂ c₁ c₂ cont, .step v child =>
    v.1 + v.2 = (StageGame.step S₁ S₂ c₁ c₂ cont).maxSurplusRec ∧
      ∀ s₁ s₂, (child s₁ s₂).IsParetoEverywhere

omit [IsStrictOrderedRing R] in
theorem TreeRule.IsParetoEverywhere.feasible {T : StageGame R} {ρ : TreeRule T}
    (h : ρ.IsParetoEverywhere) : ρ.IsFeasibleEverywhere := by
  induction ρ with
  | leaf v => exact le_of_eq h
  | step v child ih => exact ⟨le_of_eq h.1, fun s₁ s₂ => ih s₁ s₂ (h.2 s₁ s₂)⟩

/-- `ρ` respects continuation floor family `Φ` at every leaf of `T`. -/
def TreeRule.IsLeafSecure (Φ : FloorFamily R) : {T : StageGame R} → TreeRule T → Prop
  | .leaf A B G, .leaf v => (Φ.floor A B).val₁ G ≤ v.1 ∧ (Φ.floor A B).val₂ G ≤ v.2
  | .step _ _ _ _ _, .step _ child => ∀ s₁ s₂, (child s₁ s₂).IsLeafSecure Φ

/-- **Weak subgame-perfect contact-time invariance**: at every stage (on-path and off-path),
some stage Nash equilibrium anticipating the child rules reproduces the stage's root value. -/
def TreeRule.IsWeakSubgameCTI : {T : StageGame R} → TreeRule T → Prop
  | .leaf _ _ _, .leaf _ => True
  | .step S₁ S₂ c₁ c₂ _, .step v child =>
    (∃ t₁ : S₁.α, ∃ t₂ : S₂.α,
      (∀ s₁', (child s₁' t₂).rootVal.1 - c₁ s₁' ≤ (child t₁ t₂).rootVal.1 - c₁ t₁) ∧
      (∀ s₂', (child t₁ s₂').rootVal.2 - c₂ s₂' ≤ (child t₁ t₂).rootVal.2 - c₂ t₂) ∧
      ((child t₁ t₂).rootVal.1 - c₁ t₁, (child t₁ t₂).rootVal.2 - c₂ t₂) = v) ∧
    ∀ s₁ s₂, (child s₁ s₂).IsWeakSubgameCTI

/-- **Strict subgame-perfect contact-time invariance**: at every stage (on-path and off-path),
a *strict* stage Nash equilibrium anticipating the child rules reproduces the stage's root
value. In one-sided trees, every strict stage equilibrium is the unique stage equilibrium. -/
def TreeRule.IsStrictSubgameCTI : {T : StageGame R} → TreeRule T → Prop
  | .leaf _ _ _, .leaf _ => True
  | .step S₁ S₂ c₁ c₂ _, .step v child =>
    (∃ t₁ : S₁.α, ∃ t₂ : S₂.α,
      (∀ s₁', s₁' ≠ t₁ → (child s₁' t₂).rootVal.1 - c₁ s₁' < (child t₁ t₂).rootVal.1 - c₁ t₁) ∧
      (∀ s₂', s₂' ≠ t₂ → (child t₁ s₂').rootVal.2 - c₂ s₂' < (child t₁ t₂).rootVal.2 - c₂ t₂) ∧
      ((child t₁ t₂).rootVal.1 - c₁ t₁, (child t₁ t₂).rootVal.2 - c₂ t₂) = v) ∧
    ∀ s₁ s₂, (child s₁ s₂).IsStrictSubgameCTI

omit [IsStrictOrderedRing R] in
theorem TreeRule.IsStrictSubgameCTI.weak {T : StageGame R} {ρ : TreeRule T}
    (h : ρ.IsStrictSubgameCTI) : ρ.IsWeakSubgameCTI := by
  induction ρ with
  | leaf _ => trivial
  | step v child ih =>
    rcases h with ⟨⟨t₁, t₂, h1, h2, heq⟩, hch⟩
    refine ⟨⟨t₁, t₂, fun s₁' => ?_, fun s₂' => ?_, heq⟩, fun s₁ s₂ => ih s₁ s₂ (hch s₁ s₂)⟩
    · by_cases e : s₁' = t₁
      · rw [e]
      · exact (h1 s₁' e).le
    · by_cases e : s₂' = t₂
      · rw [e]
      · exact (h2 s₂' e).le

/-- **Emergence of Bellman floor-security**: leaf security plus weak subgame-perfect
contact-time invariance automatically guarantee Bellman floor-security at the root (and every
subgame) of an arbitrary-depth tree. -/
theorem TreeRule.subgameCTI_ge_floorRec (Φ : FloorFamily R) {T : StageGame R}
    (ρ : TreeRule T) (hS : ρ.IsLeafSecure Φ) (hC : ρ.IsWeakSubgameCTI) :
    T.floorRec₁ Φ ≤ ρ.rootVal.1 ∧ T.floorRec₂ Φ ≤ ρ.rootVal.2 := by
  induction ρ with
  | leaf v => exact hS
  | @step S₁ S₂ c₁ c₂ cont v child ih =>
    rcases hC with ⟨⟨t₁, t₂, hN₁, hN₂, heq⟩, hch⟩
    have hv1 : (child t₁ t₂).rootVal.1 - c₁ t₁ = v.1 := congrArg Prod.fst heq
    have hv2 : (child t₁ t₂).rootVal.2 - c₂ t₂ = v.2 := congrArg Prod.snd heq
    constructor
    · refine finMax_le_iff.mpr fun s₁ => ?_
      have hmin : finMin (fun s₂' : S₂.α => (cont s₁ s₂').floorRec₁ Φ) ≤
          (cont s₁ t₂).floorRec₁ Φ :=
        finMin_le (fun s₂' : S₂.α => (cont s₁ s₂').floorRec₁ Φ) t₂
      have hih := (ih s₁ t₂ (hS s₁ t₂) (hch s₁ t₂)).1
      have hn := hN₁ s₁
      change _ ≤ v.1
      linarith
    · refine finMax_le_iff.mpr fun s₂ => ?_
      have hmin : finMin (fun s₁' : S₁.α => (cont s₁' s₂).floorRec₂ Φ) ≤
          (cont t₁ s₂).floorRec₂ Φ :=
        finMin_le (fun s₁' : S₁.α => (cont s₁' s₂).floorRec₂ Φ) t₁
      have hih := (ih t₁ s₂ (hS t₁ s₂) (hch t₁ s₂)).2
      have hn := hN₂ s₂
      change _ ≤ v.2
      linarith

/-- Binary stage in a `StageGame`: Player 1 pays `c` to enter subtree `H`, or stays in the
trivial `(0, 0)` leaf. -/
def binaryStage (H : StageGame R) (c : R) : StageGame R :=
  .step (finAct Bool) (finAct Unit) (fun b => if b then c else 0) (fun _ => 0)
    (fun b _ => if b then H else .leaf (finAct Unit) (finAct Unit) TwoPlayerGame.null)

/-- **Multi-stage derived threat-resistance**: let `H` be an *arbitrary-depth* subgame tree
with no net surplus of its own (`H.maxSurplusRec ≤ 0`), acquirable at positive cost `c > 0`.
Then for any floor family `Φ` nonnegative on `null`, *every* feasible, leaf-secure,
subgame-CTI `TreeRule` whose root exhausts `maxSurplusRec` must assign `(0, 0)` at the root. -/
theorem multiStage_destructive_earns_nothing (Φ : FloorFamily R)
    (hnull₁ : 0 ≤ (Φ.floor (finAct Unit) (finAct Unit)).val₁ TwoPlayerGame.null)
    (hnull₂ : 0 ≤ (Φ.floor (finAct Unit) (finAct Unit)).val₂ TwoPlayerGame.null)
    (H : StageGame R) (c : R) (hc : 0 < c) (hH : H.maxSurplusRec ≤ 0)
    (ρ : TreeRule (binaryStage H c))
    (hF : ρ.IsFeasibleEverywhere) (hS : ρ.IsLeafSecure Φ) (hC : ρ.IsWeakSubgameCTI)
    (hroot : ρ.rootVal.1 + ρ.rootVal.2 = (binaryStage H c).maxSurplusRec) :
    ρ.rootVal = (0, 0) := by
  have hM : (binaryStage H c).maxSurplusRec = 0 := by
    unfold binaryStage StageGame.maxSurplusRec
    rw [finMax_curry (fun (b : Bool) (_ : Unit) =>
      (if b then H else StageGame.leaf (finAct Unit) (finAct Unit)
        TwoPlayerGame.null).maxSurplusRec - (if b then c else 0) - 0),
      finMax_bool, finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, StageGame.maxSurplusRec, maxSurplus_null]
    exact max_eq_right (by linarith)
  rw [hM] at hroot
  unfold binaryStage at ρ hF hS hC hroot
  cases ρ with
  | step v child =>
    rcases hC with ⟨⟨t₁, u, hN₁, -, heq⟩, hch⟩
    have hv1 : (child t₁ u).rootVal.1 - (if t₁ then c else 0) = v.1 := congrArg Prod.fst heq
    have hv2 : (child t₁ u).rootVal.2 - 0 = v.2 := congrArg Prod.snd heq
    change v.1 + v.2 = 0 at hroot
    cases t₁ with
    | true =>
      have hf : (child true u).rootVal.1 + (child true u).rootVal.2 ≤ H.maxSurplusRec := by
        have h := hF.2 true u
        cases hchild : child true u with
        | leaf w =>
          simp only [hchild, TreeRule.IsFeasibleEverywhere, TreeRule.rootVal] at h ⊢
          exact h
        | step w _ =>
          simp only [hchild, TreeRule.IsFeasibleEverywhere, TreeRule.rootVal] at h ⊢
          exact h.1
      simp only [↓reduceIte, sub_zero] at hv1 hv2
      linarith
    | false =>
      have hsecF := TreeRule.subgameCTI_ge_floorRec Φ (child false u) (hS false u) (hch false u)
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hv1 hv2
      have h1 : 0 ≤ v.1 := by
        have : (Φ.floor (finAct Unit) (finAct Unit)).val₁ TwoPlayerGame.null ≤
            (child false u).rootVal.1 := hsecF.1
        linarith
      have h2 : 0 ≤ v.2 := by
        have : (Φ.floor (finAct Unit) (finAct Unit)).val₂ TwoPlayerGame.null ≤
            (child false u).rootVal.2 := hsecF.2
        linarith
      exact Prod.ext (by change v.1 = 0; linarith) (by change v.2 = 0; linarith)

end MultiStage

/-! ### §5 Carried-Target Minimal-Deterrence Recursion & 2-Stage Cruciatus → Merlin -/

section CarriedTarget

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A **one-sided arbitrary-depth tree**: at each stage Player 1 chooses `s₁ : S₁.α` at cost
`c₁ s₁`, and Player 2 is passive (`Unit`), ending at a finite 2-player leaf game. -/
inductive OneSidedTree (R : Type u) : Type (max 1 u)
  | leaf (A B : FinAct) (G : TwoPlayerGame A.α B.α R) : OneSidedTree R
  | step (S₁ : FinAct) (cost₁ : S₁.α → R) (cont : S₁.α → OneSidedTree R) : OneSidedTree R

/-- Embed a `OneSidedTree` into `StageGame` (with `S₂ = finAct Unit`, `cost₂ _ = 0`). -/
def OneSidedTree.toStage : OneSidedTree R → StageGame R
  | .leaf A B G => .leaf A B G
  | .step S₁ c₁ cont => .step S₁ (finAct Unit) c₁ (fun _ => 0) (fun s₁ _ => (cont s₁).toStage)

/-- Recursive maximum surplus of a `OneSidedTree`. -/
def OneSidedTree.maxSurplusRec : OneSidedTree R → R
  | .leaf _ _ G => maxSurplus G
  | .step S₁ c₁ cont => finMax fun s₁ : S₁.α => (cont s₁).maxSurplusRec - c₁ s₁

omit [IsStrictOrderedRing R] in
theorem OneSidedTree.maxSurplusRec_eq_toStage (T : OneSidedTree R) :
    T.maxSurplusRec = T.toStage.maxSurplusRec := by
  induction T with
  | leaf _ _ _ => rfl
  | step S₁ c₁ cont ih =>
    simp only [OneSidedTree.maxSurplusRec, OneSidedTree.toStage, StageGame.maxSurplusRec]
    rw [finMax_curry (fun (s₁ : S₁.α) (_ : Unit) => (cont s₁).toStage.maxSurplusRec - c₁ s₁ - 0)]
    congr 1; funext s₁
    rw [finMax_of_subsingleton _ (), sub_zero, ih s₁]

/-- Recursive Player 1 go-it-alone value on a `OneSidedTree` under floor family `Φ`. -/
def OneSidedTree.goAlone₁ (Φ : FloorFamily R) : OneSidedTree R → R
  | .leaf A B G => (Φ.floor A B).val₁ G
  | .step S₁ c₁ cont => finMax fun s₁ : S₁.α => (cont s₁).goAlone₁ Φ - c₁ s₁

/-- A **target plan** for a `OneSidedTree`: chooses a designated stage move `t₁ : S₁.α` at every
node (both on-path and off-path) so every subgame has a designated continuation path. -/
inductive TargetPlan {R : Type u} : OneSidedTree R → Type (max 1 u)
  | leaf {A B : FinAct} {G : TwoPlayerGame A.α B.α R} : TargetPlan (.leaf A B G)
  | step {S₁ : FinAct} {c₁ : S₁.α → R} {cont : S₁.α → OneSidedTree R}
      (target : S₁.α) (child : ∀ s₁ : S₁.α, TargetPlan (cont s₁)) :
      TargetPlan (.step S₁ c₁ cont)

/-- Player 2's leaf floor along the designated path of `π`. -/
def TargetPlan.floor₂ (Φ : FloorFamily R) : {T : OneSidedTree R} → TargetPlan T → R
  | .leaf A B G, .leaf => (Φ.floor A B).val₂ G
  | .step _ _ _, .step t child => (child t).floor₂ Φ

/-- `π` picks an efficient stage move at every node of `T`. -/
def TargetPlan.IsEfficientEverywhere : {T : OneSidedTree R} → TargetPlan T → Prop
  | .leaf _ _ _, .leaf => True
  | .step S₁ c₁ cont, .step t child =>
    (cont t).maxSurplusRec - c₁ t = (OneSidedTree.step S₁ c₁ cont).maxSurplusRec ∧
      ∀ s₁, (child s₁).IsEfficientEverywhere

/-- Every non-leaf node of `T` has strictly positive interior slack along `π`:
`goAlone₁ + floor₂ < maxSurplusRec` (so every stage admits a *strict* equilibrium). -/
def TargetPlan.HasStrictSlack (Φ : FloorFamily R) : {T : OneSidedTree R} → TargetPlan T → Prop
  | .leaf _ _ _, .leaf => True
  | .step S₁ c₁ cont, .step t child =>
    (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ + (child t).floor₂ Φ <
      (OneSidedTree.step S₁ c₁ cont).maxSurplusRec ∧
    ∀ s₁, (child s₁).HasStrictSlack Φ

/-- Off-path continuation target for `carriedRule`:
* At a leaf `G`, assign `(goAlone₁, maxSurplus G - goAlone₁)` (Pareto and floor-secure).
* At a non-leaf stage `T'`, assign the midpoint between `goAlone₁(T')` and
  `min (M(T') - floor₂(T')) (w₁ + cost)` — strictly deterring deviation *without* crushing
  Player 1 to the floor, so future productive stages retain strict equilibria! -/
def offPathTarget (Φ : FloorFamily R) :
    {T : OneSidedTree R} → TargetPlan T → R → R → R × R
  | .leaf A B G, .leaf, _, _ =>
    let a := (Φ.floor A B).val₁ G
    (a, maxSurplus G - a)
  | .step S' c' cont', p, w₁, cost =>
    let T' := OneSidedTree.step S' c' cont'
    let a := T'.goAlone₁ Φ
    let b := min (T'.maxSurplusRec - p.floor₂ Φ) (w₁ + cost)
    let w₁' := (a + b) / 2
    (w₁', T'.maxSurplusRec - w₁')

/-- **Carried-target midpoint recursive rule (`carriedRule`)**:
Given a root target `w = (w₁, w₂)` in the interior of `(T, π)`:
* At a leaf, pay `w`.
* At a step `t`:
  - On-path (`s₁ = t`): reimburse `c₁ t` and carry `(w.1 + c₁ t, w.2)` into `cont t`.
  - Off-path (`s₁ ≠ t`): carry `offPathTarget Φ (child s₁) w.1 (c₁ s₁)` into `cont s₁`. -/
def carriedRule (Φ : FloorFamily R) :
    {T : OneSidedTree R} → TargetPlan T → (R × R) → TreeRule T.toStage
  | .leaf _ _ _, .leaf, w => .leaf w
  | .step _ c₁ _, .step t child, w =>
    .step w fun s₁ _ =>
      carriedRule Φ (child s₁)
        (if s₁ = t then (w.1 + c₁ s₁, w.2) else offPathTarget Φ (child s₁) w.1 (c₁ s₁))

theorem carriedRule_rootVal (Φ : FloorFamily R) {T : OneSidedTree R}
    (π : TargetPlan T) (w : R × R) : (carriedRule Φ π w).rootVal = w := by
  cases π <;> rfl

/-- A target `w` lies in the valid region of `(T, π)`: weakly above floors at leaves,
strictly above floors at non-leaf stages. -/
def TargetPlan.IsValidTarget (Φ : FloorFamily R) :
    {T : OneSidedTree R} → TargetPlan T → (R × R) → Prop
  | .leaf A B G, .leaf, w =>
    (Φ.floor A B).val₁ G ≤ w.1 ∧ (Φ.floor A B).val₂ G ≤ w.2
  | .step S₁ c₁ cont, .step t child, w =>
    (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ < w.1 ∧ (child t).floor₂ Φ < w.2

/-- **Off-path target specification**: whenever `p` has strict slack and `goAlone₁ < w₁ + cost`,
`offPathTarget Φ p w₁ cost` exhausts `maxSurplusRec`, satisfies `IsValidTarget`, and strictly
deters deviation (`w'.1 - cost < w₁`). -/
theorem offPathTarget_spec (Φ : FloorFamily R) {T : OneSidedTree R} (p : TargetPlan T)
    (w₁ cost : R) (hSlack : p.HasStrictSlack Φ) (hdet : T.goAlone₁ Φ < w₁ + cost) :
    let w' := offPathTarget Φ p w₁ cost
    w'.1 + w'.2 = T.maxSurplusRec ∧ p.IsValidTarget Φ w' ∧ w'.1 - cost < w₁ := by
  cases p with
  | @leaf A B G =>
    have hadd := (Φ.floor A B).add_le_maxSurplus G
    change (Φ.floor A B).val₁ G < w₁ + cost at hdet
    refine ⟨by simp [offPathTarget, OneSidedTree.maxSurplusRec], ⟨le_rfl, ?_⟩, ?_⟩
    · simp only [offPathTarget]; linarith
    · simp only [offPathTarget]; linarith
  | @step S' c' cont' t' ch' =>
    set T' := OneSidedTree.step S' c' cont'
    set p' : TargetPlan T' := TargetPlan.step t' ch'
    set a := T'.goAlone₁ Φ
    set b := min (T'.maxSurplusRec - p'.floor₂ Φ) (w₁ + cost)
    have hslack1 : a + p'.floor₂ Φ < T'.maxSurplusRec := hSlack.1
    have hab : a < b := lt_min (by linarith) hdet
    set w₁' := (a + b) / 2
    have hw1_gt : a < w₁' := by change a < (a + b) / 2; linarith
    have hw1_lt_b : w₁' < b := by change (a + b) / 2 < b; linarith
    have hb1 : b ≤ T'.maxSurplusRec - p'.floor₂ Φ := min_le_left _ _
    have hb2 : b ≤ w₁ + cost := min_le_right _ _
    refine ⟨by change w₁' + (T'.maxSurplusRec - w₁') = T'.maxSurplusRec; ring,
      ⟨hw1_gt, by change p'.floor₂ Φ < T'.maxSurplusRec - w₁'; linarith⟩,
      by change w₁' - cost < w₁; linarith⟩

/-- Strict bounds imply `IsValidTarget` for any `TargetPlan`. -/
theorem TargetPlan.isValidTarget_of_lt (Φ : FloorFamily R) {T : OneSidedTree R}
    (p : TargetPlan T) {w : R × R} (h1 : T.goAlone₁ Φ < w.1) (h2 : p.floor₂ Φ < w.2) :
    p.IsValidTarget Φ w := by
  cases p with
  | leaf => exact ⟨h1.le, h2.le⟩
  | step _ _ => exact ⟨h1, h2⟩

/-- **Main recursive theorem for `carriedRule`**:
Whenever `π` is efficient everywhere and every non-leaf subgame has strict interior slack,
for *any* root target `w` with `w.1 + w.2 = T.maxSurplusRec` and `π.IsValidTarget Φ w`,
`carriedRule Φ π w` is:
1. **Pareto at every node** (on-path and off-path),
2. **`Φ`-secure at every leaf**, and
3. **Strictly subgame-perfect contact-time invariant** (a strict, hence unique, stage
   equilibrium at *every* on-path and off-path stage!). -/
theorem carriedRule_spec (Φ : FloorFamily R) :
    ∀ {T : OneSidedTree R} (π : TargetPlan T) (w : R × R),
      π.IsEfficientEverywhere → π.HasStrictSlack Φ →
      w.1 + w.2 = T.maxSurplusRec → π.IsValidTarget Φ w →
      (carriedRule Φ π w).IsParetoEverywhere ∧
      (carriedRule Φ π w).IsLeafSecure Φ ∧
      (carriedRule Φ π w).IsStrictSubgameCTI
  | .leaf A B G, .leaf, w, _, _, hsum, ⟨h1, h2⟩ =>
    ⟨hsum, ⟨h1, h2⟩, trivial⟩
  | .step S₁ c₁ cont, .step t child, w, ⟨hEff, hEffC⟩, ⟨_, hSlackC⟩, hsum, ⟨hw1, hw2⟩ => by
    have hchild : ∀ s₁ : S₁.α,
        let w' := if s₁ = t then (w.1 + c₁ s₁, w.2) else offPathTarget Φ (child s₁) w.1 (c₁ s₁)
        (carriedRule Φ (child s₁) w').IsParetoEverywhere ∧
        (carriedRule Φ (child s₁) w').IsLeafSecure Φ ∧
        (carriedRule Φ (child s₁) w').IsStrictSubgameCTI ∧
        (s₁ ≠ t → w'.1 - c₁ s₁ < w.1) := by
      intro s₁
      dsimp only
      by_cases e : s₁ = t
      · subst e
        have hgo : (cont s₁).goAlone₁ Φ - c₁ s₁ ≤ (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ :=
          le_finMax (fun s => (cont s).goAlone₁ Φ - c₁ s) s₁
        have hw1' : (cont s₁).goAlone₁ Φ < w.1 + c₁ s₁ := by linarith
        have hw2' : (child s₁).floor₂ Φ < w.2 := hw2
        have hsum' : (w.1 + c₁ s₁) + w.2 = (cont s₁).maxSurplusRec := by linarith
        have hrec := carriedRule_spec Φ (child s₁) (w.1 + c₁ s₁, w.2)
          (hEffC s₁) (hSlackC s₁) hsum' (TargetPlan.isValidTarget_of_lt Φ (child s₁) hw1' hw2')
        simp only [↓reduceIte]
        exact ⟨hrec.1, hrec.2.1, hrec.2.2, fun hne => absurd rfl hne⟩
      · simp only [e, ↓reduceIte]
        have hgo : (cont s₁).goAlone₁ Φ - c₁ s₁ ≤ (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ :=
          le_finMax (fun s => (cont s).goAlone₁ Φ - c₁ s) s₁
        have hdet : (cont s₁).goAlone₁ Φ < w.1 + c₁ s₁ := by linarith
        have hprops := offPathTarget_spec Φ (child s₁) w.1 (c₁ s₁) (hSlackC s₁) hdet
        have hrec := carriedRule_spec Φ (child s₁) (offPathTarget Φ (child s₁) w.1 (c₁ s₁))
          (hEffC s₁) (hSlackC s₁) hprops.1 hprops.2.1
        exact ⟨hrec.1, hrec.2.1, hrec.2.2, fun _ => hprops.2.2⟩
    refine ⟨⟨?_, fun s₁ u => ?_⟩, fun s₁ u => ?_,
      ⟨⟨t, (), fun s₁' hne => ?_, fun s₂' hne => ?_, ?_⟩, fun s₁ u => ?_⟩⟩
    · change w.1 + w.2 = (OneSidedTree.step S₁ c₁ cont).toStage.maxSurplusRec
      rw [← OneSidedTree.maxSurplusRec_eq_toStage]; exact hsum
    · cases u; exact (hchild s₁).1
    · cases u; exact (hchild s₁).2.1
    · simp only [carriedRule_rootVal, hne, ↓reduceIte]
      have hdet := (hchild s₁').2.2.2 hne
      simp only [hne, ↓reduceIte] at hdet
      linarith
    · exact absurd (Subsingleton.elim s₂' ()) hne
    · simp [carriedRule_rootVal]
    · cases u; exact (hchild s₁).2.2.1

/-! #### 5.1 Two-Stage Cruciatus → Merlin Benchmark -/

/-- **Two-stage Cruciatus → Merlin tree**:
* Stage 0: Player 1 chooses whether to acquire a costly Cruciatus device (`(-ε, -d)`) at cost `c₀`.
* Stage 1: Player 1 chooses whether to build a Merlin door (`v`) at cost `c₁`:
  - If Cruciatus was *not* built (`false`), Stage 1 is the clean `doorGame v` vs `null`.
  - If Cruciatus *was* built (`true`), Stage 1 has `bundledDoorGame v ε d` (if door built)
    vs `costlyCruciatusGame ε d` (if door not built). -/
def cruciatusMerlinTree (v ε d c₀ c₁ : R) : OneSidedTree R :=
  .step (finAct Bool) (fun b => if b then c₀ else 0) fun armed =>
    if armed then
      .step (finAct Bool) (fun b => if b then c₁ else 0) fun built =>
        if built then .leaf (finAct (Option Bool)) (finAct Unit) (bundledDoorGame v ε d)
        else .leaf (finAct Bool) (finAct Unit) (costlyCruciatusGame ε d)
    else
      .step (finAct Bool) (fun b => if b then c₁ else 0) fun built =>
        if built then .leaf (finAct Bool) (finAct Unit) (doorGame v)
        else .leaf (finAct Unit) (finAct Unit) TwoPlayerGame.null

/-- Efficient target plan on `cruciatusMerlinTree`: do not arm at Stage 0 (`false`), and
build Merlin at Stage 1 (`true`) on *both* Stage-0 branches. -/
def cruciatusMerlinPlan (v ε d c₀ c₁ : R) : TargetPlan (cruciatusMerlinTree v ε d c₀ c₁) :=
  .step false fun armed => by
    cases armed
    · exact .step true fun built => by cases built <;> exact .leaf
    · exact .step true fun built => by cases built <;> exact .leaf

/-- Extract the armed Stage-1 child rule from any `TreeRule` on `cruciatusMerlinTree`. -/
def armedBranchVal {v ε d c₀ c₁ : R}
    (ρ : TreeRule (cruciatusMerlinTree v ε d c₀ c₁).toStage) : R × R :=
  match ρ with
  | .step _ child => (child true ()).rootVal

/-- **Maximal punishment fails strong off-path invariance on 2-stage Cruciatus → Merlin**:
under *any* Pareto-everywhere, `undomFamily`-secure, strictly subgame-perfect CTI `TreeRule`,
the off-path armed subgame (`armed = true`) *must* award Player 1 strictly more than `0`.
Crushing the Stage-0 deviator to floor `0` (as `targetRule` does) leaves Player 1 indifferent
between building and not building Merlin at Stage 1, breaking `IsStrictSubgameCTI` off-path. -/
theorem maxPunish_cruciatusMerlin_strict_requires_pos (v ε d c₀ c₁ : R)
    (hε : 0 < ε) (hd : 0 ≤ d) (hc₁ : 0 < c₁) (hcv : c₁ < v)
    (ρ : TreeRule (cruciatusMerlinTree v ε d c₀ c₁).toStage)
    (hP : ρ.IsParetoEverywhere) (hS : ρ.IsLeafSecure undomFamily)
    (hC : ρ.IsStrictSubgameCTI) :
    0 < (armedBranchVal ρ).1 := by
  have hv : 0 ≤ v := by linarith
  unfold armedBranchVal
  cases ρ with
  | step val child =>
    have hPch := hP.2 true ()
    have hCch := hC.2 true ()
    have hSch := hS true ()
    cases hsub : child true () with
    | step w subChild =>
      rw [hsub] at hPch hCch hSch
      rcases hCch with ⟨⟨t₁, u, hN₁, -, heq⟩, -⟩
      have hw1 : (subChild t₁ u).rootVal.1 - (if t₁ then c₁ else 0) = w.1 :=
        congrArg Prod.fst heq
      have hw2 : (subChild t₁ u).rootVal.2 - 0 = w.2 := congrArg Prod.snd heq
      have hMsub : (OneSidedTree.step (finAct Bool) (fun b => if b then c₁ else 0)
          (fun built => if built then .leaf (finAct (Option Bool)) (finAct Unit)
              (bundledDoorGame v ε d)
            else .leaf (finAct Bool) (finAct Unit) (costlyCruciatusGame ε d))).toStage.maxSurplusRec
          = v - c₁ := by
        rw [← OneSidedTree.maxSurplusRec_eq_toStage]
        unfold OneSidedTree.maxSurplusRec
        rw [finMax_bool]
        simp only [↓reduceIte, Bool.false_eq_true, sub_zero, OneSidedTree.maxSurplusRec,
          bundledDoorGame_maxSurplus v ε d hv hε.le hd,
          costlyCruciatusGame_maxSurplus ε d hε.le hd]
        exact max_eq_left (by linarith)
      have hsecF : 0 ≤ (subChild false u).rootVal.1 := by
        have h := hSch false u
        cases hf : subChild false u with
        | leaf z =>
          rw [hf] at h
          have hu1 : (undomFloor : ContinuationFloor Bool Unit R).val₁
              (costlyCruciatusGame ε d) = 0 := by
            change iesdsSec₁ (costlyCruciatusGame ε d) 1 = 0
            rw [undomSec₁_passive _ (), finMax_bool]; simp [costlyCruciatusGame, hε.le]
          have h1 : (undomFloor : ContinuationFloor Bool Unit R).val₁
              (costlyCruciatusGame ε d) ≤ z.1 := h.1
          rw [hu1] at h1
          exact h1
      cases t₁ with
      | true =>
        have hlt := hN₁ false (by decide)
        simp only [↓reduceIte, Bool.false_eq_true, sub_zero] at hw1 hlt
        change 0 < (child true ()).rootVal.1
        rw [hsub]
        change 0 < w.1
        linarith
      | false =>
        have hPF : (subChild false u).rootVal.1 + (subChild false u).rootVal.2 = 0 := by
          have h := hPch.2 false u
          cases hf : subChild false u with
          | leaf z =>
            rw [hf] at h
            change z.1 + z.2 = maxSurplus (costlyCruciatusGame ε d) at h
            rw [costlyCruciatusGame_maxSurplus ε d hε.le hd] at h
            exact h
        have hPw : w.1 + w.2 = v - c₁ := by
          have := hPch.1
          change w.1 + w.2 = (OneSidedTree.step (finAct Bool) (fun b => if b then c₁ else 0)
            (fun built => if built then .leaf (finAct (Option Bool)) (finAct Unit)
                (bundledDoorGame v ε d)
              else .leaf (finAct Bool) (finAct Unit)
                (costlyCruciatusGame ε d))).toStage.maxSurplusRec at this
          rw [hMsub] at this
          exact this
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hw1 hw2
        linarith

/-- **2-Stage Cruciatus → Merlin under `carriedRule` + `undomFamily`**:
For any `v > c₁ > 0`, `c₀ > 0`, `ε > 0`, `d ≥ 0`, `carriedRule` yields the clean root outcome
`((v - c₁) / 2, (v - c₁) / 2)` (Cruciatus earns `0`), is Pareto at every node,
`undomFamily`-secure at every leaf, and **strictly subgame-perfect contact-time invariant**
(unique stage equilibrium at Stage 0, on-path Stage 1, and off-path Stage 1!). -/
theorem cruciatusMerlin_carriedRule_spec (v ε d c₀ c₁ : R)
    (hε : 0 < ε) (hd : 0 ≤ d) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcv : c₁ < v) :
    let ρ := carriedRule undomFamily (cruciatusMerlinPlan v ε d c₀ c₁)
      ((v - c₁) / 2, (v - c₁) / 2)
    ρ.rootVal = ((v - c₁) / 2, (v - c₁) / 2) ∧
    ρ.IsParetoEverywhere ∧
    ρ.IsLeafSecure undomFamily ∧
    ρ.IsStrictSubgameCTI := by
  have hv : 0 ≤ v := by linarith
  let armedSub : OneSidedTree R :=
    .step (finAct Bool) (fun b => if b then c₁ else 0) fun built =>
      if built then .leaf (finAct (Option Bool)) (finAct Unit) (bundledDoorGame v ε d)
      else .leaf (finAct Bool) (finAct Unit) (costlyCruciatusGame ε d)
  let cleanSub : OneSidedTree R :=
    .step (finAct Bool) (fun b => if b then c₁ else 0) fun built =>
      if built then .leaf (finAct Bool) (finAct Unit) (doorGame v)
      else .leaf (finAct Unit) (finAct Unit) TwoPlayerGame.null
  have hM_armed : armedSub.maxSurplusRec = v - c₁ := by
    unfold armedSub OneSidedTree.maxSurplusRec
    rw [finMax_bool]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, OneSidedTree.maxSurplusRec,
      bundledDoorGame_maxSurplus v ε d hv hε.le hd,
      costlyCruciatusGame_maxSurplus ε d hε.le hd]
    exact max_eq_left (by linarith)
  have hM_clean : cleanSub.maxSurplusRec = v - c₁ := by
    unfold cleanSub OneSidedTree.maxSurplusRec
    rw [finMax_bool]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, OneSidedTree.maxSurplusRec,
      doorGame_maxSurplus v hv, maxSurplus_null]
    exact max_eq_left (by linarith)
  have hM_root : (cruciatusMerlinTree v ε d c₀ c₁).maxSurplusRec = v - c₁ := by
    unfold cruciatusMerlinTree OneSidedTree.maxSurplusRec
    rw [finMax_bool]
    change max (armedSub.maxSurplusRec - c₀) (cleanSub.maxSurplusRec - 0) = v - c₁
    rw [hM_armed, hM_clean, sub_zero]
    exact max_eq_right (by linarith)
  have hu1_bundled : (undomFloor : ContinuationFloor (Option Bool) Unit R).val₁
      (bundledDoorGame v ε d) = 0 := by
    change iesdsSec₁ (bundledDoorGame v ε d) 1 = 0
    rw [undomSec₁_passive _ (), ← security₁_passive _ ()]
    exact bundledDoorGame_security₁ v ε d hε.le
  have hu2_bundled : (undomFloor : ContinuationFloor (Option Bool) Unit R).val₂
      (bundledDoorGame v ε d) = 0 := by
    change iesdsSec₂ (bundledDoorGame v ε d) 1 = 0
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () (some false) fun a' => by
        rcases a' with _ | (_ | _) <;> simp [bundledDoorGame, hε.le])
        (by simp [bundledDoorGame])
    · refine (le_undomSec₂_passive_iff _ () 0).mpr fun a ha => ?_
      rcases a with _ | (_ | _)
      · have := ha (some false); simp [bundledDoorGame] at this; linarith
      · simp [bundledDoorGame]
      · simp [bundledDoorGame, hv]
  have hu1_costly : (undomFloor : ContinuationFloor Bool Unit R).val₁
      (costlyCruciatusGame ε d) = 0 := by
    change iesdsSec₁ (costlyCruciatusGame ε d) 1 = 0
    rw [undomSec₁_passive _ (), finMax_bool]; simp [costlyCruciatusGame, hε.le]
  have hu1_door : (undomFloor : ContinuationFloor Bool Unit R).val₁ (doorGame v) = 0 := by
    change iesdsSec₁ (doorGame v) 1 = 0
    rw [undomSec₁_passive _ (), finMax_bool]; simp [doorGame]
  have hu2_door : (undomFloor : ContinuationFloor Bool Unit R).val₂ (doorGame v) = 0 := by
    change iesdsSec₂ (doorGame v) 1 = 0
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () false fun a' => by cases a' <;> simp [doorGame])
        (by simp [doorGame])
    · refine (le_undomSec₂_passive_iff _ () 0).mpr fun a _ => ?_
      cases a <;> simp [doorGame, hv]
  have hu1_null : (undomFloor : ContinuationFloor Unit Unit R).val₁ TwoPlayerGame.null = 0 :=
    iesdsSec₁_null 1
  have hgo_armed : armedSub.goAlone₁ undomFamily = 0 := by
    unfold armedSub OneSidedTree.goAlone₁
    rw [finMax_bool]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, OneSidedTree.goAlone₁,
      undomFamily, iesdsFamily, hu1_bundled, hu1_costly]
    exact max_eq_right (by linarith)
  have hgo_clean : cleanSub.goAlone₁ undomFamily = 0 := by
    unfold cleanSub OneSidedTree.goAlone₁
    rw [finMax_bool]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, OneSidedTree.goAlone₁,
      undomFamily, iesdsFamily, hu1_door, hu1_null]
    exact max_eq_right (by linarith)
  have hgo_root : (cruciatusMerlinTree v ε d c₀ c₁).goAlone₁ undomFamily = 0 := by
    unfold cruciatusMerlinTree OneSidedTree.goAlone₁
    rw [finMax_bool]
    change max (armedSub.goAlone₁ undomFamily - c₀) (cleanSub.goAlone₁ undomFamily - 0) = 0
    rw [hgo_armed, hgo_clean, sub_zero]
    exact max_eq_right (by linarith)
  have hEff : (cruciatusMerlinPlan v ε d c₀ c₁).IsEfficientEverywhere := by
    refine ⟨?_, fun armed => ?_⟩
    · change cleanSub.maxSurplusRec - 0 = (cruciatusMerlinTree v ε d c₀ c₁).maxSurplusRec
      rw [hM_clean, hM_root, sub_zero]
    · cases armed
      · refine ⟨?_, fun built => by cases built <;> trivial⟩
        change maxSurplus (doorGame v) - c₁ = cleanSub.maxSurplusRec
        rw [doorGame_maxSurplus v hv, hM_clean]
      · refine ⟨?_, fun built => by cases built <;> trivial⟩
        change maxSurplus (bundledDoorGame v ε d) - c₁ = armedSub.maxSurplusRec
        rw [bundledDoorGame_maxSurplus v ε d hv hε.le hd, hM_armed]
  have hSlack : (cruciatusMerlinPlan v ε d c₀ c₁).HasStrictSlack undomFamily := by
    refine ⟨?_, fun armed => ?_⟩
    · change (cruciatusMerlinTree v ε d c₀ c₁).goAlone₁ undomFamily +
        (undomFloor : ContinuationFloor Bool Unit R).val₂ (doorGame v) <
        (cruciatusMerlinTree v ε d c₀ c₁).maxSurplusRec
      rw [hgo_root, hu2_door, hM_root]; linarith
    · cases armed
      · refine ⟨?_, fun built => by cases built <;> trivial⟩
        change cleanSub.goAlone₁ undomFamily +
          (undomFloor : ContinuationFloor Bool Unit R).val₂ (doorGame v) <
          cleanSub.maxSurplusRec
        rw [hgo_clean, hu2_door, hM_clean]; linarith
      · refine ⟨?_, fun built => by cases built <;> trivial⟩
        change armedSub.goAlone₁ undomFamily +
          (undomFloor : ContinuationFloor (Option Bool) Unit R).val₂ (bundledDoorGame v ε d) <
          armedSub.maxSurplusRec
        rw [hgo_armed, hu2_bundled, hM_armed]; linarith
  have hspec := carriedRule_spec undomFamily (cruciatusMerlinPlan v ε d c₀ c₁)
    ((v - c₁) / 2, (v - c₁) / 2) hEff hSlack (by rw [hM_root]; ring)
    ⟨by
      change (cruciatusMerlinTree v ε d c₀ c₁).goAlone₁ undomFamily < (v - c₁) / 2
      rw [hgo_root]; linarith,
     by
      change (undomFloor : ContinuationFloor Bool Unit R).val₂ (doorGame v) < (v - c₁) / 2
      rw [hu2_door]; linarith⟩
  exact ⟨carriedRule_rootVal _ _ _, hspec.1, hspec.2.1, hspec.2.2⟩

end CarriedTarget

end Rati.Bargaining
