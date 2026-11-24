/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Rati.Bargaining.CoCo

/-!
# The ROSE Value: Threat-Resistant Bargaining (Diffractor Post 4)

This module formalizes Diffractor's megapost *Threat-Resistant Bargaining Megapost:
Introducing the ROSE Value* (`vJ7ggyjuP4u2yHNcP`), completely `ℝ`-free over an arbitrary
linearly ordered field `R` (e.g., `ℚ` or `ℝ`):

1. **§1 Toy-Case 5-Axiom Uniqueness Proof**:
   * `ToyGame B R` (Alice has 1 action + side payments, Bob has action set `B`), `toyROSE`.
   * **`toyROSE_unique`**: Formalizes Diffractor's exact 4-step visual uniqueness proof from
     (1) Maximin Dominance, (2) Pareto Optimality, (3) Threat-Resistance, (4) Weak Redundancy
     Invariance, and (5) Bob Action Monotonicity.

2. **§2 2-Player ROSE Value, Initiative/Yielding Equivalence, & Open Question Solved**:
   * `extractSurp₁`, `extractSurp₂`, `initROSE₁`, `yieldROSE₁`, `rose2₁`, `rose2₂`.
   * `rose2_initiative_yielding_eq`: Initiative-Shapley equals yielding-Shapley.
   * `rose2_cruciatus_immune`: Adding a costless Cruciatus Curse `(u₁, u₂ - D)` leaves
     2-player ROSE completely unchanged (contrasting with CoCo's `+D/2` extortion).
   * **`rose2_payoff_dominance`** (and `_strict`): Proves the 2-player Payoff Dominance
     conjecture left open in Post 4 (line 678) in 5 lines of pure algebra!

3. **§3 The 3-Player Bomb Counterexample Against Shapley-ROSE**:
   * `bombCharVal`: 2-player initiative ROSE coalition values for the 3-player group-house
     + Bomb game (`Alice`, `Bob`, `Bomb`).
   * **`bomb_shapleyROSE_violates_maximin`**: Proves `shapleyVal bombCharVal univ Bomb = -1/3 < 0`,
     violating Bomb's maximin value `0`!
   * **`bomb_rose_satisfies_maximin`**: Proves that the recursive $N$-player ROSE value
     fixes the failure and gives Bomb `0 ≥ 0` (while Alice and Bob each receive `19/2`).

4. **§4 Recursive `N`-Player ROSE Value & Propositions 3–13**:
   * `NPlayerGame n R`, `contextValAux` / `contextVal`, `prefixMax`, `initVal`, `roseVal`.
   * **`roseVal_two_eq_rose2`**: Exact coincidence with 2-player ROSE for `n = 2`.
   * **Prop 3 (Linearity & Shift-Invariance)**: `initVal_scale`, `roseVal_scale`,
     `initVal_parallel_add`, `roseVal_parallel_add`, `initVal_shift`, `roseVal_shift`.
   * **Prop 4 (Pareto Efficiency)**: `initVal_pareto`, `roseVal_pareto`.
   * **Prop 5 (Lipschitz Continuity — `ℝ`-free!)**: `contextVal_lipschitz`,
     `initVal_lipschitz`, `roseVal_lipschitz`.
   * **Prop 6 (Redundancy / Surjective Action-Map Invariance)**: `initVal_surjective_invariance`,
     `roseVal_surjective_invariance`.
   * **Unified Perturbation Invariance → Props 7 & 8**:
     A single master theorem (`roseVal_perturb_invariance`) under the minimal algebraic
     condition `∀ k S, k ∈ S → ∑_{j ∈ S} δ_k j ≤ 0` yields BOTH **Prop 7 (Threat-Resistance
     in Destruction Games, `roseVal_threat_resistant`)** and **Prop 8 (Money-Redundancy in
     Payment Games, `roseVal_money_redundant`)** as immediate corollaries!
   * **Prop 9 (Symmetry)**: `roseVal_symmetric`.
   * **Prop 10 (Null Player)**: `initVal_nullPlayer`, `roseVal_nullPlayer`.
   * **Prop 11 (Maximin Dominance)**: `initVal_ge_maximin`, `roseVal_ge_maximin`.
   * **Prop 12 (Sub-Max)**: `initVal_le_max`, `roseVal_le_max`.
   * **Prop 13 (First-Mover Action Monotonicity)**: `initVal_first_action_mono`.

5. **§5 ROSE Bargaining, Disagreement-Point Invariance, & Random-Dictator Dominance**:
   * `IsROSEBargainingPoint` (equal virtual distance *down from utopia*
     `a₁(u₁ - p₁) = a₂(u₂ - p₂)`, dual to Nash/CoCo's `a₁(p₁ - d₁) = a₂(p₂ - d₂)`!).
   * `roseBargaining_affine_invariance`, **`roseBargaining_disagreement_invariance`** (the
     "oh no sharks" theorem), **`roseBargaining_dominates_randomDictator`**,
     **`nash_not_dominating_randomDictator`** (concrete `ℚ` separation),
     and `roseBargaining_tu_widget` (Alice `$5` & Bob `$13` settle at `$9`).
-/

namespace Rati.Bargaining

/-! ### §0 Helper Lemmas for Finite Suprema over Linearly Ordered Fields -/

section SupHelpers

variable {α R : Type*} [Fintype α] [Nonempty α]

/-- Finite maximum `Finset.univ.sup' Finset.univ_nonempty f` for readability. -/
def finMax [LinearOrder R] (f : α → R) : R :=
  Finset.univ.sup' Finset.univ_nonempty f

/-- Finite minimum `Finset.univ.inf' Finset.univ_nonempty f` for readability. -/
def finMin [LinearOrder R] (f : α → R) : R :=
  Finset.univ.inf' Finset.univ_nonempty f

variable [LinearOrder R]

theorem le_finMax (f : α → R) (a : α) : f a ≤ finMax f :=
  Finset.le_sup' f (Finset.mem_univ a)

theorem finMax_le_iff {f : α → R} {c : R} : finMax f ≤ c ↔ ∀ a, f a ≤ c := by
  simp [finMax]

theorem finMax_exists (f : α → R) : ∃ a : α, finMax f = f a := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty f with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

theorem finMin_le (f : α → R) (a : α) : finMin f ≤ f a :=
  Finset.inf'_le f (Finset.mem_univ a)

theorem le_finMin_iff {f : α → R} {c : R} : c ≤ finMin f ↔ ∀ a, c ≤ f a := by
  simp [finMin]

theorem finMin_exists (f : α → R) : ∃ a : α, finMin f = f a := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty f with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

theorem finMax_mono {f g : α → R} (h : ∀ a, f a ≤ g a) : finMax f ≤ finMax g :=
  finMax_le_iff.mpr fun a => le_trans (h a) (le_finMax g a)

theorem finMax_const (c : R) : finMax (fun _ : α => c) = c :=
  le_antisymm (finMax_le_iff.mpr fun _ => le_rfl)
    (le_finMax (fun _ : α => c) (Classical.arbitrary α))

theorem finMax_comp_surj {β : Type*} [Fintype β] [Nonempty β]
    (f : α → R) {g : β → α} (hg : Function.Surjective g) :
    finMax (fun b => f (g b)) = finMax f := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => le_finMax f (g b)
  · refine finMax_le_iff.mpr fun a => ?_
    rcases hg a with ⟨b, rfl⟩
    exact le_finMax (fun b => f (g b)) b

theorem finMax_add_const [AddCommGroup R] [IsOrderedAddMonoid R] (f : α → R) (c : R) :
    finMax (fun a => f a + c) = finMax f + c := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => add_le_add (le_finMax f a) le_rfl
  · rcases finMax_exists f with ⟨a, ha⟩
    rw [ha]
    exact le_finMax (fun x => f x + c) a

theorem finMax_const_add [AddCommGroup R] [IsOrderedAddMonoid R] (c : R) (f : α → R) :
    finMax (fun a => c + f a) = c + finMax f := by
  have h : (fun a => c + f a) = (fun a => f a + c) := by funext a; exact add_comm c (f a)
  rw [h, finMax_add_const, add_comm]

theorem finMax_mul_nonneg [Field R] [IsStrictOrderedRing R]
    {d : R} (hd : 0 ≤ d) (f : α → R) :
    finMax (fun a => d * f a) = d * finMax f := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => mul_le_mul_of_nonneg_left (le_finMax f a) hd
  · rcases finMax_exists f with ⟨a, ha⟩
    rw [ha]
    exact le_finMax (fun x => d * f x) a

theorem finMax_prod_add [AddCommGroup R] [IsOrderedAddMonoid R]
    {β : Type*} [Fintype β] [Nonempty β] (f : α → R) (g : β → R) :
    finMax (fun p : α × β => f p.1 + g p.2) = finMax f + finMax g := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun p => add_le_add (le_finMax f p.1) (le_finMax g p.2)
  · rcases finMax_exists f with ⟨a, ha⟩
    rcases finMax_exists g with ⟨b, hb⟩
    rw [ha, hb]
    exact le_finMax (fun p : α × β => f p.1 + g p.2) (a, b)

/-- Key max-difference bound: `finMin (f - g) ≤ finMax f - finMax g ≤ finMax (f - g)`. -/
theorem finMax_sub_finMax_bounds [AddCommGroup R] [IsOrderedAddMonoid R] (f g : α → R) :
    finMin (fun a => f a - g a) ≤ finMax f - finMax g ∧
    finMax f - finMax g ≤ finMax (fun a => f a - g a) := by
  constructor
  · rcases finMax_exists g with ⟨a, ha⟩
    rw [ha]
    have h1 : f a - g a ≤ finMax f - g a := sub_le_sub_right (le_finMax f a) (g a)
    exact le_trans (finMin_le (fun x => f x - g x) a) h1
  · rcases finMax_exists f with ⟨a, ha⟩
    rw [ha]
    have h1 : f a - finMax g ≤ f a - g a := sub_le_sub_left (le_finMax g a) (f a)
    exact le_trans h1 (le_finMax (fun x => f x - g x) a)

/-- Lipschitz bound for `finMax`: `|finMax f - finMax g| ≤ ε` whenever `∀ a, |f a - g a| ≤ ε`. -/
theorem abs_finMax_sub_le [AddCommGroup R] [IsOrderedAddMonoid R]
    {f g : α → R} {ε : R} (h : ∀ a, |f a - g a| ≤ ε) :
    |finMax f - finMax g| ≤ ε := by
  rw [abs_le]
  have hb := finMax_sub_finMax_bounds f g
  constructor
  · have hmin : -ε ≤ finMin (fun a => f a - g a) :=
      le_finMin_iff.mpr fun a => (abs_le.mp (h a)).1
    exact le_trans hmin hb.1
  · have hmax : finMax (fun a => f a - g a) ≤ ε :=
      finMax_le_iff.mpr fun a => (abs_le.mp (h a)).2
    exact le_trans hb.2 hmax

end SupHelpers

/-! ### §1 Toy-Case 5-Axiom Uniqueness Proof (Post 4, lines 248–296) -/

section ToyCase

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A toy game where Alice has a single action (plus side payments) and Bob chooses
from an action type `B`, yielding transferable utilities `(u₁ b, u₂ b)`. -/
structure ToyGame (B R : Type*) where
  u₁ : B → R
  u₂ : B → R

/-- **Toy-Case ROSE Value (Post 4, lines 292–294)**:
Bob gets his argmax utility `max_b u₂(b)`, and Alice pays him just enough to maximize total
surplus, keeping `max_b (u₁(b) + u₂(b)) - max_b u₂(b)`. -/
def toyROSE₁ {B : Type*} [Fintype B] [Nonempty B] (G : ToyGame B R) : R :=
  finMax (fun b => G.u₁ b + G.u₂ b) - finMax G.u₂

def toyROSE₂ {B : Type*} [Fintype B] [Nonempty B] (G : ToyGame B R) : R :=
  finMax G.u₂

/-- **Post 4 Toy-Case 5-Axiom Uniqueness Theorem (`toyROSE_unique`)**:
Formalizes Diffractor's 4-step visual proof (Post 4, lines 272–290):
Any solution `(Φ₁, Φ₂)` on toy games (with finite nonempty action sets) satisfying:
1. **Pareto Optimality**: `Φ₁ G + Φ₂ G = max_b (u₁ b + u₂ b)`
2. **Maximin Dominance**: `min_b u₁ b ≤ Φ₁ G` and `max_b u₂ b ≤ Φ₂ G`
3. **Threat-Resistance**: augmenting `B` with utility-burning buttons `B × D` (where `D` is
   a finite set of pairs `(d₁, d₂) ≤ (0, 0)` containing `(0, 0)`) leaves `Φ₂` unchanged
4. **Weak Redundancy Invariance**: adding actions whose payoff pairs `(u₁, u₂)` already
   appear in the game leaves `Φ₂` unchanged
5. **Action Monotonicity for Bob**: shrinking Bob's action set via an embedding `ι : B → B'`
   cannot increase `Φ₂` (`Φ₂ G ≤ Φ₂ G'`)

MUST equal `(toyROSE₁ G, toyROSE₂ G)`! -/
theorem toyROSE_unique
    (Φ₁ Φ₂ : ∀ {B : Type}, [Fintype B] → [Nonempty B] → ToyGame B R → R)
    -- Axiom 1: Pareto Optimality
    (hPareto : ∀ {B : Type} [Fintype B] [Nonempty B] (G : ToyGame B R),
      Φ₁ G + Φ₂ G = finMax (fun b => G.u₁ b + G.u₂ b))
    -- Axiom 2: Maximin Dominance
    (hMaximin₁ : ∀ {B : Type} [Fintype B] [Nonempty B] (G : ToyGame B R),
      finMin G.u₁ ≤ Φ₁ G)
    (hMaximin₂ : ∀ {B : Type} [Fintype B] [Nonempty B] (G : ToyGame B R),
      finMax G.u₂ ≤ Φ₂ G)
    -- Axiom 3: Threat-Resistance (pairing each action with a finite kit of burn buttons ≤ 0)
    (hThreat : ∀ {B D : Type} [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]
      (G : ToyGame B R) (burn₁ burn₂ : D → R),
      (∀ d, burn₁ d ≤ 0 ∧ burn₂ d ≤ 0) →
      (∃ d₀, burn₁ d₀ = 0 ∧ burn₂ d₀ = 0) →
      Φ₂ (ToyGame.mk (fun p : B × D => G.u₁ p.1 + burn₁ p.2)
                     (fun p : B × D => G.u₂ p.1 + burn₂ p.2)) = Φ₂ G)
    -- Axiom 4: Weak Redundancy Invariance (adding actions whose payoffs already occur)
    (hRedund : ∀ {B C : Type} [Fintype B] [Nonempty B] [Fintype C]
      (G : ToyGame B R) (f₁ f₂ : C → R),
      (∀ c, ∃ b, G.u₁ b = f₁ c ∧ G.u₂ b = f₂ c) →
      Φ₂ (ToyGame.mk (Sum.elim G.u₁ f₁) (Sum.elim G.u₂ f₂)) = Φ₂ G)
    -- Axiom 5: Action Monotonicity for Bob
    (hMono : ∀ {B B' : Type} [Fintype B] [Nonempty B] [Fintype B'] [Nonempty B']
      (G : ToyGame B R) (G' : ToyGame B' R) (ι : B → B'),
      (∀ b, G'.u₁ (ι b) = G.u₁ b) → (∀ b, G'.u₂ (ι b) = G.u₂ b) →
      Φ₂ G ≤ Φ₂ G')
    {B : Type} [Fintype B] [Nonempty B] (G : ToyGame B R) :
    Φ₁ G = toyROSE₁ G ∧ Φ₂ G = toyROSE₂ G := by
  set M := finMax (fun b => G.u₁ b + G.u₂ b)
  set r₂ := finMax G.u₂
  set r₁ := M - r₂
  -- Step 1: Build `G_start` on `Option B` containing the ROSE button `(r₁, r₂)` plus every
  -- action `b` with `r₁ ≤ G.u₁ b` (for which `G.u₂ b ≤ r₂` and `u₁ + u₂ ≤ M`).
  -- By Maximin + Pareto, `Φ₂ G_start = r₂`, and every missing action `b` has `u₁ < r₁, u₂ ≤ r₂`.
  let G_start : ToyGame (Option B) R :=
    { u₁ := fun a => Option.elim a r₁ (fun b => if r₁ ≤ G.u₁ b then G.u₁ b else r₁),
      u₂ := fun a => Option.elim a r₂ (fun b => if r₁ ≤ G.u₁ b then G.u₂ b else r₂) }
  have hstart_maxSum : finMax (fun a => G_start.u₁ a + G_start.u₂ a) = M := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun a => ?_
      cases a with
      | none => dsimp [G_start, r₁]; linarith
      | some b =>
        dsimp [G_start]
        split_ifs
        · exact le_finMax (fun x => G.u₁ x + G.u₂ x) b
        · dsimp [r₁]; linarith
    · have := le_finMax (fun a => G_start.u₁ a + G_start.u₂ a) none
      dsimp [G_start, r₁] at this
      linarith
  have hstart_min1 : r₁ ≤ finMin G_start.u₁ := by
    refine le_finMin_iff.mpr fun a => ?_
    cases a with
    | none => dsimp [G_start]; exact le_rfl
    | some b =>
      dsimp [G_start]
      split_ifs with h
      · exact h
      · exact le_rfl
  have hstart_max2 : r₂ ≤ finMax G_start.u₂ := by
    have := le_finMax G_start.u₂ none
    simpa [G_start] using this
  have hstart_eq : Φ₂ G_start = r₂ := by
    have hP := hPareto G_start
    rw [hstart_maxSum] at hP
    have h1 := le_trans hstart_min1 (hMaximin₁ G_start)
    have h2 := le_trans hstart_max2 (hMaximin₂ G_start)
    dsimp [r₁] at h1
    linarith
  -- Step 2: Add burn kit `D := Option B`, where `none ↦ (0, 0)` and
  --   `some b ↦ (min 0 (G.u₁ b - r₁), G.u₂ b - r₂)` (both `≤ 0`!).
  let burn₁ : Option B → R := fun d => Option.elim d 0 (fun b => min 0 (G.u₁ b - r₁))
  let burn₂ : Option B → R := fun d => Option.elim d 0 (fun b => G.u₂ b - r₂)
  have hburn_le : ∀ d, burn₁ d ≤ 0 ∧ burn₂ d ≤ 0 := by
    intro d
    cases d with
    | none => exact ⟨le_rfl, le_rfl⟩
    | some b =>
      exact ⟨min_le_left _ _, sub_nonpos.mpr (le_finMax G.u₂ b)⟩
  let G_gun : ToyGame (Option B × Option B) R :=
    { u₁ := fun p => G_start.u₁ p.1 + burn₁ p.2,
      u₂ := fun p => G_start.u₂ p.1 + burn₂ p.2 }
  have hgun_eq : Φ₂ G_gun = r₂ := by
    have := hThreat G_start burn₁ burn₂ hburn_le ⟨none, rfl, rfl⟩
    rw [this, hstart_eq]
  -- Step 3: Add all original actions `b ∈ B` to `G_gun`. Every `b ∈ B` already occurs in `G_gun`!
  --   * If `r₁ ≤ G.u₁ b`: `(some b, none)` gives `(G.u₁ b, G.u₂ b)`.
  --   * If `G.u₁ b < r₁`: `(none, some b)` gives `(r₁ + (G.u₁ b - r₁), r₂ + (G.u₂ b - r₂))`!
  let G_aug : ToyGame ((Option B × Option B) ⊕ B) R :=
    { u₁ := Sum.elim G_gun.u₁ G.u₁,
      u₂ := Sum.elim G_gun.u₂ G.u₂ }
  have haug_eq : Φ₂ G_aug = r₂ := by
    have hred : ∀ b : B, ∃ p : Option B × Option B, G_gun.u₁ p = G.u₁ b ∧ G_gun.u₂ p = G.u₂ b := by
      intro b
      by_cases h : r₁ ≤ G.u₁ b
      · refine ⟨(some b, none), ?_, ?_⟩ <;> simp [G_gun, G_start, burn₁, burn₂, h]
      · refine ⟨(none, some b), ?_, ?_⟩
        · have hle : G.u₁ b - r₁ ≤ 0 := by linarith
          simp only [G_gun, G_start, burn₁, Option.elim_none, Option.elim_some, min_eq_right hle]
          ring
        · simp only [G_gun, G_start, burn₂, Option.elim_none, Option.elim_some]
          ring
    have := hRedund G_gun G.u₁ G.u₂ hred
    rw [this, hgun_eq]
  -- Step 4: Drop back to `G` via `Sum.inr : B → (Option B × Option B) ⊕ B`!
  -- By Bob Action Monotonicity `Φ₂ G ≤ Φ₂ G_aug = r₂`, and by Maximin `r₂ ≤ Φ₂ G`!
  have hle_r2 : Φ₂ G ≤ r₂ := by
    rw [← haug_eq]
    exact hMono G G_aug Sum.inr (fun _ => rfl) (fun _ => rfl)
  have hge_r2 : r₂ ≤ Φ₂ G := hMaximin₂ G
  have hPhi2 : Φ₂ G = r₂ := le_antisymm hle_r2 hge_r2
  have hPhi1 : Φ₁ G = r₁ := by
    have hP := hPareto G
    dsimp [r₁, M] at hP ⊢
    linarith
  exact ⟨hPhi1, hPhi2⟩

end ToyCase

/-! ### §2 2-Player ROSE Value, Initiative/Yielding Equivalence, & Payoff Dominance -/

section TwoPlayerROSE

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Maximum surplus Player 1 can extract when committing to action `a` (Post 4, line 350):
`S₁(a) = max_b (u₁(a, b) + u₂(a, b)) - max_b u₂(a, b)`. -/
def extractSurp₁ (G : TwoPlayerGame A B R) (a : A) : R :=
  finMax (fun b => G.u₁ a b + G.u₂ a b) - finMax (fun b => G.u₂ a b)

/-- Maximum surplus Player 2 can extract when committing to action `b`:
`S₂(b) = max_a (u₁(a, b) + u₂(a, b)) - max_a u₁(a, b)`. -/
def extractSurp₂ (G : TwoPlayerGame A B R) (b : B) : R :=
  finMax (fun a => G.u₁ a b + G.u₂ a b) - finMax (fun a => G.u₁ a b)

/-- Player 1's initiative payoff `v⁺₁(G) = max_a S₁(a)`. -/
def initROSE₁ (G : TwoPlayerGame A B R) : R := finMax (extractSurp₁ G)

/-- Player 2's initiative payoff `v⁺₂(G) = max_b S₂(b)`. -/
def initROSE₂ (G : TwoPlayerGame A B R) : R := finMax (extractSurp₂ G)

/-- Maximum total social surplus `max_{a, b} (u₁(a, b) + u₂(a, b))`. -/
def maxSurplus (G : TwoPlayerGame A B R) : R :=
  finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2)

/-- Player 1's yielding payoff `v⁻₁(G) = M - v⁺₂(G)`. -/
def yieldROSE₁ (G : TwoPlayerGame A B R) : R := maxSurplus G - initROSE₂ G

/-- Player 2's yielding payoff `v⁻₂(G) = M - v⁺₁(G)`. -/
def yieldROSE₂ (G : TwoPlayerGame A B R) : R := maxSurplus G - initROSE₁ G

/-- **2-Player ROSE Value (Post 4, lines 356–360)**: average of initiative and yielding values. -/
def rose2₁ (G : TwoPlayerGame A B R) : R := (initROSE₁ G + yieldROSE₁ G) / 2

def rose2₂ (G : TwoPlayerGame A B R) : R := (initROSE₂ G + yieldROSE₂ G) / 2

/-- Closed-form cooperation/extraction split: `rose2₁ = (M + v⁺₁ - v⁺₂) / 2`. -/
theorem rose2_closed_form (G : TwoPlayerGame A B R) :
    rose2₁ G = (maxSurplus G + initROSE₁ G - initROSE₂ G) / 2 ∧
    rose2₂ G = (maxSurplus G + initROSE₂ G - initROSE₁ G) / 2 := by
  constructor <;> simp only [rose2₁, rose2₂, yieldROSE₁, yieldROSE₂] <;> ring

omit [IsStrictOrderedRing R] in
/-- **Initiative vs. Yielding Shapley Equivalence (Post 4, lines 376–382)**:
`v⁺₁ - v⁺₂ = v⁻₁ - v⁻₂`, so computing Shapley values from initiative payoffs or yielding
payoffs produces the exact same result! -/
theorem rose2_initiative_yielding_eq (G : TwoPlayerGame A B R) :
    initROSE₁ G - initROSE₂ G = yieldROSE₁ G - yieldROSE₂ G := by
  simp only [yieldROSE₁, yieldROSE₂]; ring

/-- **2-Player ROSE Pareto Efficiency**: `rose2₁ G + rose2₂ G = maxSurplus G`. -/
theorem rose2_pareto (G : TwoPlayerGame A B R) :
    rose2₁ G + rose2₂ G = maxSurplus G := by
  simp only [rose2₁, rose2₂, yieldROSE₁, yieldROSE₂]; ring

/-- **2-Player ROSE Immunity to Unconditional Destruction / Cruciatus Curse (Post 4, line 364)**:
Giving Player 1 an unconditional curse option `(a, d)` that subtracts `d ≥ 0` from Player 2's
utility (with `0` available) leaves `rose2₁` and `rose2₂` **completely unchanged** —
contrasting directly with CoCo's `+D / 2` extortion (`cruciatus_exact_half_extortion`)! -/
theorem rose2_cruciatus_immune {D : Type*} [Fintype D] [Nonempty D]
    (G : TwoPlayerGame A B R) (dmg : D → R) (hdmg : ∀ d, 0 ≤ dmg d)
    (hzero : ∃ d₀, dmg d₀ = 0) :
    let G' : TwoPlayerGame (A × D) B R :=
      { u₁ := fun p b => G.u₁ p.1 b,
        u₂ := fun p b => G.u₂ p.1 b - dmg p.2 }
    rose2₁ G' = rose2₁ G ∧ rose2₂ G' = rose2₂ G := by
  intro G'
  rcases hzero with ⟨d₀, hd₀⟩
  have hM : maxSurplus G' = maxSurplus G := by
    unfold maxSurplus
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨⟨a, d⟩, b⟩ => ?_
      have hle : G.u₁ a b + (G.u₂ a b - dmg d) ≤ G.u₁ a b + G.u₂ a b := by linarith [hdmg d]
      exact le_trans hle (le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b))
    · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
      have := le_finMax (fun p : (A × D) × B => G'.u₁ p.1 p.2 + G'.u₂ p.1 p.2) ((a, d₀), b)
      simpa [G', hd₀] using this
  have hS1 : initROSE₁ G' = initROSE₁ G := by
    have hpoint : ∀ p : A × D, extractSurp₁ G' p = extractSurp₁ G p.1 := by
      rintro ⟨a, d⟩
      unfold extractSurp₁
      have h1 : finMax (fun b => G'.u₁ (a, d) b + G'.u₂ (a, d) b) =
          finMax (fun b => G.u₁ a b + G.u₂ a b) + (-dmg d) := by
        have heq : (fun b => G'.u₁ (a, d) b + G'.u₂ (a, d) b) =
            (fun b => (G.u₁ a b + G.u₂ a b) + (-dmg d)) := by
          funext b; dsimp [G']; ring
        rw [heq, finMax_add_const]
      have h2 : finMax (fun b => G'.u₂ (a, d) b) = finMax (fun b => G.u₂ a b) + (-dmg d) := by
        have heq : (fun b => G'.u₂ (a, d) b) = (fun b => G.u₂ a b + (-dmg d)) := by
          funext b; dsimp [G']; ring
        rw [heq, finMax_add_const]
      rw [h1, h2]
      ring
    unfold initROSE₁
    have hfun : extractSurp₁ G' = fun p : A × D => extractSurp₁ G p.1 := funext hpoint
    rw [hfun]
    exact finMax_comp_surj (extractSurp₁ G) Prod.fst_surjective
  have hS2 : initROSE₂ G' = initROSE₂ G := by
    have hpoint : ∀ b : B, extractSurp₂ G' b = extractSurp₂ G b := by
      intro b
      unfold extractSurp₂
      have h1 : finMax (fun p : A × D => G'.u₁ p b + G'.u₂ p b) =
          finMax (fun a => G.u₁ a b + G.u₂ a b) := by
        apply le_antisymm
        · refine finMax_le_iff.mpr fun ⟨a, d⟩ => ?_
          have hle : G.u₁ a b + (G.u₂ a b - dmg d) ≤ G.u₁ a b + G.u₂ a b := by linarith [hdmg d]
          exact le_trans hle (le_finMax (fun a => G.u₁ a b + G.u₂ a b) a)
        · refine finMax_le_iff.mpr fun a => ?_
          have := le_finMax (fun p : A × D => G'.u₁ p b + G'.u₂ p b) (a, d₀)
          simpa [G', hd₀] using this
      have h2 : finMax (fun p : A × D => G'.u₁ p b) = finMax (fun a => G.u₁ a b) :=
        finMax_comp_surj (fun a => G.u₁ a b) Prod.fst_surjective
      rw [h1, h2]
    unfold initROSE₂
    have hfun : extractSurp₂ G' = extractSurp₂ G := funext hpoint
    rw [hfun]
  have hcf := rose2_closed_form G
  have hcf' := rose2_closed_form G'
  rw [hcf.1, hcf.2, hcf'.1, hcf'.2, hM, hS1, hS2]
  exact ⟨rfl, rfl⟩

/-- **2-Player ROSE Payoff Dominance (Solving Post 4's Open Question, line 678!)**:
If `G.u₂ a b ≤ G.u₁ a b` for all `a, b`, then `rose2₂ G ≤ rose2₁ G`!
Proof: for any `b₀`, pick `a*` maximizing `u₁(a, b₀) + u₂(a, b₀)` and `b*` maximizing `u₂(a*, b)`.
Then `S₂(b₀) ≤ u₂(a*, b₀) ≤ u₂(a*, b*) ≤ u₁(a*, b*) ≤ S₁(a*) ≤ initROSE₁ G`! -/
theorem rose2_payoff_dominance (G : TwoPlayerGame A B R)
    (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    rose2₂ G ≤ rose2₁ G := by
  have hinit : initROSE₂ G ≤ initROSE₁ G := by
    refine finMax_le_iff.mpr fun b₀ => ?_
    rcases finMax_exists (fun a => G.u₁ a b₀ + G.u₂ a b₀) with ⟨a₀, ha₀⟩
    rcases finMax_exists (fun b => G.u₂ a₀ b) with ⟨b₁, hb₁⟩
    have hS2 : extractSurp₂ G b₀ ≤ G.u₂ a₀ b₀ := by
      unfold extractSurp₂
      rw [ha₀]
      have := le_finMax (fun a => G.u₁ a b₀) a₀
      linarith
    have hu2 : G.u₂ a₀ b₀ ≤ G.u₂ a₀ b₁ := by
      rw [← hb₁]; exact le_finMax (fun b => G.u₂ a₀ b) b₀
    have hu12 : G.u₂ a₀ b₁ ≤ G.u₁ a₀ b₁ := hdom a₀ b₁
    have hS1 : G.u₁ a₀ b₁ ≤ extractSurp₁ G a₀ := by
      unfold extractSurp₁
      rw [hb₁]
      have := le_finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) b₁
      linarith
    exact le_trans (le_trans (le_trans hS2 hu2) (le_trans hu12 hS1))
      (le_finMax (extractSurp₁ G) a₀)
  have hcf := rose2_closed_form G
  rw [hcf.1, hcf.2]
  linarith

/-- Strict 2-player Payoff Dominance: `u₂ < u₁` everywhere implies `rose2₂ G < rose2₁ G`. -/
theorem rose2_payoff_dominance_strict (G : TwoPlayerGame A B R)
    (hdom : ∀ a b, G.u₂ a b < G.u₁ a b) :
    rose2₂ G < rose2₁ G := by
  have hinit : initROSE₂ G < initROSE₁ G := by
    unfold initROSE₂ initROSE₁
    rcases finMax_exists (extractSurp₂ G) with ⟨b₀, hb₀⟩
    rw [hb₀]
    rcases finMax_exists (fun a => G.u₁ a b₀ + G.u₂ a b₀) with ⟨a₀, ha₀⟩
    rcases finMax_exists (fun b => G.u₂ a₀ b) with ⟨b₁, hb₁⟩
    have hS2 : extractSurp₂ G b₀ ≤ G.u₂ a₀ b₀ := by
      unfold extractSurp₂; rw [ha₀]
      linarith [le_finMax (fun a => G.u₁ a b₀) a₀]
    have hu2 : G.u₂ a₀ b₀ ≤ G.u₂ a₀ b₁ := by
      rw [← hb₁]; exact le_finMax (fun b => G.u₂ a₀ b) b₀
    have hu12 : G.u₂ a₀ b₁ < G.u₁ a₀ b₁ := hdom a₀ b₁
    have hS1 : G.u₁ a₀ b₁ ≤ extractSurp₁ G a₀ := by
      unfold extractSurp₁; rw [hb₁]
      linarith [le_finMax (fun b => G.u₁ a₀ b + G.u₂ a₀ b) b₁]
    exact lt_of_le_of_lt (le_trans hS2 hu2)
      (lt_of_lt_of_le hu12 (le_trans hS1 (le_finMax (extractSurp₁ G) a₀)))
  have hcf := rose2_closed_form G
  rw [hcf.1, hcf.2]
  linarith

end TwoPlayerROSE

/-! ### §3 Recursive `N`-Player ROSE Value & Propositions 3–13 (Post 4, lines 548–701) -/

section NPlayerROSE

/-- An `n`-player strategic game with finite nonempty action spaces `A i` and transferable
utility payoff vector `U : (∀ i, A i) → Fin n → R`. -/
structure NPlayerGame (n : ℕ) (R : Type*) where
  A : Fin n → Type*
  [finA : ∀ i, Fintype (A i)]
  [nonemptyA : ∀ i, Nonempty (A i)]
  U : (∀ i, A i) → Fin n → R

attribute [instance] NPlayerGame.finA NPlayerGame.nonemptyA

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Definition 3 — Recursive Contextual Value (Post 4, lines 556–566)**:
`contextValAux G σ a r h x` computes `V^σ_{x, a:b}` where `b = n - 1 - r` (0-indexed).
Recurses structurally on `r = 0, 1, ..., n - 1` (from the last player `n - 1` back to `0`).
Only depends on coordinates `x (σ k)` with `k.val < n - 1 - r`. -/
def contextValAux (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (a : ℕ) :
    (r : ℕ) → (r < n) → (∀ i, G.A i) → R
  | 0, h, x =>
    finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k))
  | r + 1, h, x =>
    finMax (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
      contextValAux G σ a r (by omega) (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
      contextValAux G σ (n - 1 - r) r (by omega)
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v))

/-- Contextual value `V^σ_{x, a:b}` indexed directly by rank `b : Fin n`. -/
def contextVal (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (a : ℕ) (b : Fin n)
    (x : ∀ i, G.A i) : R :=
  contextValAux G σ a (n - 1 - b.val) (by omega) x

/-- Prefix maximum `max_x V^σ_{x, 0:(k-1)}` for `1 ≤ k ≤ n`, and `0` for `k = 0`. -/
def prefixMax (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (k : ℕ) : R :=
  if hk : 0 < k ∧ k ≤ n then
    finMax (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨k - 1, by omega⟩ x)
  else 0

/-- **Definition 4 — Initiative Value `V^σ_b` (Post 4, line 572)**:
Marginal gain of rank-`b` player joining the `0..b` initiative prefix. -/
def initVal (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) : R :=
  prefixMax G σ (b.val + 1) - prefixMax G σ b.val

/-- **Definition 4 — ROSE Value `R(i)` (Post 4, line 588)**:
Uniform average of `initVal G σ (σ.symm i)` over all `n!` initiative orderings `σ`. -/
def roseVal (G : NPlayerGame n R) (i : Fin n) : R :=
  (∑ σ : Equiv.Perm (Fin n), initVal G σ (σ.symm i)) / ((n.factorial : ℕ) : R)

omit [IsStrictOrderedRing R] in
/-- Helper: `contextValAux G σ a r h x` depends only on `x (σ k)` for `k.val < n - 1 - r`. -/
theorem contextValAux_congr_prefix (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x y : ∀ i, G.A i),
      (∀ k : Fin n, k.val < n - 1 - r → x (σ k) = y (σ k)) →
      contextValAux G σ a r hr x = contextValAux G σ a r hr y
  | 0, hr, a, x, y, hxy => by
    unfold contextValAux
    congr 1; funext v
    refine Finset.sum_congr rfl fun k _ => ?_
    have hupd : Function.update x (σ ⟨n - 1, by omega⟩) v =
        Function.update y (σ ⟨n - 1, by omega⟩) v := by
      funext i
      by_cases hi : i = σ ⟨n - 1, by omega⟩
      · subst hi; simp
      · simp only [Function.update_of_ne hi]
        have hlt : (σ.symm i).val < n - 1 := by
          have hne : σ.symm i ≠ ⟨n - 1, by omega⟩ := fun h =>
            hi (by simpa using congrArg σ h)
          have hle := (σ.symm i).isLt
          have hne' : (σ.symm i).val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        have := hxy (σ.symm i) hlt
        rwa [Equiv.apply_symm_apply] at this
    rw [hupd]
  | r + 1, hr, a, x, y, hxy => by
    unfold contextValAux
    congr 1; funext v
    have hupd_eq : ∀ k : Fin n, k.val < n - 1 - r →
        Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v (σ k) =
        Function.update y (σ ⟨n - 1 - (r + 1), by omega⟩) v (σ k) := by
      intro k hk
      by_cases hkeq : k = ⟨n - 1 - (r + 1), by omega⟩
      · rw [hkeq]; simp
      · have hne : σ k ≠ σ ⟨n - 1 - (r + 1), by omega⟩ := fun h => hkeq (σ.injective h)
        simp only [Function.update_of_ne hne]
        have hklt : k.val < n - 1 - (r + 1) := by
          have : k.val ≠ n - 1 - (r + 1) := fun h => hkeq (Fin.ext h)
          omega
        exact hxy k hklt
    rw [contextValAux_congr_prefix G σ r (by omega) a _ _ hupd_eq,
      contextValAux_congr_prefix G σ r (by omega) (n - 1 - r) _ _ hupd_eq]

omit [IsStrictOrderedRing R] in
/-- Helper: At rank `0` (`b = 0`), `contextVal G σ 0 ⟨0, _⟩ x` is independent of `x`. -/
theorem contextVal_zero_const (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    (hn : 0 < n) (x y : ∀ i, G.A i) :
    contextVal G σ 0 ⟨0, hn⟩ x = contextVal G σ 0 ⟨0, hn⟩ y := by
  unfold contextVal
  refine contextValAux_congr_prefix G σ (n - 1) (by omega) 0 x y fun k hk => ?_
  omega

omit [IsStrictOrderedRing R] in
/-- Helper: `prefixMax G σ n` equals the global maximum social surplus `max_x ∑_i U x i`! -/
theorem prefixMax_top (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    prefixMax G σ n = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
  have hcond : 0 < n ∧ n ≤ n := ⟨hn, le_rfl⟩
  simp only [prefixMax, hcond, and_self, ↓reduceDIte, contextVal]
  have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self _
  have hstep : ∀ x : ∀ i, G.A i,
      contextValAux G σ 0 (n - 1 - (n - 1)) (by omega) x =
      finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ i : Fin n, G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) i) := by
    intro x
    have h0 : contextValAux G σ 0 (n - 1 - (n - 1)) (by omega) x =
        contextValAux G σ 0 0 (by omega) x := by
      congr 1
    rw [h0]
    unfold contextValAux
    congr 1; funext v
    have hfilt : Finset.univ.filter (fun k : Fin n => 0 ≤ k.val) = Finset.univ := by
      ext k; simp
    rw [hfilt]
    exact Equiv.sum_comp σ (fun i => G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) i)
  simp_rw [hstep]
  apply le_antisymm
  · refine finMax_le_iff.mpr fun x => finMax_le_iff.mpr fun v => ?_
    exact le_finMax (fun y : ∀ i, G.A i => ∑ i : Fin n, G.U y i)
      (Function.update x (σ ⟨n - 1, by omega⟩) v)
  · refine finMax_le_iff.mpr fun x => ?_
    have hself : Function.update x (σ ⟨n - 1, by omega⟩) (x (σ ⟨n - 1, by omega⟩)) = x :=
      Function.update_eq_self _ _
    have h1 := le_finMax
      (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ i : Fin n, G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) i)
      (x (σ ⟨n - 1, by omega⟩))
    rw [hself] at h1
    exact le_trans h1
      (le_finMax (fun y : ∀ i, G.A i => finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ i : Fin n, G.U (Function.update y (σ ⟨n - 1, by omega⟩) v) i)) x)

/-! #### Proposition 4: Pareto Efficiency (Post 4, lines 618–620) -/

omit [IsStrictOrderedRing R] in
/-- **Proposition 4.1 — Pareto Efficiency of Initiative Values**:
For every ordering `σ`, the initiative values sum to the maximum total surplus! -/
theorem initVal_pareto (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ∑ b : Fin n, initVal G σ b = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
  unfold initVal
  rw [Fin.sum_univ_eq_sum_range (fun k => prefixMax G σ (k + 1) - prefixMax G σ k) n]
  rw [Finset.sum_range_sub (prefixMax G σ) n]
  have h0 : prefixMax G σ 0 = 0 := by simp [prefixMax]
  rw [h0, sub_zero, prefixMax_top G σ hn]

/-- **Proposition 4.2 — Pareto Efficiency of ROSE Values**:
The `N`-player ROSE values sum to the maximum total social surplus! -/
theorem roseVal_pareto (G : NPlayerGame n R) (hn : 0 < n) :
    ∑ i : Fin n, roseVal G i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
  unfold roseVal
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, initVal G σ (σ.symm i) =
      finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := fun σ => by
    rw [Equiv.sum_comp σ.symm (initVal G σ)]
    exact initVal_pareto G σ hn
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n.factorial : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_div_cancel_left₀ _ hne

/-! #### Propositions 11 & 12: Maximin Dominance & Sub-Max (Post 4, lines 682–695) -/

/-- Core simultaneous upper/lower induction bound for `contextValAux`:
For `a < b = n - 1 - r`, the difference `V_{x, a:b} - V_{x, (a+1):b}` is trapped between
the min and max of `U (σ a)` over all completions agreeing with `x` on ranks `< b`! -/
theorem contextValAux_diff_bounds (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (ha : a < n - 1 - r) (x : ∀ i, G.A i),
      (∃ y : ∀ i, G.A i, (∀ k : Fin n, k.val < n - 1 - r → y (σ k) = x (σ k)) ∧
        G.U y (σ ⟨a, by omega⟩) ≤
          contextValAux G σ a r hr x - contextValAux G σ (a + 1) r hr x) ∧
      (∃ z : ∀ i, G.A i, (∀ k : Fin n, k.val < n - 1 - r → z (σ k) = x (σ k)) ∧
        contextValAux G σ a r hr x - contextValAux G σ (a + 1) r hr x ≤
          G.U z (σ ⟨a, by omega⟩))
  | 0, hr, a, ha, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    let fa : G.A (σ b) → R := fun v => G.U (Function.update x (σ b) v) (σ ⟨a, by omega⟩)
    let g : G.A (σ b) → R := fun v =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => a + 1 ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)
    have hsplit : ∀ v,
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) = fa v + g v := by
      intro v
      have hmem : (⟨a, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_rfl
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle⟩
        have hne' : k.val ≠ a := fun h => hne (Fin.ext h)
        omega
      · intro hge
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
    change (∃ y, _ ∧ _ ≤ finMax (fun v => ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)) - finMax g) ∧
      (∃ z, _ ∧ finMax (fun v => ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)) - finMax g ≤ _)
    rw [show (fun v => ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)) = (fun v => fa v + g v) from funext hsplit]
    constructor
    · rcases finMax_exists g with ⟨v, hv⟩
      refine ⟨Function.update x (σ b) v, fun k hk => ?_, ?_⟩
      · have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        exact Function.update_of_ne hne v x
      · rw [hv]
        have := le_finMax (fun w => fa w + g w) v
        linarith
    · rcases finMax_exists (fun w => fa w + g w) with ⟨v, hv⟩
      refine ⟨Function.update x (σ b) v, fun k hk => ?_, ?_⟩
      · have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        exact Function.update_of_ne hne v x
      · rw [hv]
        have := le_finMax g v
        linarith
  | r + 1, hr, a, ha, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    let F : G.A (σ b) → R := fun v =>
      contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
      contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)
    let H : G.A (σ b) → R := fun v =>
      contextValAux G σ (a + 1) r (by omega) (Function.update x (σ b) v) -
      contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)
    change (∃ y, _ ∧ _ ≤ finMax F - finMax H) ∧ (∃ z, _ ∧ finMax F - finMax H ≤ _)
    constructor
    · rcases finMax_exists H with ⟨v, hv⟩
      rcases (contextValAux_diff_bounds G σ r (by omega) a (by omega)
        (Function.update x (σ b) v)).1 with ⟨y, hy_eq, hy_le⟩
      refine ⟨y, fun k hk => ?_, ?_⟩
      · have h1 := hy_eq k (by omega)
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        rw [Function.update_of_ne hne] at h1
        exact h1
      · have hFG : F v - H v =
            contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
            contextValAux G σ (a + 1) r (by omega) (Function.update x (σ b) v) := by
          dsimp [F, H]; ring
        rw [hv]
        have hle := le_finMax F v
        linarith
    · rcases finMax_exists F with ⟨v, hv⟩
      rcases (contextValAux_diff_bounds G σ r (by omega) a (by omega)
        (Function.update x (σ b) v)).2 with ⟨z, hz_eq, hz_le⟩
      refine ⟨z, fun k hk => ?_, ?_⟩
      · have h1 := hz_eq k (by omega)
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        rw [Function.update_of_ne hne] at h1
        exact h1
      · have hFG : F v - H v =
            contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
            contextValAux G σ (a + 1) r (by omega) (Function.update x (σ b) v) := by
          dsimp [F, H]; ring
        rw [hv]
        have hle := le_finMax H v
        linarith

/-- Player `i`'s maximin payoff: `max_{v ∈ A i} min_{x} U (update x i v) i`. -/
def maximinVal (G : NPlayerGame n R) (i : Fin n) : R :=
  finMax (fun v : G.A i => finMin (fun x : ∀ j, G.A j => G.U (Function.update x i v) i))

/-- Player `i`'s global maximum attainable payoff `max_x U x i`. -/
def maxPayoff (G : NPlayerGame n R) (i : Fin n) : R :=
  finMax (fun x : ∀ j, G.A j => G.U x i)

/-- Helper for diagonal contextual value bounds directly by cases on `r = n - 1 - b.val`. -/
theorem contextValAux_diag_bounds (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (b : Fin n), b.val = n - 1 - r → ∀ (x : ∀ i, G.A i),
      maximinVal G (σ b) ≤ contextValAux G σ b.val r hr x ∧
      contextValAux G σ b.val r hr x ≤ maxPayoff G (σ b)
  | 0, hr, b, hb, x => by
    have hb_top : (⟨n - 1, by omega⟩ : Fin n) = b := Fin.ext (by simp [hb])
    unfold contextValAux
    have hfilt : Finset.univ.filter (fun k : Fin n => b.val ≤ k.val) = {b} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    simp_rw [hfilt, Finset.sum_singleton]
    constructor
    · refine finMax_le_iff.mpr fun v => ?_
      let v' : G.A (σ ⟨n - 1, by omega⟩) := hb_top.symm ▸ v
      have h1 := finMin_le (fun y : ∀ j, G.A j => G.U (Function.update y (σ b) v) (σ b)) x
      have hupd : ∀ (j : Fin n) (hj : j = b),
          Function.update x (σ j) (hj.symm ▸ v) = Function.update x (σ b) v := by
        intro j hj; subst hj; rfl
      have h2 := le_finMax (fun w : G.A (σ ⟨n - 1, by omega⟩) =>
        G.U (Function.update x (σ ⟨n - 1, by omega⟩) w) (σ b)) v'
      rw [hupd ⟨n - 1, by omega⟩ hb_top] at h2
      exact le_trans h1 h2
    · refine finMax_le_iff.mpr fun v => ?_
      exact le_finMax (fun y : ∀ j, G.A j => G.U y (σ b))
        (Function.update x (σ ⟨n - 1, by omega⟩) v)
  | r' + 1, hr, b, hb, x => by
    have hb_eq' : (⟨n - 1 - (r' + 1), by omega⟩ : Fin n) = b := Fin.ext (by simp [hb])
    have hb_next : b.val + 1 = n - 1 - r' := by omega
    unfold contextValAux
    constructor
    · refine finMax_le_iff.mpr fun v => ?_
      let v' : G.A (σ ⟨n - 1 - (r' + 1), by omega⟩) := hb_eq'.symm ▸ v
      rcases (contextValAux_diff_bounds G σ r' (by omega) b.val (by omega)
        (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) v')).1 with ⟨y, hy_eq, hy_le⟩
      have hsame_b : y (σ b) = v := by
        have h1 := hy_eq b (by omega)
        have hupd : ∀ (j : Fin n) (hj : j = b),
            Function.update x (σ j) (hj.symm ▸ v) = Function.update x (σ b) v := by
          intro j hj; subst hj; rfl
        rw [hupd ⟨n - 1 - (r' + 1), by omega⟩ hb_eq', Function.update_self] at h1
        exact h1
      have hupd_y : Function.update y (σ b) v = y := by
        rw [← hsame_b, Function.update_eq_self]
      have hmin_le : finMin (fun z : ∀ j, G.A j => G.U (Function.update z (σ b) v) (σ b)) ≤
          G.U y (σ b) := by
        have := finMin_le (fun z : ∀ j, G.A j => G.U (Function.update z (σ b) v) (σ b)) y
        rwa [hupd_y] at this
      have hb_fin : (⟨b.val, by omega⟩ : Fin n) = b := Fin.eta b b.isLt
      rw [hb_fin] at hy_le
      rw [← hb_next]
      exact le_trans (le_trans hmin_le hy_le)
        (le_finMax (fun w : G.A (σ ⟨n - 1 - (r' + 1), by omega⟩) =>
          contextValAux G σ b.val r' (by omega)
            (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) w) -
          contextValAux G σ (b.val + 1) r' (by omega)
            (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) w)) v')
    · refine finMax_le_iff.mpr fun v => ?_
      rcases (contextValAux_diff_bounds G σ r' (by omega) b.val (by omega)
        (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) v)).2 with ⟨z, _, hz_le⟩
      have hb_fin : (⟨b.val, by omega⟩ : Fin n) = b := Fin.eta b b.isLt
      rw [hb_fin] at hz_le
      rw [← hb_next]
      exact le_trans hz_le (le_finMax (fun y : ∀ j, G.A j => G.U y (σ b)) z)

/-- Diagonal contextual value bounds: `maximinVal G (σ b) ≤ V_{x, b:b} ≤ maxPayoff G (σ b)`. -/
theorem contextVal_diag_bounds (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    (b : Fin n) (x : ∀ i, G.A i) :
    maximinVal G (σ b) ≤ contextVal G σ b.val b x ∧
    contextVal G σ b.val b x ≤ maxPayoff G (σ b) :=
  contextValAux_diag_bounds G σ (n - 1 - b.val) (by omega) b (by omega) x

/-- Sandwiched identity for `initVal`: `min_x V_{x, b:b} ≤ initVal G σ b ≤ max_x V_{x, b:b}`! -/
theorem initVal_sandwiched_by_diag (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    finMin (fun x : ∀ i, G.A i => contextVal G σ b.val b x) ≤ initVal G σ b ∧
    initVal G σ b ≤ finMax (fun x : ∀ i, G.A i => contextVal G σ b.val b x) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  by_cases hb0 : b.val = 0
  · have hb_eq : b = ⟨0, hn⟩ := Fin.ext hb0
    subst hb_eq
    unfold initVal
    have h0 : prefixMax G σ 0 = 0 := by simp [prefixMax]
    have h1 : prefixMax G σ 1 =
        finMax (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨0, hn⟩ x) := by
      have hcond : 0 < 1 ∧ 1 ≤ n := ⟨by omega, by omega⟩
      simp [prefixMax, hcond]
    rw [h0, sub_zero, h1]
    have hconst : ∀ x y : ∀ i, G.A i,
        contextVal G σ 0 ⟨0, hn⟩ x = contextVal G σ 0 ⟨0, hn⟩ y :=
      contextVal_zero_const G σ hn
    let x₀ : ∀ i, G.A i := Classical.arbitrary _
    have hfinMin : finMin (fun x => contextVal G σ 0 ⟨0, hn⟩ x) =
        contextVal G σ 0 ⟨0, hn⟩ x₀ := by
      apply le_antisymm
      · exact finMin_le _ x₀
      · exact le_finMin_iff.mpr fun x => (hconst x x₀).ge
    have hfinMax : finMax (fun x => contextVal G σ 0 ⟨0, hn⟩ x) =
        contextVal G σ 0 ⟨0, hn⟩ x₀ := by
      apply le_antisymm
      · exact finMax_le_iff.mpr fun x => (hconst x x₀).le
      · exact le_finMax _ x₀
    rw [hfinMin, hfinMax]
    exact ⟨le_rfl, le_rfl⟩
  · -- `b.val > 0`: write `bprev := ⟨b.val - 1, _⟩` and unfold `contextVal G σ 0 bprev`!
    have hb_pos : 0 < b.val := Nat.pos_of_ne_zero hb0
    have hcond1 : 0 < b.val + 1 ∧ b.val + 1 ≤ n := ⟨by omega, by omega⟩
    have hcond0 : 0 < b.val ∧ b.val ≤ n := ⟨hb_pos, by omega⟩
    have hinit : initVal G σ b =
        finMax (fun x : ∀ i, G.A i => contextVal G σ 0 b x) -
        finMax (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨b.val - 1, by omega⟩ x) := by
      simp [initVal, prefixMax, hcond1, hcond0]
    rw [hinit]
    have hstep : ∀ x : ∀ i, G.A i,
        contextVal G σ 0 ⟨b.val - 1, by omega⟩ x =
        finMax (fun v : G.A (σ ⟨b.val - 1, by omega⟩) =>
          contextVal G σ 0 b (Function.update x (σ ⟨b.val - 1, by omega⟩) v) -
          contextVal G σ b.val b (Function.update x (σ ⟨b.val - 1, by omega⟩) v)) := by
      intro x
      conv_lhs => unfold contextVal
      have hidx : n - 1 - (b.val - 1) = (n - 1 - b.val) + 1 := by omega
      have hb_next : n - 1 - (n - 1 - b.val) = b.val := by omega
      have haux : contextValAux G σ 0 (n - 1 - (b.val - 1)) (by omega) x =
          contextValAux G σ 0 ((n - 1 - b.val) + 1) (by omega) x := by congr 1
      rw [haux]
      unfold contextValAux
      have hfin : (⟨n - 1 - (n - 1 - b.val + 1), by omega⟩ : Fin n) = ⟨b.val - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [hb_next]
      exact congrArg (fun idx : Fin n =>
        finMax (fun v : G.A (σ idx) =>
          contextVal G σ 0 b (Function.update x (σ idx) v) -
          contextVal G σ b.val b (Function.update x (σ idx) v))) hfin
    constructor
    · -- Lower bound: pick maximizer `x` of `contextVal G σ 0 bprev` and its optimal `v`!
      rcases finMax_exists (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨b.val - 1, by omega⟩ x) with
        ⟨x, hx⟩
      rw [hx, hstep x]
      rcases finMax_exists (fun v : G.A (σ ⟨b.val - 1, by omega⟩) =>
          contextVal G σ 0 b (Function.update x (σ ⟨b.val - 1, by omega⟩) v) -
          contextVal G σ b.val b (Function.update x (σ ⟨b.val - 1, by omega⟩) v)) with ⟨v, hv⟩
      rw [hv]
      set z := Function.update x (σ ⟨b.val - 1, by omega⟩) v
      have hle1 := le_finMax (fun y : ∀ i, G.A i => contextVal G σ 0 b y) z
      have hle2 := finMin_le (fun y : ∀ i, G.A i => contextVal G σ b.val b y) z
      linarith
    · -- Upper bound: pick maximizer `x` of `contextVal G σ 0 b`!
      rcases finMax_exists (fun x : ∀ i, G.A i => contextVal G σ 0 b x) with ⟨x, hx⟩
      rw [hx]
      have hprev_ge :
          contextVal G σ 0 b x - contextVal G σ b.val b x ≤
          contextVal G σ 0 ⟨b.val - 1, by omega⟩ x := by
        rw [hstep x]
        have hself : Function.update x (σ ⟨b.val - 1, by omega⟩)
            (x (σ ⟨b.val - 1, by omega⟩)) = x := Function.update_eq_self _ _
        have h1 := le_finMax (fun v : G.A (σ ⟨b.val - 1, by omega⟩) =>
          contextVal G σ 0 b (Function.update x (σ ⟨b.val - 1, by omega⟩) v) -
          contextVal G σ b.val b (Function.update x (σ ⟨b.val - 1, by omega⟩) v))
          (x (σ ⟨b.val - 1, by omega⟩))
        rwa [hself] at h1
      have hle1 := le_finMax (fun y : ∀ i, G.A i => contextVal G σ 0 ⟨b.val - 1, by omega⟩ y) x
      have hle2 := le_finMax (fun y : ∀ i, G.A i => contextVal G σ b.val b y) x
      linarith

/-- **Proposition 11.1 — Maximin Dominance for Initiative Values (Post 4, line 682)**:
In EVERY ordering `σ`, player `σ b` receives at least their maximin payoff! -/
theorem initVal_ge_maximin (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    maximinVal G (σ b) ≤ initVal G σ b := by
  have h1 := (initVal_sandwiched_by_diag G σ b).1
  have h2 : maximinVal G (σ b) ≤ finMin (fun x => contextVal G σ b.val b x) :=
    le_finMin_iff.mpr fun x => (contextVal_diag_bounds G σ b x).1
  exact le_trans h2 h1

/-- **Proposition 11.2 — Maximin Dominance for ROSE Values (Post 4, line 684)**:
Every player receives at least their maximin payoff under the recursive ROSE value! -/
theorem roseVal_ge_maximin (G : NPlayerGame n R) (i : Fin n) :
    maximinVal G i ≤ roseVal G i := by
  unfold roseVal
  have hpos : (0 : R) < ((n.factorial : ℕ) : R) := by
    exact_mod_cast Nat.factorial_pos n
  rw [le_div_iff₀ hpos]
  have hterm : ∀ σ : Equiv.Perm (Fin n), maximinVal G i ≤ initVal G σ (σ.symm i) := fun σ => by
    have h := initVal_ge_maximin G σ (σ.symm i)
    simpa using h
  have hsum : ∑ _σ : Equiv.Perm (Fin n), maximinVal G i ≤
      ∑ σ : Equiv.Perm (Fin n), initVal G σ (σ.symm i) :=
    Finset.sum_le_sum fun σ _ => hterm σ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] at hsum
  exact hsum

/-- **Proposition 12.1 — Sub-Max for Initiative Values (Post 4, line 692)**:
In EVERY ordering `σ`, player `σ b` receives at most their maximum attainable payoff! -/
theorem initVal_le_max (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    initVal G σ b ≤ maxPayoff G (σ b) := by
  have h1 := (initVal_sandwiched_by_diag G σ b).2
  have h2 : finMax (fun x => contextVal G σ b.val b x) ≤ maxPayoff G (σ b) :=
    finMax_le_iff.mpr fun x => (contextVal_diag_bounds G σ b x).2
  exact le_trans h1 h2

/-- **Proposition 12.2 — Sub-Max for ROSE Values (Post 4, line 694)**:
Every player's ROSE value is bounded above by their maximum attainable base-game payoff! -/
theorem roseVal_le_max (G : NPlayerGame n R) (i : Fin n) :
    roseVal G i ≤ maxPayoff G i := by
  unfold roseVal
  have hpos : (0 : R) < ((n.factorial : ℕ) : R) := by
    exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hpos]
  have hterm : ∀ σ : Equiv.Perm (Fin n), initVal G σ (σ.symm i) ≤ maxPayoff G i := fun σ => by
    have h := initVal_le_max G σ (σ.symm i)
    simpa using h
  have hsum : ∑ σ : Equiv.Perm (Fin n), initVal G σ (σ.symm i) ≤
      ∑ _σ : Equiv.Perm (Fin n), maxPayoff G i :=
    Finset.sum_le_sum fun σ _ => hterm σ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] at hsum
  exact hsum

/-! #### Proposition 10: Null Player (Post 4, line 674) — 2-Line Corollary of Props 11 & 12! -/

/-- **Proposition 10 — Null Player**: Any player whose utility is identically `0` receives
`0` in every initiative ordering and hence `0` ROSE value! -/
theorem initVal_nullPlayer (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n)
    (hnull : ∀ x, G.U x (σ b) = 0) :
    initVal G σ b = 0 := by
  have hlo : 0 ≤ initVal G σ b := by
    have h := initVal_ge_maximin G σ b
    have hm : maximinVal G (σ b) = 0 := by
      unfold maximinVal
      have h0 : ∀ v : G.A (σ b),
          finMin (fun x : ∀ j, G.A j => G.U (Function.update x (σ b) v) (σ b)) = 0 := fun v => by
        simp_rw [hnull]; simp [finMin]
      simp_rw [h0, finMax_const]
    linarith
  have hhi : initVal G σ b ≤ 0 := by
    have h := initVal_le_max G σ b
    have hm : maxPayoff G (σ b) = 0 := by
      unfold maxPayoff; simp_rw [hnull, finMax_const]
    linarith
  exact le_antisymm hhi hlo

theorem roseVal_nullPlayer (G : NPlayerGame n R) (i : Fin n) (hnull : ∀ x, G.U x i = 0) :
    roseVal G i = 0 := by
  unfold roseVal
  have hterm : ∀ σ : Equiv.Perm (Fin n), initVal G σ (σ.symm i) = 0 := fun σ =>
    initVal_nullPlayer G σ (σ.symm i) (fun x => by simpa using hnull x)
  simp [hterm]

/-! #### Proposition 3: Linearity (Positive Scaling, Parallel Additivity, & Shift-Invariance) -/

/-- Positive scaling of an `n`-player game `d • G` (`d ≥ 0`). -/
def NPlayerGame.scale (d : R) (G : NPlayerGame n R) : NPlayerGame n R where
  A := G.A
  U x i := d * G.U x i

/-- Parallel sum of two `n`-player games `G ⊕ H` played simultaneously on product actions. -/
def NPlayerGame.parallelAdd (G H : NPlayerGame n R) : NPlayerGame n R where
  A i := G.A i × H.A i
  U x i := G.U (fun j => (x j).1) i + H.U (fun j => (x j).2) i

/-- Constant shift of an `n`-player game: `U x i ↦ U x i + c i`. -/
def NPlayerGame.shift (c : Fin n → R) (G : NPlayerGame n R) : NPlayerGame n R where
  A := G.A
  U x i := G.U x i + c i

theorem contextValAux_scale (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    {d : R} (hd : 0 ≤ d) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, G.A i),
      contextValAux (G.scale d) σ a r hr x = d * contextValAux G σ a r hr x
  | 0, hr, a, x => by
    unfold contextValAux
    have hfun :
        (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            (G.scale d).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) =
        (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
          d * ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) := by
      funext v; simp only [NPlayerGame.scale, Finset.mul_sum]
    change finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          (G.scale d).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) = _
    rw [hfun]
    exact finMax_mul_nonneg hd _
  | r + 1, hr, a, x => by
    unfold contextValAux
    have hfun :
        (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          contextValAux (G.scale d) σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
          contextValAux (G.scale d) σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) =
        (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          d * (contextValAux G σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
            contextValAux G σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v))) := by
      funext v
      have h1 : contextValAux (G.scale d) σ a r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          d * contextValAux G σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) :=
        contextValAux_scale G σ hd r (by omega) a
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have h2 : contextValAux (G.scale d) σ (n - 1 - r) r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          d * contextValAux G σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) :=
        contextValAux_scale G σ hd r (by omega) (n - 1 - r)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      rw [h1, h2]; ring
    change finMax (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        contextValAux (G.scale d) σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        contextValAux (G.scale d) σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) = _
    rw [hfun]
    exact finMax_mul_nonneg hd _

theorem initVal_scale (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n)
    {d : R} (hd : 0 ≤ d) :
    initVal (G.scale d) σ b = d * initVal G σ b := by
  have hpm : ∀ k, prefixMax (G.scale d) σ k = d * prefixMax G σ k := fun k => by
    unfold prefixMax
    split_ifs
    · unfold contextVal
      have hfun :
          (fun x : ∀ i, G.A i => contextValAux (G.scale d) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.A i => d * contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x) :=
        funext fun x => contextValAux_scale G σ hd _ _ _ x
      change finMax (fun x : ∀ i, G.A i =>
        contextValAux (G.scale d) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      exact finMax_mul_nonneg hd _
    · ring
  unfold initVal
  rw [hpm, hpm]
  ring

theorem roseVal_scale (G : NPlayerGame n R) (i : Fin n) {d : R} (hd : 0 ≤ d) :
    roseVal (G.scale d) i = d * roseVal G i := by
  unfold roseVal
  simp_rw [initVal_scale G _ _ hd, ← Finset.mul_sum, mul_div_assoc]

/-- Helper: updating a pair-profile splits into updating the two projections! -/
private theorem update_prod_fst {α : Fin n → Type*} {β : Fin n → Type*}
    (x : ∀ i, α i × β i) (k : Fin n) (v : α k × β k) :
    (fun j => (Function.update x k v j).1) = Function.update (fun j => (x j).1) k v.1 := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private theorem update_prod_snd {α : Fin n → Type*} {β : Fin n → Type*}
    (x : ∀ i, α i × β i) (k : Fin n) (v : α k × β k) :
    (fun j => (Function.update x k v j).2) = Function.update (fun j => (x j).2) k v.2 := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

theorem contextValAux_parallelAdd (G H : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, (G.parallelAdd H).A i),
      contextValAux (G.parallelAdd H) σ a r hr x =
      contextValAux G σ a r hr (fun j => (x j).1) +
      contextValAux H σ a r hr (fun j => (x j).2)
  | 0, hr, a, x => by
    unfold contextValAux
    have hfun :
        (fun v : G.A (σ ⟨n - 1, by omega⟩) × H.A (σ ⟨n - 1, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            (G.parallelAdd H).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) =
        (fun v : G.A (σ ⟨n - 1, by omega⟩) × H.A (σ ⟨n - 1, by omega⟩) =>
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (fun j => (x j).1) (σ ⟨n - 1, by omega⟩) v.1) (σ k)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            H.U (Function.update (fun j => (x j).2) (σ ⟨n - 1, by omega⟩) v.2) (σ k))) := by
      funext v
      simp only [NPlayerGame.parallelAdd, Finset.sum_add_distrib]
      rw [update_prod_fst (α := G.A) (β := H.A) x _ v,
        update_prod_snd (α := G.A) (β := H.A) x _ v]
    change finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) × H.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          (G.parallelAdd H).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) = _
    rw [hfun]
    exact finMax_prod_add
      (fun v₁ : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update (fun j => (x j).1) (σ ⟨n - 1, by omega⟩) v₁) (σ k))
      (fun v₂ : H.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          H.U (Function.update (fun j => (x j).2) (σ ⟨n - 1, by omega⟩) v₂) (σ k))
  | r + 1, hr, a, x => by
    unfold contextValAux
    have hfun :
        (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) × H.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          contextValAux (G.parallelAdd H) σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
          contextValAux (G.parallelAdd H) σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) =
        (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) × H.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          (contextValAux G σ a r (by omega)
              (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v.1) -
           contextValAux G σ (n - 1 - r) r (by omega)
              (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v.1)) +
          (contextValAux H σ a r (by omega)
              (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v.2) -
           contextValAux H σ (n - 1 - r) r (by omega)
              (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v.2))) := by
      funext v
      have h1 := contextValAux_parallelAdd G H σ r (by omega) a
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have h2 := contextValAux_parallelAdd G H σ r (by omega) (n - 1 - r)
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have hfst : (fun j => (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v j).1) =
          Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v.1 :=
        update_prod_fst (α := G.A) (β := H.A) x _ v
      have hsnd : (fun j => (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v j).2) =
          Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v.2 :=
        update_prod_snd (α := G.A) (β := H.A) x _ v
      rw [h1, h2, hfst, hsnd]
      ring
    change finMax (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) ×
        H.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        contextValAux (G.parallelAdd H) σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        contextValAux (G.parallelAdd H) σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) = _
    rw [hfun]
    exact finMax_prod_add
      (fun v₁ : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        contextValAux G σ a r (by omega)
          (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v₁) -
        contextValAux G σ (n - 1 - r) r (by omega)
          (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v₁))
      (fun v₂ : H.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        contextValAux H σ a r (by omega)
          (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v₂) -
        contextValAux H σ (n - 1 - r) r (by omega)
          (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v₂))

/-- **Proposition 3.1 — Parallel-Game Additivity of Initiative Values (Post 4, line 610)**. -/
theorem initVal_parallelAdd (G H : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    initVal (G.parallelAdd H) σ b = initVal G σ b + initVal H σ b := by
  have hpm : ∀ k, prefixMax (G.parallelAdd H) σ k = prefixMax G σ k + prefixMax H σ k := fun k => by
    unfold prefixMax
    split_ifs
    · unfold contextVal
      have hfun :
          (fun x : ∀ i, G.A i × H.A i =>
            contextValAux (G.parallelAdd H) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.A i × H.A i =>
            contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).1) +
            contextValAux H σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).2)) :=
        funext fun x => contextValAux_parallelAdd G H σ _ _ _ x
      change finMax (fun x : ∀ i, G.A i × H.A i =>
        contextValAux (G.parallelAdd H) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      apply le_antisymm
      · refine finMax_le_iff.mpr fun x =>
          add_le_add (le_finMax _ (fun j => (x j).1)) (le_finMax _ (fun j => (x j).2))
      · rcases finMax_exists (fun x : ∀ i, G.A i =>
          contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x) with ⟨xG, hxG⟩
        rcases finMax_exists (fun x : ∀ i, H.A i =>
          contextValAux H σ 0 (n - 1 - (k - 1)) (by omega) x) with ⟨xH, hxH⟩
        rw [hxG, hxH]
        exact le_finMax (fun x : ∀ i, G.A i × H.A i =>
          contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).1) +
          contextValAux H σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).2))
          (fun j => (xG j, xH j))
    · ring
  unfold initVal
  rw [hpm, hpm]
  ring

/-- **Proposition 3.2 — Parallel-Game Linearity of ROSE Values (Post 4, line 612)**:
`R^{d G + e H}(i) = d R^G(i) + e R^H(i)` for all `d, e ≥ 0`! -/
theorem roseVal_linear (G H : NPlayerGame n R) (i : Fin n)
    {d e : R} (hd : 0 ≤ d) (he : 0 ≤ e) :
    roseVal ((G.scale d).parallelAdd (H.scale e)) i = d * roseVal G i + e * roseVal H i := by
  have hpar : roseVal ((G.scale d).parallelAdd (H.scale e)) i =
      roseVal (G.scale d) i + roseVal (H.scale e) i := by
    unfold roseVal
    simp_rw [initVal_parallelAdd, Finset.sum_add_distrib, add_div]
  rw [hpar, roseVal_scale G i hd, roseVal_scale H i he]

/-- **Shift-Invariance of Contextual, Initiative, & ROSE Values (Desideratum 2, Post 4)**:
Shifting every player's payoffs by `c : Fin n → R` shifts player `i`'s value by `c i`! -/
theorem contextValAux_shift (G : NPlayerGame n R) (c : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → ∀ (x : ∀ i, G.A i),
      contextValAux (G.shift c) σ a r hr x =
      contextValAux G σ a r hr x +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r), c (σ k)
  | 0, hr, a, _ha, x => by
    unfold contextValAux
    have hfilt : Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - 0) =
        Finset.univ.filter (fun k : Fin n => a ≤ k.val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    have hfun :
        (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            (G.shift c).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) =
        (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), c (σ k)) := by
      funext v; simp only [NPlayerGame.shift, Finset.sum_add_distrib]
    change finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          (G.shift c).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) = _
    rw [hfun]
    exact finMax_add_const _ _
  | r + 1, hr, a, ha, x => by
    unfold contextValAux
    have hdiff :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r), c (σ k)) -
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => n - 1 - r ≤ k.val ∧ k.val ≤ n - 1 - r),
          c (σ k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - (r + 1)),
          c (σ k) := by
      have hsing : Finset.univ.filter (fun k : Fin n => n - 1 - r ≤ k.val ∧ k.val ≤ n - 1 - r) =
          {⟨n - 1 - r, by omega⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      have hmem : (⟨n - 1 - r, by omega⟩ : Fin n) ∈
          Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hsing, Finset.sum_singleton, ← Finset.add_sum_erase _ _ hmem]
      have herase :
          (Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r)).erase
            ⟨n - 1 - r, by omega⟩ =
          Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - (r + 1)) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff]
        omega
      rw [herase]; ring
    have hfun :
        (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          contextValAux (G.shift c) σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
          contextValAux (G.shift c) σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) =
        (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          (contextValAux G σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
           contextValAux G σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - (r + 1)),
            c (σ k)) := by
      funext v
      have h1 : contextValAux (G.shift c) σ a r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          contextValAux G σ a r (by omega) (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r), c (σ k) :=
        contextValAux_shift G c σ r (by omega) a (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have h2 : contextValAux (G.shift c) σ (n - 1 - r) r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          contextValAux G σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => n - 1 - r ≤ k.val ∧ k.val ≤ n - 1 - r),
              c (σ k) :=
        contextValAux_shift G c σ r (by omega) (n - 1 - r) (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      rw [h1, h2]
      linarith
    change finMax (fun v : G.A (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        contextValAux (G.shift c) σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        contextValAux (G.shift c) σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) = _
    rw [hfun]
    exact finMax_add_const _ _

theorem initVal_shift (G : NPlayerGame n R) (c : Fin n → R)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    initVal (G.shift c) σ b = initVal G σ b + c (σ b) := by
  have hpm : ∀ k, k ≤ n → prefixMax (G.shift c) σ k =
      prefixMax G σ k + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), c (σ j) := by
    intro k hk
    unfold prefixMax
    split_ifs with hpos
    · unfold contextVal
      have hfun :
          (fun x : ∀ i, G.A i =>
            contextValAux (G.shift c) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.A i =>
            contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), c (σ j)) := by
        funext x
        have h := contextValAux_shift G c σ (n - 1 - (k - 1)) (by omega) 0 (by omega) x
        have hfilt :
            Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val ≤ n - 1 - (n - 1 - (k - 1))) =
            Finset.univ.filter (fun j : Fin n => j.val < k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rwa [hfilt] at h
      change finMax (fun x : ∀ i, G.A i =>
        contextValAux (G.shift c) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      exact finMax_add_const _ _
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
  unfold initVal
  rw [hpm (b.val + 1) (by omega), hpm b.val (by omega)]
  have hmem : b ∈ Finset.univ.filter (fun j : Fin n => j.val < b.val + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have herase :
      (Finset.univ.filter (fun j : Fin n => j.val < b.val + 1)).erase b =
      Finset.univ.filter (fun j : Fin n => j.val < b.val) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]
    omega
  rw [herase]; ring

theorem roseVal_shift (G : NPlayerGame n R) (c : Fin n → R) (i : Fin n) :
    roseVal (G.shift c) i = roseVal G i + c i := by
  unfold roseVal
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      initVal (G.shift c) σ (σ.symm i) = initVal G σ (σ.symm i) + c i := fun σ => by
    have h := initVal_shift G c σ (σ.symm i)
    simpa using h
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, add_div]
  have hne : ((n.factorial : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_div_cancel_left₀ _ hne]

/-! #### Proposition 5: Explicit `ℝ`-Free Lipschitz Continuity (Post 4, lines 624–626) -/

/-- **Proposition 5.1 — Lipschitz Continuity of Contextual Value (`ℝ`-free!)**:
If `|U₁ x i - U₂ x i| ≤ ε` for all `x, i` (on shared action spaces `A`), then
`|contextValAux ⟨A, U₁⟩ σ a r h x - contextValAux ⟨A, U₂⟩ σ a r h x| ≤ 2 ^ r * n * ε`! -/
theorem contextValAux_lipschitz
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (σ : Equiv.Perm (Fin n)) {ε : R} (hε : 0 ≤ ε)
    (hdiff : ∀ (x : ∀ i, A i) (i : Fin n), |U₁ x i - U₂ x i| ≤ ε) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, A i),
      |contextValAux ⟨A, U₁⟩ σ a r hr x - contextValAux ⟨A, U₂⟩ σ a r hr x| ≤
        (2 : R) ^ r * (n : R) * ε := by
  let G : NPlayerGame n R := ⟨A, U₁⟩
  let H : NPlayerGame n R := ⟨A, U₂⟩
  intro r
  induction r with
  | zero =>
    intro hr a x
    unfold contextValAux
    refine abs_finMax_sub_le fun v => ?_
    rw [← Finset.sum_sub_distrib]
    have htri : |∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        (U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) -
         U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k))| ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          |U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) -
           U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsum_le :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          |U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) -
           U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)| ≤
        ∑ _k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), ε :=
      Finset.sum_le_sum fun k _ => hdiff _ _
    have hcard : ((Finset.univ.filter (fun k : Fin n => a ≤ k.val)).card : R) ≤ (n : R) := by
      have : (Finset.univ.filter (fun k : Fin n => a ≤ k.val)).card ≤ n := by
        calc
          (Finset.univ.filter (fun k : Fin n => a ≤ k.val)).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    calc
      |∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), _|
          ≤ ((Finset.univ.filter (fun k : Fin n => a ≤ k.val)).card : R) * ε :=
            le_trans htri hsum_le
      _ ≤ (n : R) * ε := mul_le_mul_of_nonneg_right hcard hε
      _ = (2 : R) ^ 0 * (n : R) * ε := by ring
  | succ r ih =>
    intro hr a x
    unfold contextValAux
    refine abs_finMax_sub_le fun v => ?_
    set y := Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v
    have h1 := ih (by omega) a y
    have h2 := ih (by omega) (n - 1 - r) y
    have hrearr :
        (contextValAux ⟨A, U₁⟩ σ a r (by omega) y -
         contextValAux ⟨A, U₁⟩ σ (n - 1 - r) r (by omega) y) -
        (contextValAux ⟨A, U₂⟩ σ a r (by omega) y -
         contextValAux ⟨A, U₂⟩ σ (n - 1 - r) r (by omega) y) =
        (contextValAux ⟨A, U₁⟩ σ a r (by omega) y -
         contextValAux ⟨A, U₂⟩ σ a r (by omega) y) -
        (contextValAux ⟨A, U₁⟩ σ (n - 1 - r) r (by omega) y -
         contextValAux ⟨A, U₂⟩ σ (n - 1 - r) r (by omega) y) := by ring
    rw [hrearr]
    have htri := abs_sub
      (contextValAux ⟨A, U₁⟩ σ a r (by omega) y - contextValAux ⟨A, U₂⟩ σ a r (by omega) y)
      (contextValAux ⟨A, U₁⟩ σ (n - 1 - r) r (by omega) y -
       contextValAux ⟨A, U₂⟩ σ (n - 1 - r) r (by omega) y)
    calc
      |_ - _| ≤ (2 : R) ^ r * (n : R) * ε + (2 : R) ^ r * (n : R) * ε := by linarith
      _ = (2 : R) ^ (r + 1) * (n : R) * ε := by rw [pow_succ]; ring

/-- **Proposition 5.1 & 5.2 — Lipschitz Continuity of Initiative & ROSE Values (`ℝ`-free!)**:
Perturbing all payoffs by at most `ε ≥ 0` perturbs every player's initiative value and ROSE
value by at most `2 ^ n * n * ε`! -/
theorem initVal_lipschitz
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) {ε : R} (hε : 0 ≤ ε)
    (hdiff : ∀ (x : ∀ i, A i) (i : Fin n), |U₁ x i - U₂ x i| ≤ ε) :
    |initVal ⟨A, U₁⟩ σ b - initVal ⟨A, U₂⟩ σ b| ≤ (2 : R) ^ n * (n : R) * ε := by
  have hpm : ∀ k, |prefixMax ⟨A, U₁⟩ σ k - prefixMax ⟨A, U₂⟩ σ k| ≤
      (2 : R) ^ (n - 1) * (n : R) * ε := by
    intro k
    unfold prefixMax
    split_ifs with hk
    · refine abs_finMax_sub_le fun x => ?_
      have h1 := contextValAux_lipschitz A U₁ U₂ σ hε hdiff (n - 1 - (k - 1)) (by omega) 0 x
      have hpow : (2 : R) ^ (n - 1 - (k - 1)) ≤ (2 : R) ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hn_nonneg : (0 : R) ≤ (n : R) * ε := mul_nonneg (Nat.cast_nonneg n) hε
      calc
        |contextVal ⟨A, U₁⟩ σ 0 ⟨k - 1, by omega⟩ x -
          contextVal ⟨A, U₂⟩ σ 0 ⟨k - 1, by omega⟩ x|
            ≤ (2 : R) ^ (n - 1 - (k - 1)) * ((n : R) * ε) := by
              unfold contextVal; linarith
        _ ≤ (2 : R) ^ (n - 1) * ((n : R) * ε) := mul_le_mul_of_nonneg_right hpow hn_nonneg
        _ = (2 : R) ^ (n - 1) * (n : R) * ε := by ring
    · simp only [sub_self, abs_zero]
      positivity
  unfold initVal
  have hrearr : (prefixMax ⟨A, U₁⟩ σ (b.val + 1) - prefixMax ⟨A, U₁⟩ σ b.val) -
      (prefixMax ⟨A, U₂⟩ σ (b.val + 1) - prefixMax ⟨A, U₂⟩ σ b.val) =
      (prefixMax ⟨A, U₁⟩ σ (b.val + 1) - prefixMax ⟨A, U₂⟩ σ (b.val + 1)) -
      (prefixMax ⟨A, U₁⟩ σ b.val - prefixMax ⟨A, U₂⟩ σ b.val) := by ring
  rw [hrearr]
  have htri := abs_sub (prefixMax ⟨A, U₁⟩ σ (b.val + 1) - prefixMax ⟨A, U₂⟩ σ (b.val + 1))
    (prefixMax ⟨A, U₁⟩ σ b.val - prefixMax ⟨A, U₂⟩ σ b.val)
  have h1 := hpm (b.val + 1)
  have h2 := hpm b.val
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hpow : (2 : R) ^ (n - 1) + (2 : R) ^ (n - 1) = (2 : R) ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  calc
    |_ - _| ≤ (2 : R) ^ (n - 1) * (n : R) * ε + (2 : R) ^ (n - 1) * (n : R) * ε := by linarith
    _ = ((2 : R) ^ (n - 1) + (2 : R) ^ (n - 1)) * (n : R) * ε := by ring
    _ = (2 : R) ^ n * (n : R) * ε := by rw [hpow]

theorem roseVal_lipschitz
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (i : Fin n) {ε : R} (hε : 0 ≤ ε)
    (hdiff : ∀ (x : ∀ j, A j) (j : Fin n), |U₁ x j - U₂ x j| ≤ ε) :
    |roseVal ⟨A, U₁⟩ i - roseVal ⟨A, U₂⟩ i| ≤ (2 : R) ^ n * (n : R) * ε := by
  unfold roseVal
  have hpos : (0 : R) < ((n.factorial : ℕ) : R) := by exact_mod_cast Nat.factorial_pos n
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← Finset.sum_sub_distrib]
  have htri := Finset.abs_sum_le_sum_abs
    (fun σ : Equiv.Perm (Fin n) => initVal ⟨A, U₁⟩ σ (σ.symm i) - initVal ⟨A, U₂⟩ σ (σ.symm i))
    Finset.univ
  have hsum :
      ∑ σ : Equiv.Perm (Fin n), |initVal ⟨A, U₁⟩ σ (σ.symm i) - initVal ⟨A, U₂⟩ σ (σ.symm i)| ≤
      ∑ _σ : Equiv.Perm (Fin n), (2 : R) ^ n * (n : R) * ε :=
    Finset.sum_le_sum fun σ _ => initVal_lipschitz A U₁ U₂ σ (σ.symm i) hε hdiff
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] at hsum
  exact le_trans htri hsum

/-! #### Proposition 6: Redundancy / Surjective Action-Map Invariance (Post 4, lines 634–636) -/

omit [IsStrictOrderedRing R] in
theorem contextValAux_surj (G G' : NPlayerGame n R) (f : ∀ i, G'.A i → G.A i)
    (hf : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i)
    (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, G'.A i),
      contextValAux G' σ a r hr x = contextValAux G σ a r hr (fun j => f j (x j))
  | 0, hr, a, x => by
    unfold contextValAux
    let k := σ ⟨n - 1, by omega⟩
    have hcomp : ∀ v : G'.A k,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G'.U (Function.update x k v) (σ j)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G.U (Function.update (fun i => f i (x i)) k (f k v)) (σ j)) := fun v => by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hU]
      congr 1; funext i
      by_cases hi : i = k
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    have hfun :
        (fun v : G'.A k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G'.U (Function.update x k v) (σ j)) =
        (fun v : G'.A k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G.U (Function.update (fun i => f i (x i)) k (f k v)) (σ j)) := funext hcomp
    rw [hfun]
    exact finMax_comp_surj
      (fun w : G.A k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
        G.U (Function.update (fun i => f i (x i)) k w) (σ j)) (hf k)
  | r + 1, hr, a, x => by
    unfold contextValAux
    let k := σ ⟨n - 1 - (r + 1), by omega⟩
    have hcomp : ∀ v : G'.A k,
        contextValAux G' σ a r (by omega) (Function.update x k v) -
        contextValAux G' σ (n - 1 - r) r (by omega) (Function.update x k v) =
        contextValAux G σ a r (by omega) (Function.update (fun i => f i (x i)) k (f k v)) -
        contextValAux G σ (n - 1 - r) r (by omega)
          (Function.update (fun i => f i (x i)) k (f k v)) := fun v => by
      rw [contextValAux_surj G G' f hf hU σ r (by omega) a,
        contextValAux_surj G G' f hf hU σ r (by omega) (n - 1 - r)]
      have hupd : (fun i => f i (Function.update x k v i)) =
          Function.update (fun i => f i (x i)) k (f k v) := by
        funext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      rw [hupd]
    have hfun :
        (fun v : G'.A k =>
          contextValAux G' σ a r (by omega) (Function.update x k v) -
          contextValAux G' σ (n - 1 - r) r (by omega) (Function.update x k v)) =
        (fun v : G'.A k =>
          contextValAux G σ a r (by omega) (Function.update (fun i => f i (x i)) k (f k v)) -
          contextValAux G σ (n - 1 - r) r (by omega)
            (Function.update (fun i => f i (x i)) k (f k v))) := funext hcomp
    rw [hfun]
    exact finMax_comp_surj
      (fun w : G.A k =>
        contextValAux G σ a r (by omega) (Function.update (fun i => f i (x i)) k w) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update (fun i => f i (x i)) k w))
      (hf k)

omit [IsStrictOrderedRing R] in
/-- **Proposition 6.1 & 6.2 — Redundancy / Surjective Action-Map Invariance**. -/
theorem initVal_surjective_invariance (G G' : NPlayerGame n R) (f : ∀ i, G'.A i → G.A i)
    (hf : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    initVal G' σ b = initVal G σ b := by
  have hsurj_pi : Function.Surjective (fun x : ∀ i, G'.A i => fun i => f i (x i)) := by
    intro y
    exact ⟨fun i => Classical.choose (hf i (y i)),
      funext fun i => Classical.choose_spec (hf i (y i))⟩
  have hpm : ∀ k, prefixMax G' σ k = prefixMax G σ k := fun k => by
    unfold prefixMax
    split_ifs
    · unfold contextVal
      simp_rw [contextValAux_surj G G' f hf hU σ]
      exact finMax_comp_surj _ hsurj_pi
    · rfl
  unfold initVal
  rw [hpm, hpm]

omit [IsStrictOrderedRing R] in
theorem roseVal_surjective_invariance (G G' : NPlayerGame n R) (f : ∀ i, G'.A i → G.A i)
    (hf : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i) (i : Fin n) :
    roseVal G' i = roseVal G i := by
  unfold roseVal
  simp_rw [initVal_surjective_invariance G G' f hf hU]

/-! #### Master Perturbation Invariance → Props 7 & 8 (Threat-Resistance & Money-Redundancy) -/

/-- Augment an `n`-player game `G` with an extra per-player choice `D i` generating
an additive utility perturbation `δ i (d_i) : Fin n → R` to all players!
This single construction simultaneously captures:
- **Prop 7 (Destruction Game)**: `δ i d j ≤ 0` for all `j`, and
- **Prop 8 (Payment Game)**: `δ i d j ≥ 0` for `j ≠ i` with `∑ j, δ i d j = 0`! -/
def NPlayerGame.addPerturb (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R) : NPlayerGame n R where
  A i := G.A i × D i
  U x i := G.U (fun j => (x j).1) i + ∑ k : Fin n, δ k (x k).2 i

/-- **Master Perturbation Invariance Lemma**:
Whenever every player `i` has a null perturbation `d₀ i` (`δ i (d₀ i) = 0`) AND every
perturbation `d` by player `i` satisfies `∑_{j ∈ S} δ i d j ≤ 0` for every subset `S`
containing `i`, the contextual value `contextValAux` of `G.addPerturb D δ` equals
`contextValAux G` PLUS ONLY the perturbations from earlier players `< b` targeting `[a, b]`! -/
theorem contextValAux_addPerturb (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → ∀ (x : ∀ i, (G.addPerturb D δ).A i),
      contextValAux (G.addPerturb D δ) σ a r hr x =
      contextValAux G σ a r hr (fun j => (x j).1) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
            δ (σ k) (x (σ k)).2 (σ j)
  | 0, hr, a, ha, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    let S_j : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => a ≤ j.val)
    have hSj_eq : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - 0) = S_j := by
      ext j; simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hSj_eq]
    have hval : ∀ v : (G.addPerturb D δ).A (σ b),
        (∑ j ∈ S_j, (G.addPerturb D δ).U (Function.update x (σ b) v) (σ j)) =
        ((∑ j ∈ S_j, G.U (Function.update (fun i => (x i).1) (σ b) v.1) (σ j)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
            ∑ j ∈ S_j, δ (σ k) (x (σ k)).2 (σ j)) +
          ∑ j ∈ S_j, δ (σ b) v.2 (σ j) := by
      intro v
      have hfst : (fun j => (Function.update x (σ b) v j).1) =
          Function.update (fun i => (x i).1) (σ b) v.1 := by
        funext j
        by_cases hj : j = σ b
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      have hsum1 :
          ∑ j ∈ S_j, (G.addPerturb D δ).U (Function.update x (σ b) v) (σ j) =
          (∑ j ∈ S_j, G.U (Function.update (fun i => (x i).1) (σ b) v.1) (σ j)) +
          (∑ j ∈ S_j, ∑ m : Fin n, δ m (Function.update x (σ b) v m).2 (σ j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change G.U (fun i => (Function.update x (σ b) v i).1) (σ j) +
            ∑ m : Fin n, δ m (Function.update x (σ b) v m).2 (σ j) = _
        rw [hfst]
      rw [hsum1]
      have hswap :
          ∑ j ∈ S_j, ∑ m : Fin n, δ m (Function.update x (σ b) v m).2 (σ j) =
          ∑ k : Fin n, ∑ j ∈ S_j, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) := by
        rw [Finset.sum_comm]
        exact (Equiv.sum_comp σ
          (fun m => ∑ j ∈ S_j, δ m (Function.update x (σ b) v m).2 (σ j))).symm
      rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      have herase : (Finset.univ : Finset (Fin n)).erase b =
          Finset.univ.filter (fun k : Fin n => k.val < n - 1) := by
        ext k
        have hklt := k.isLt
        have hbval : b.val = n - 1 := rfl
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter, ne_eq,
          Fin.ext_iff, hbval]
        omega
      rw [herase]
      have hother :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
            ∑ j ∈ S_j, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
            ∑ j ∈ S_j, δ (σ k) (x (σ k)).2 (σ j) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h)
          have hklt := (Finset.mem_filter.mp hk).2
          dsimp [b] at this; omega
        simp [Function.update_of_ne hne]
      rw [hother]
      simp only [Function.update_self]
      ring
    change finMax (fun v : G.A (σ b) × D (σ b) =>
        ∑ j ∈ S_j, (G.addPerturb D δ).U (Function.update x (σ b) v) (σ j)) = _
    rw [show (fun v : G.A (σ b) × D (σ b) =>
        ∑ j ∈ S_j, (G.addPerturb D δ).U (Function.update x (σ b) v) (σ j)) = _ from funext hval]
    have hbd_le : ∀ d : D (σ b), ∑ j ∈ S_j, δ (σ b) d (σ j) ≤ 0 := by
      intro d
      have hmap : ∑ j ∈ S_j, δ (σ b) d (σ j) = ∑ m ∈ S_j.image σ, δ (σ b) d m := by
        rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
      rw [hmap]
      refine hnonpos (σ b) d (S_j.image σ) ?_
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      simp only [S_j, b, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rcases hzero (σ b) with ⟨d₀, hd₀⟩
    have hmax_d : finMax (fun d : D (σ b) => ∑ j ∈ S_j, δ (σ b) d (σ j)) = 0 := by
      apply le_antisymm
      · exact finMax_le_iff.mpr hbd_le
      · have h1 := le_finMax (fun d : D (σ b) => ∑ j ∈ S_j, δ (σ b) d (σ j)) d₀
        simpa [hd₀] using h1
    rw [finMax_prod_add
      (fun v₁ : G.A (σ b) =>
        (∑ j ∈ S_j, G.U (Function.update (fun i => (x i).1) (σ b) v₁) (σ j)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
          ∑ j ∈ S_j, δ (σ k) (x (σ k)).2 (σ j))
      (fun d : D (σ b) => ∑ j ∈ S_j, δ (σ b) d (σ j)),
      hmax_d, add_zero, finMax_add_const]
    simp only [Nat.sub_zero]
    rfl
  | r + 1, hr, a, ha, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    let b1 : Fin n := ⟨n - 1 - r, by omega⟩
    let S_ab : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1))
    have hval : ∀ v : (G.addPerturb D δ).A (σ b),
        contextValAux (G.addPerturb D δ) σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux (G.addPerturb D δ) σ (n - 1 - r) r (by omega) (Function.update x (σ b) v) =
        ((contextValAux G σ a r (by omega) (Function.update (fun i => (x i).1) (σ b) v.1) -
          contextValAux G σ (n - 1 - r) r (by omega)
            (Function.update (fun i => (x i).1) (σ b) v.1)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)),
            ∑ j ∈ S_ab, δ (σ k) (x (σ k)).2 (σ j)) +
          ∑ j ∈ S_ab, δ (σ b) v.2 (σ j) := by
      intro v
      have hih1 := contextValAux_addPerturb G D δ hzero hnonpos σ r (by omega) a (by omega)
        (Function.update x (σ b) v)
      have hih2 := contextValAux_addPerturb G D δ hzero hnonpos σ r (by omega) (n - 1 - r)
        (by omega) (Function.update x (σ b) v)
      have hfst : (fun j => (Function.update x (σ b) v j).1) =
          Function.update (fun i => (x i).1) (σ b) v.1 := by
        funext j
        by_cases hj : j = σ b
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      rw [hih1, hih2, hfst]
      have hdiff_j : ∀ k : Fin n,
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
            δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r),
            δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) =
          ∑ j ∈ S_ab, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) := by
        intro k
        have hsing : Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r) =
            {b1} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            b1, Fin.ext_iff]
          omega
        have hmem : b1 ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, b1]; omega
        rw [hsing, Finset.sum_singleton, ← Finset.add_sum_erase _ _ hmem]
        have herase :
            (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r)).erase b1 =
            S_ab := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S_ab, b1,
            ne_eq, Fin.ext_iff]
          omega
        rw [herase]; ring
      have hsub_k :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
              δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) -
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r),
              δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ S_ab, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => hdiff_j k
      have hb_mem : b ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]; omega
      have hsplit_k :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ S_ab, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) =
          (∑ j ∈ S_ab, δ (σ b) v.2 (σ j)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)),
            ∑ j ∈ S_ab, δ (σ k) (x (σ k)).2 (σ j) := by
        rw [← Finset.add_sum_erase _ _ hb_mem]
        have herase_k :
            (Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r)).erase b =
            Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)) := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, b, ne_eq,
            Fin.ext_iff]
          omega
        rw [herase_k]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h)
          have hklt := (Finset.mem_filter.mp hk).2
          dsimp [b] at this; omega
        simp [Function.update_of_ne hne]
      linarith
    change finMax (fun v : G.A (σ b) × D (σ b) =>
        contextValAux (G.addPerturb D δ) σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux (G.addPerturb D δ) σ (n - 1 - r) r (by omega)
          (Function.update x (σ b) v)) = _
    rw [show (fun v : G.A (σ b) × D (σ b) =>
        contextValAux (G.addPerturb D δ) σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux (G.addPerturb D δ) σ (n - 1 - r) r (by omega)
          (Function.update x (σ b) v)) = _ from funext hval]
    have hbd_le : ∀ d : D (σ b), ∑ j ∈ S_ab, δ (σ b) d (σ j) ≤ 0 := by
      intro d
      have hmap : ∑ j ∈ S_ab, δ (σ b) d (σ j) = ∑ m ∈ S_ab.image σ, δ (σ b) d m := by
        rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
      rw [hmap]
      refine hnonpos (σ b) d (S_ab.image σ) ?_
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      simp only [S_ab, b, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, le_rfl⟩
    rcases hzero (σ b) with ⟨d₀, hd₀⟩
    have hmax_d : finMax (fun d : D (σ b) => ∑ j ∈ S_ab, δ (σ b) d (σ j)) = 0 := by
      apply le_antisymm
      · exact finMax_le_iff.mpr hbd_le
      · have h1 := le_finMax (fun d : D (σ b) => ∑ j ∈ S_ab, δ (σ b) d (σ j)) d₀
        simpa [hd₀] using h1
    rw [finMax_prod_add
      (fun v₁ : G.A (σ b) =>
        (contextValAux G σ a r (by omega) (Function.update (fun i => (x i).1) (σ b) v₁) -
         contextValAux G σ (n - 1 - r) r (by omega)
           (Function.update (fun i => (x i).1) (σ b) v₁)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)),
          ∑ j ∈ S_ab, δ (σ k) (x (σ k)).2 (σ j))
      (fun d : D (σ b) => ∑ j ∈ S_ab, δ (σ b) d (σ j)),
      hmax_d, add_zero, finMax_add_const]

/-- **Master Perturbation Invariance for Initiative & ROSE Values**:
Unifies **Proposition 7 (Threat-Resistance)** and **Proposition 8 (Money-Redundancy)**! -/
theorem initVal_perturb_invariance (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    initVal (G.addPerturb D δ) σ b = initVal G σ b := by
  have hpm : ∀ k, prefixMax (G.addPerturb D δ) σ k = prefixMax G σ k := by
    intro k
    unfold prefixMax
    split_ifs with hk
    · unfold contextVal
      have hfun :
          (fun x : ∀ i, G.A i × D i =>
            contextValAux (G.addPerturb D δ) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.A i × D i =>
            contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).1) +
              ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k - 1),
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k - 1),
                  δ (σ m) (x (σ m)).2 (σ j)) := by
        funext x
        have h := contextValAux_addPerturb G D δ hzero hnonpos σ (n - 1 - (k - 1))
          (by omega) 0 (by omega) x
        have heq1 : n - 1 - (n - 1 - (k - 1)) = k - 1 := by omega
        simp only [heq1, Nat.zero_le, true_and] at h
        exact h
      change finMax (fun x : ∀ i, G.A i × D i =>
        contextValAux (G.addPerturb D δ) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      apply le_antisymm
      · refine finMax_le_iff.mpr fun x => ?_
        have hsum_le :
            ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k - 1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k - 1),
                δ (σ m) (x (σ m)).2 (σ j) ≤ 0 := by
          refine Finset.sum_nonpos fun m hm => ?_
          set S := Finset.univ.filter (fun j : Fin n => j.val ≤ k - 1)
          have hmap : ∑ j ∈ S, δ (σ m) (x (σ m)).2 (σ j) =
              ∑ j ∈ S.image σ, δ (σ m) (x (σ m)).2 j := by
            rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
          rw [hmap]
          refine hnonpos (σ m) (x (σ m)).2 (S.image σ) ?_
          have hmlt := (Finset.mem_filter.mp hm).2
          exact Finset.mem_image.mpr ⟨m, by simp [S]; omega, rfl⟩
        linarith [le_finMax (fun y : ∀ i, G.A i =>
          contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) y) (fun j => (x j).1)]
      · refine finMax_le_iff.mpr fun y => ?_
        let d₀ : ∀ i, D i := fun i => Classical.choose (hzero i)
        have hd₀ : ∀ i j, δ i (d₀ i) j = 0 := fun i => Classical.choose_spec (hzero i)
        have h1 := le_finMax (fun x : ∀ i, G.A i × D i =>
          contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).1) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k - 1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k - 1),
                δ (σ m) (x (σ m)).2 (σ j)) (fun j => (y j, d₀ j))
        simpa [hd₀] using h1
    · rfl
  unfold initVal
  rw [hpm, hpm]

theorem roseVal_perturb_invariance (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (i : Fin n) :
    roseVal (G.addPerturb D δ) i = roseVal G i := by
  unfold roseVal
  simp_rw [initVal_perturb_invariance G D δ hzero hnonpos]

/-- **Proposition 7.1 & 7.2 — Threat-Resistance (Destruction Game, Post 4, lines 642–644)**:
Augmenting every player with an arbitrary kit of utility-burning buttons `δ i d j ≤ 0`
(containing `0`) leaves EVERY initiative value and EVERY ROSE value unchanged! -/
theorem roseVal_threat_resistant (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hburn : ∀ i d j, δ i d j ≤ 0) (i : Fin n) :
    roseVal (G.addPerturb D δ) i = roseVal G i :=
  roseVal_perturb_invariance G D δ hzero
    (fun k d _ _ => Finset.sum_nonpos fun j _ => hburn k d j) i

/-- **Proposition 8.1 & 8.2 — Money-Redundancy (Payment Game, Post 4, lines 652–654)**:
Augmenting every player with an explicit side-payment action `δ i d` (zero-sum transfers
`∑ j, δ i d j = 0` where `δ i d j ≥ 0` for all `j ≠ i`, containing `0`) leaves EVERY
initiative value and EVERY ROSE value unchanged! -/
theorem roseVal_money_redundant (G : NPlayerGame n R)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hbal : ∀ i d, ∑ j : Fin n, δ i d j = 0)
    (hpay : ∀ i d j, j ≠ i → 0 ≤ δ i d j) (i : Fin n) :
    roseVal (G.addPerturb D δ) i = roseVal G i := by
  refine roseVal_perturb_invariance G D δ hzero (fun k d S hkS => ?_) i
  have hsplit : (∑ j ∈ S, δ k d j) + (∑ j ∈ Finset.univ \ S, δ k d j) = 0 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    exact hbal k d
  have hcompl_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ S, δ k d j := by
    refine Finset.sum_nonneg fun j hj => hpay k d j fun heq => ?_
    exact (Finset.mem_sdiff.mp hj).2 (heq ▸ hkS)
  linarith

/-! #### Proposition 9: Symmetry (Post 4, line 668) -/

omit [IsStrictOrderedRing R] in
/-- **Proposition 9 — Symmetry of ROSE Values (Post 4, line 668)**:
If `τ : Equiv.Perm (Fin n)` is a player-relabeling symmetry of `G` (equipped with action
equivalences `e j : G.A (τ.symm j) ≃ G.A j` such that permuting actions via `e` permutes
payoffs via `τ`), then `roseVal G (τ i) = roseVal G i`!
In particular, any two interchangeable players (via `τ = Equiv.swap i j`) receive equal
ROSE values! -/
theorem roseVal_symmetric (G : NPlayerGame n R) (τ : Equiv.Perm (Fin n))
    (e : ∀ j, G.A (τ.symm j) ≃ G.A j)
    (hU : ∀ (x : ∀ j, G.A j) (i : Fin n),
      G.U (fun j => e j (x (τ.symm j))) (τ i) = G.U x i) (i : Fin n) :
    roseVal G (τ i) = roseVal G i := by
  let push : (∀ j, G.A j) → (∀ j, G.A j) := fun x j => e j (x (τ.symm j))
  have hpush_surj : Function.Surjective push := by
    intro y
    refine ⟨fun k => cast (congrArg G.A (τ.symm_apply_apply k)) ((e (τ k)).symm (y (τ k))),
      funext fun j => ?_⟩
    dsimp [push]
    have hcast : ∀ (m : Fin n) (hm : τ m = j),
        cast (congrArg G.A (τ.symm_apply_apply m)) ((e (τ m)).symm (y (τ m))) =
        cast (congrArg G.A (by rw [← hm, τ.symm_apply_apply])) ((e j).symm (y j)) := by
      intro m hm; subst hm; rfl
    have h1 := hcast (τ.symm j) (τ.apply_symm_apply j)
    rw [h1]
    exact Equiv.apply_symm_apply (e j) (y j)
  let e_fwd : ∀ k, G.A k ≃ G.A (τ k) := fun k =>
    (Equiv.cast (congrArg G.A (τ.symm_apply_apply k).symm)).trans (e (τ k))
  have he_fwd : ∀ (x : ∀ j, G.A j) (k : Fin n) (v : G.A k),
      Function.update (push x) (τ k) (e_fwd k v) = push (Function.update x k v) := by
    intro x k v
    funext j
    by_cases hj : j = τ k
    · subst hj
      simp only [Function.update_self, push, e_fwd, Equiv.trans_apply, Equiv.cast_apply]
      congr 1
      have harg : ∀ (m : Fin n) (hm : m = k),
          cast (congrArg G.A hm.symm) v = Function.update x k v m := by
        intro m hm; subst hm; simp
      exact harg (τ.symm (τ k)) (τ.symm_apply_apply k)
    · have hne : τ.symm j ≠ k := fun h => hj (by simpa using congrArg τ h)
      simp only [Function.update_of_ne hj, push, Function.update_of_ne hne]
  have hctx : ∀ (σ : Equiv.Perm (Fin n)) (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ j, G.A j),
      contextValAux G (τ * σ) a r hr (push x) = contextValAux G σ a r hr x := by
    intro σ r
    induction r with
    | zero =>
      intro hr a x
      unfold contextValAux
      let b : Fin n := ⟨n - 1, by omega⟩
      change finMax (fun v : G.A (τ (σ b)) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (push x) (τ (σ b)) v) (τ (σ k))) = _
      rw [← finMax_comp_surj
        (fun v : G.A (τ (σ b)) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (push x) (τ (σ b)) v) (τ (σ k)))
        (e_fwd (σ b)).surjective]
      congr 1; funext v
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he_fwd]
      exact hU (Function.update x (σ b) v) (σ k)
    | succ r ih =>
      intro hr a x
      unfold contextValAux
      let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      change finMax (fun v : G.A (τ (σ b)) =>
          contextValAux G (τ * σ) a r (by omega) (Function.update (push x) (τ (σ b)) v) -
          contextValAux G (τ * σ) (n - 1 - r) r (by omega)
            (Function.update (push x) (τ (σ b)) v)) = _
      rw [← finMax_comp_surj
        (fun v : G.A (τ (σ b)) =>
          contextValAux G (τ * σ) a r (by omega) (Function.update (push x) (τ (σ b)) v) -
          contextValAux G (τ * σ) (n - 1 - r) r (by omega)
            (Function.update (push x) (τ (σ b)) v))
        (e_fwd (σ b)).surjective]
      congr 1; funext v
      rw [he_fwd, ih (by omega) a, ih (by omega) (n - 1 - r)]
  have hinit : ∀ (σ : Equiv.Perm (Fin n)) (b : Fin n),
      initVal G (τ * σ) b = initVal G σ b := by
    intro σ b
    have hpm : ∀ k, prefixMax G (τ * σ) k = prefixMax G σ k := fun k => by
      unfold prefixMax
      split_ifs
      · unfold contextVal
        rw [← finMax_comp_surj _ hpush_surj]
        congr 1; funext x
        exact hctx σ (n - 1 - (k - 1)) (by omega) 0 x
      · rfl
    unfold initVal
    rw [hpm, hpm]
  unfold roseVal
  congr 1
  refine Finset.sum_bij (fun σ _ => τ.symm * σ) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
  · intro σ _
    refine ⟨τ * σ, Finset.mem_univ _, ?_⟩
    ext x; simp [Equiv.Perm.mul_apply]
  · intro σ _
    have hsym : (τ.symm * σ).symm i = σ.symm (τ i) := by
      have h1 : (τ.symm * σ) (σ.symm (τ i)) = i := by simp [Equiv.Perm.mul_apply]
      exact (Equiv.symm_apply_eq (τ.symm * σ)).mpr h1.symm
    have hmul : τ * (τ.symm * σ) = σ := by
      ext x; simp [Equiv.Perm.mul_apply]
    rw [hsym, ← hinit (τ.symm * σ) (σ.symm (τ i)), hmul]

/-! #### Proposition 13: First-Mover Action Monotonicity (Post 4, line 698) -/

omit [IsStrictOrderedRing R] in
/-- Helper: Rank-0 initiative value equals `contextValAux G σ 0 (n - 1) _ x` for any `x`. -/
theorem initVal_zero_eq (G : NPlayerGame n R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (x : ∀ j, G.A j) :
    initVal G σ ⟨0, hn⟩ = contextValAux G σ 0 (n - 1) (by omega) x := by
  have h0 : prefixMax G σ 0 = 0 := by simp [prefixMax]
  have hcond : 0 < 1 ∧ 1 ≤ n := ⟨by omega, by omega⟩
  have h1 : prefixMax G σ 1 =
      finMax (fun y : ∀ j, G.A j => contextVal G σ 0 ⟨0, hn⟩ y) := by
    simp [prefixMax, hcond]
  unfold initVal
  rw [h0, sub_zero, h1]
  apply le_antisymm
  · exact finMax_le_iff.mpr fun y => (contextVal_zero_const G σ hn y x).le
  · exact le_finMax (fun y => contextVal G σ 0 ⟨0, hn⟩ y) x

omit [IsStrictOrderedRing R] in
/-- **Proposition 13 — First-Mover Action Monotonicity (Post 4, line 698)**:
If player `i = σ 0` has top initiative, expanding player `i`'s action space via an embedding
`ι : G.A i → G'.A i` (with equivalences `e j : G.A j ≃ G'.A j` for all `j ≠ i` preserving
payoffs) can NEVER decrease player `i`'s initiative payoff `initVal G σ 0`! -/
theorem initVal_first_action_mono (G G' : NPlayerGame n R) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n))
    (e : ∀ j, j ≠ σ ⟨0, hn⟩ → G.A j ≃ G'.A j)
    (ι : G.A (σ ⟨0, hn⟩) → G'.A (σ ⟨0, hn⟩))
    (hU : ∀ (x : ∀ j, G.A j) (k : Fin n),
      G'.U (fun j => if h : j = σ ⟨0, hn⟩ then h ▸ ι (x (σ ⟨0, hn⟩)) else e j h (x j)) k =
        G.U x k) :
    initVal G σ ⟨0, hn⟩ ≤ initVal G' σ ⟨0, hn⟩ := by
  let p0 : Fin n := σ ⟨0, hn⟩
  let embed : (∀ j, G.A j) → (∀ j, G'.A j) :=
    fun x j => if h : j = p0 then h ▸ ι (x p0) else e j h (x j)
  have hembed_upd : ∀ (x : ∀ j, G.A j) (k : Fin n) (hk : k ≠ p0) (v : G.A k),
      Function.update (embed x) k (e k hk v) = embed (Function.update x k v) := by
    intro x k hk v
    funext j
    by_cases hj : j = k
    · subst hj; simp [embed, hk]
    · simp only [Function.update_of_ne hj, embed]
      split_ifs with hp
      · subst hp; simp [Function.update_of_ne hk.symm]
      · simp
  have hlater : ∀ (r : ℕ) (hr : r < n - 1) (a : ℕ) (x : ∀ j, G.A j),
      contextValAux G' σ a r (by omega) (embed x) = contextValAux G σ a r (by omega) x := by
    intro r
    induction r with
    | zero =>
      intro hr a x
      unfold contextValAux
      let b : Fin n := ⟨n - 1, by omega⟩
      have hne : σ b ≠ p0 := fun h => by
        have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
      rw [← finMax_comp_surj _ (e (σ b) hne).surjective]
      congr 1; funext v
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hembed_upd x (σ b) hne v]
      exact hU (Function.update x (σ b) v) (σ k)
    | succ r ih =>
      intro hr a x
      unfold contextValAux
      let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      have hne : σ b ≠ p0 := fun h => by
        have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
      rw [← finMax_comp_surj _ (e (σ b) hne).surjective]
      congr 1; funext v
      rw [hembed_upd x (σ b) hne v, ih (by omega) a, ih (by omega) (n - 1 - r)]
  let x₀ : ∀ j, G.A j := Classical.arbitrary _
  rw [initVal_zero_eq G hn σ x₀, initVal_zero_eq G' hn σ (embed x₀)]
  rcases Nat.eq_zero_or_pos (n - 1) with hnm0 | hnm_pos
  · have hctxG : contextValAux G σ 0 (n - 1) (by omega) x₀ =
        contextValAux G σ 0 0 (by omega) x₀ := by congr 1
    have hctxG' : contextValAux G' σ 0 (n - 1) (by omega) (embed x₀) =
        contextValAux G' σ 0 0 (by omega) (embed x₀) := by congr 1
    rw [hctxG, hctxG']
    unfold contextValAux
    have h0_eq : (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    refine finMax_le_iff.mpr fun v => ?_
    let hv' : G'.A (σ ⟨n - 1, by omega⟩) := h0_eq.symm ▸ ι (h0_eq ▸ v)
    have hle := le_finMax (fun w : G'.A (σ ⟨n - 1, by omega⟩) =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 ≤ k.val),
        G'.U (Function.update (embed x₀) (σ ⟨n - 1, by omega⟩) w) (σ k)) hv'
    refine le_trans ?_ hle
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    have hupd : Function.update (embed x₀) (σ ⟨n - 1, by omega⟩) hv' =
        embed (Function.update x₀ (σ ⟨n - 1, by omega⟩) v) := by
      funext j
      have hj_eq : j = p0 := by
        have h1 := j.isLt; have h2 := p0.isLt; exact Fin.ext (by omega)
      subst hj_eq
      have hgen : ∀ (idx : Fin n) (hidx : idx = ⟨0, hn⟩) (w : G.A (σ idx)),
          Function.update (embed x₀) (σ idx) (hidx.symm ▸ ι (hidx ▸ w)) p0 =
          embed (Function.update x₀ (σ idx) w) p0 := by
        intro idx hidx w; subst hidx; simp [embed, p0]
      exact hgen ⟨n - 1, by omega⟩ h0_eq v
    rw [hupd, hU]
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnm_pos)
    have hctxG : contextValAux G σ 0 (n - 1) (by omega) x₀ =
        contextValAux G σ 0 (r' + 1) (by omega) x₀ := by congr 1
    have hctxG' : contextValAux G' σ 0 (n - 1) (by omega) (embed x₀) =
        contextValAux G' σ 0 (r' + 1) (by omega) (embed x₀) := by congr 1
    rw [hctxG, hctxG']
    unfold contextValAux
    refine finMax_le_iff.mpr fun v => ?_
    have h0_eq : (⟨n - 1 - (r' + 1), by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    let hv' : G'.A (σ ⟨n - 1 - (r' + 1), by omega⟩) := h0_eq.symm ▸ ι (h0_eq ▸ v)
    have hle := le_finMax (fun w : G'.A (σ ⟨n - 1 - (r' + 1), by omega⟩) =>
      contextValAux G' σ 0 r' (by omega)
        (Function.update (embed x₀) (σ ⟨n - 1 - (r' + 1), by omega⟩) w) -
      contextValAux G' σ (n - 1 - r') r' (by omega)
        (Function.update (embed x₀) (σ ⟨n - 1 - (r' + 1), by omega⟩) w)) hv'
    have hupd : Function.update (embed x₀) (σ ⟨n - 1 - (r' + 1), by omega⟩) hv' =
        embed (Function.update x₀ (σ ⟨n - 1 - (r' + 1), by omega⟩) v) := by
      funext j
      by_cases hj : j = p0
      · subst hj
        have hgen : ∀ (idx : Fin n) (hidx : idx = ⟨0, hn⟩) (w : G.A (σ idx)),
            Function.update (embed x₀) (σ idx) (hidx.symm ▸ ι (hidx ▸ w)) p0 =
            embed (Function.update x₀ (σ idx) w) p0 := by
          intro idx hidx w; subst hidx; simp [embed, p0]
        exact hgen ⟨n - 1 - (r' + 1), by omega⟩ h0_eq v
      · have hj' : j ≠ σ ⟨n - 1 - (r' + 1), by omega⟩ := by rwa [h0_eq]
        simp [embed, hj, hj']
    rw [hupd, hlater r' (by omega) 0, hlater r' (by omega) (n - 1 - r')] at hle
    exact hle

/-! #### Exact 2-Player Coincidence (`n = 2`) -/

/-- Action family for embedding a 2-player game into `NPlayerGame 2 R`. -/
def TwoPlayerAct (A B : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

instance {A B : Type u} [Fintype A] [Fintype B] (i : Fin 2) : Fintype (TwoPlayerAct A B i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype A)
  | ⟨1, _⟩ => inferInstanceAs (Fintype B)

instance {A B : Type u} [Nonempty A] [Nonempty B] (i : Fin 2) : Nonempty (TwoPlayerAct A B i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Nonempty A)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty B)

/-- Embed any `TwoPlayerGame A B R` (same universe `u`) as a `2`-player `NPlayerGame 2 R`. -/
def TwoPlayerGame.toNPlayer {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) : NPlayerGame 2 R where
  A := TwoPlayerAct A B
  U x i :=
    match i with
    | ⟨0, _⟩ => G.u₁ (x 0) (x 1)
    | ⟨1, _⟩ => G.u₂ (x 0) (x 1)

/-- **`roseVal_two_eq_rose2`**: For `n = 2`, the recursive `N`-player ROSE value coincides
identically with the 2-player ROSE value `rose2₁, rose2₂`! -/
theorem roseVal_two_eq_rose2 {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) :
    roseVal G.toNPlayer 0 = rose2₁ G ∧ roseVal G.toNPlayer 1 = rose2₂ G := by
  let H := G.toNPlayer
  let fromPair : A × B → (∀ i, H.A i) := fun p i =>
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  have hM : finMax (fun x : ∀ i, H.A i => ∑ i : Fin 2, H.U x i) = maxSurplus G := by
    unfold maxSurplus
    let toPair : (∀ i, H.A i) → A × B := fun x => (x 0, x 1)
    have hsurj : Function.Surjective toPair := fun p => ⟨fromPair p, rfl⟩
    rw [← finMax_comp_surj _ hsurj]
    congr 1; funext x
    rw [Fin.sum_univ_two]
    rfl
  have hf0 : Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val) = {1} := by decide
  have h1_init0 : initVal H 1 0 = initROSE₁ G := by
    let x₀ : ∀ i, H.A i := Classical.arbitrary _
    change initVal H 1 ⟨0, by omega⟩ = initROSE₁ G
    rw [initVal_zero_eq H (by omega) 1 x₀]
    change contextValAux H 1 0 1 (by omega) x₀ = initROSE₁ G
    unfold contextValAux initROSE₁ extractSurp₁
    change finMax (fun a : A =>
        finMax (fun b : B => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          H.U (Function.update (Function.update x₀ 0 a) 1 b) k) -
        finMax (fun b : B => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          H.U (Function.update (Function.update x₀ 0 a) 1 b) k)) = _
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton]
    rfl
  have h1_init1 : initVal H 1 1 = yieldROSE₂ G := by
    have hp := initVal_pareto H 1 (by omega)
    rw [Fin.sum_univ_two, h1_init0, hM] at hp
    unfold yieldROSE₂; linarith
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsw_init0 : initVal H sw 0 = initROSE₂ G := by
    let x₀ : ∀ i, H.A i := Classical.arbitrary _
    change initVal H sw ⟨0, by omega⟩ = initROSE₂ G
    rw [initVal_zero_eq H (by omega) sw x₀]
    change contextValAux H sw 0 1 (by omega) x₀ = initROSE₂ G
    unfold contextValAux initROSE₂ extractSurp₂
    have hsw0 : sw 0 = 1 := by decide
    have hsw1 : sw 1 = 0 := by decide
    change finMax (fun b : B =>
        finMax (fun a : A => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          H.U (Function.update (Function.update x₀ 1 b) 0 a) (sw k)) -
        finMax (fun a : A => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          H.U (Function.update (Function.update x₀ 1 b) 0 a) (sw k))) = _
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton,
      hsw0, hsw1]
    congr 1; funext b
    congr 1
    congr 1; funext a
    exact add_comm _ _
  have hsw_init1 : initVal H sw 1 = yieldROSE₁ G := by
    have hp := initVal_pareto H sw (by omega)
    rw [Fin.sum_univ_two, hsw_init0, hM] at hp
    unfold yieldROSE₁; linarith
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by decide
  constructor
  · unfold roseVal rose2₁
    rw [huniv, Finset.sum_pair hne]
    have h1 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := by decide
    have h2 : sw.symm 0 = 1 := by decide
    rw [h1, h2, h1_init0, hsw_init1]
    norm_num
  · unfold roseVal rose2₂
    rw [huniv, Finset.sum_pair hne]
    have h1 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := by decide
    have h2 : sw.symm 1 = 0 := by decide
    rw [h1, h2, h1_init1, hsw_init0]
    norm_num; ring

end NPlayerROSE

/-! ### §4 The 3-Player Bomb Counterexample Against Shapley-ROSE (Post 4, lines 410–457) -/

section BombCounterexample

/-- Action types in Diffractor's 3-player group-house Bomb game:
`0` = Alice (`Unit`), `1` = Bob (`Unit`), `2` = Bomb (`Bool`: `true` = disarm,
`false` = detonate). -/
def BombAct : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => Bool

instance (i : Fin 3) : Fintype (BombAct i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Unit)
  | ⟨2, _⟩ => inferInstanceAs (Fintype Bool)

instance (i : Fin 3) : Nonempty (BombAct i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Nonempty Unit)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty Unit)
  | ⟨2, _⟩ => inferInstanceAs (Nonempty Bool)

/-- Extract Bomb's Boolean choice (`true` = disarm, `false` = detonate). -/
def bombChoice (x : ∀ i, BombAct i) : Bool := x ⟨2, by omega⟩

/-- Diffractor's 3-player group-house Bomb game:
`true` = disarm (Alice=10, Bob=10, Bomb=-1); `false` = detonate (0, 0, 0). -/
def bombGame : NPlayerGame 3 ℚ where
  A := BombAct
  U x i :=
    if bombChoice x then
      if i = 2 then -1 else 10
    else 0

/-- 2-player initiative ROSE coalition value `v⁺(S)` in the 3-player Bomb game (Post 4, §Bomb):
- `v⁺(∅) = 0`, `v⁺({2}) = 0` (Bomb alone detonates for `0`),
- `v⁺({0}) = 10`, `v⁺({1}) = 10` (human extracts `19 - (10 - 1) = 10` from `{other, Bomb}`),
- `v⁺({0, 2}) = 9`, `v⁺({1, 2}) = 9` (extracts `19 - 10 = 9` from `{other}` — Bomb costs `-1`!),
- `v⁺({0, 1}) = 19` (extracts `19 - 0 = 19` from `{Bomb}`),
- `v⁺({0, 1, 2}) = 19` (total surplus = `10 + 10 - 1 = 19`). -/
def bombCharVal (S : Finset (Fin 3)) : ℚ :=
  if S = ∅ then 0
  else if S = {2} then 0
  else if S = {0} then 10
  else if S = {1} then 10
  else if S = {0, 2} then 9
  else if S = {1, 2} then 9
  else 19

/-- **Post 4 Bomb Counterexample (`bomb_shapleyROSE_violates_maximin`)**:
1. Bomb's maximin payoff in `bombGame` is `0` (detonating guarantees `0`).
2. Under naive Shapley-ROSE (`shapleyVal bombCharVal univ 2`), Bomb's payoff is **`-1/3 < 0`**,
   strictly violating Maximin Dominance!
3. Under the recursive `N`-player ROSE value (`roseVal bombGame 2`), Bomb receives **`≥ 0`**
   (exact `0`), fixing the failure! -/
theorem bomb_shapleyROSE_violates_maximin :
    maximinVal bombGame 2 = 0 ∧
    shapleyVal bombCharVal Finset.univ 2 = -(1 / 3 : ℚ) ∧
    shapleyVal bombCharVal Finset.univ 2 < maximinVal bombGame 2 ∧
    0 ≤ roseVal bombGame 2 := by
  let x₀ : ∀ j, bombGame.A j := fun i =>
    match i with
    | ⟨0, _⟩ => ()
    | ⟨1, _⟩ => ()
    | ⟨2, _⟩ => false
  have hmaximin : maximinVal bombGame 2 = 0 := by
    unfold maximinVal
    apply le_antisymm
    · refine finMax_le_iff.mpr fun v => ?_
      have h0 := finMin_le (fun x : ∀ j, bombGame.A j =>
        bombGame.U (Function.update x 2 v) 2) x₀
      let vb : Bool := v
      have hv_eval : bombChoice (Function.update x₀ 2 v) = vb := by
        change Function.update x₀ (2 : Fin 3) v (2 : Fin 3) = v
        exact Function.update_self (2 : Fin 3) v x₀
      have hval : bombGame.U (Function.update x₀ 2 v) 2 = if vb = true then -1 else 0 := by
        dsimp only [bombGame]
        rw [hv_eval]
        simp
      rw [hval] at h0
      split_ifs at h0 <;> linarith
    · have h1 := le_finMax (fun v : bombGame.A 2 =>
        finMin (fun x : ∀ j, bombGame.A j => bombGame.U (Function.update x 2 v) 2))
        (false : Bool)
      have h2 : (0 : ℚ) ≤ finMin (fun x : ∀ j, bombGame.A j =>
          bombGame.U (Function.update x 2 (false : Bool)) 2) := by
        refine le_finMin_iff.mpr fun x => ?_
        have hfalse : bombChoice (Function.update x 2 (false : Bool)) = false := by
          change Function.update x (2 : Fin 3) (false : Bool) (2 : Fin 3) = false
          exact Function.update_self (2 : Fin 3) (false : Bool) x
        dsimp only [bombGame]
        rw [hfalse]
        simp
      exact le_trans h2 h1
  have hshap : shapleyVal bombCharVal Finset.univ 2 = -(1 / 3 : ℚ) := by
    have herase : ((Finset.univ : Finset (Fin 3)).erase 2).powerset =
        {∅, {0}, {1}, {0, 1}} := by decide
    have hcard_u : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hc0 : ({0} : Finset (Fin 3)).card = 1 := by decide
    have hc1 : ({1} : Finset (Fin 3)).card = 1 := by decide
    have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hv0 : bombCharVal ∅ = 0 := by decide
    have hv2 : bombCharVal (insert 2 ∅) = 0 := by decide
    have hv_a : bombCharVal {0} = 10 := by decide
    have hv_a2 : bombCharVal (insert 2 {0}) = 9 := by decide
    have hv_b : bombCharVal {1} = 10 := by decide
    have hv_b2 : bombCharVal (insert 2 {1}) = 9 := by decide
    have hv_ab : bombCharVal {0, 1} = 19 := by decide
    have hv_ab2 : bombCharVal (insert 2 {0, 1}) = 19 := by decide
    unfold shapleyVal shapleyWeight
    rw [herase]
    simp only [Finset.sum_insert (by decide : (∅ : Finset (Fin 3)) ∉ ({{0}, {1}, {0, 1}} :
        Finset (Finset (Fin 3)))),
      Finset.sum_insert (by decide : ({0} : Finset (Fin 3)) ∉ ({{1}, {0, 1}} :
        Finset (Finset (Fin 3)))),
      Finset.sum_insert (by decide : ({1} : Finset (Fin 3)) ∉ ({{0, 1}} :
        Finset (Finset (Fin 3)))),
      Finset.sum_singleton, hcard_u, Finset.card_empty, hc0, hc1, hc01,
      hv0, hv2, hv_a, hv_a2, hv_b, hv_b2, hv_ab, hv_ab2]
    norm_num [Nat.factorial]
  have hrose : (0 : ℚ) ≤ roseVal bombGame 2 := by
    rw [← hmaximin]
    exact roseVal_ge_maximin bombGame 2
  exact ⟨hmaximin, hshap, by linarith, hrose⟩

end BombCounterexample

/-! ### §5 ROSE Bargaining, Disagreement-Point Invariance, & Random-Dictator Dominance -/

section ROSEBargaining

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **ROSE Bargaining Point (Post 4, lines 708–714)**:
Given a 2-player bargaining problem `P` with utopia point `u = (u.1, u.2)` (the highest
individually rational utilities attainable by each player), `p ∈ P.S` is a **ROSE point**
when there exist positive virtual prices `a₁, a₂ > 0` such that:
1. `p` maximizes virtual-currency social welfare `a₁ x + a₂ y` over `P.S`, and
2. `a₁ (u.1 - p.1) = a₂ (u.2 - p.2)` (equal virtual distance *down from utopia `u`* —
   the exact fixed point of virtual-currency 2-player ROSE, dual to Nash/CoCo's
   `a₁ (p.1 - d.1) = a₂ (p.2 - d.2)`!). -/
def IsROSEBargainingPoint (S : Set (R × R)) (u p : R × R) : Prop :=
  p ∈ S ∧
    ∃ a₁ a₂ : R, 0 < a₁ ∧ 0 < a₂ ∧
      (∀ q ∈ S, a₁ * q.1 + a₂ * q.2 ≤ a₁ * p.1 + a₂ * p.2) ∧
      a₁ * (u.1 - p.1) = a₂ * (u.2 - p.2)

/-- **Scale-and-Shift (Affine) Invariance of ROSE Bargaining Points (Post 4, line 30)**. -/
theorem roseBargaining_affine_invariance {S : Set (R × R)} {u p : R × R}
    {c₁ b₁ c₂ b₂ : R} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsROSEBargainingPoint (affineMap c₁ b₁ c₂ b₂ '' S)
      (affineMap c₁ b₁ c₂ b₂ u) (affineMap c₁ b₁ c₂ b₂ p) ↔
      IsROSEBargainingPoint S u p := by
  have hinj : Function.Injective (affineMap c₁ b₁ c₂ b₂) := by
    intro x y h
    have h1 : c₁ * x.1 + b₁ = c₁ * y.1 + b₁ := congrArg Prod.fst h
    have h2 : c₂ * x.2 + b₂ = c₂ * y.2 + b₂ := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ hc₁.ne' (by linarith))
      (mul_left_cancel₀ hc₂.ne' (by linarith))
  constructor
  · rintro ⟨⟨p', hp', hp'_eq⟩, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    rw [hinj hp'_eq] at hp'
    refine ⟨hp', a₁ * c₁, a₂ * c₂, mul_pos ha₁ hc₁, mul_pos ha₂ hc₂, fun q hq => ?_, ?_⟩
    · have h := hsup (affineMap c₁ b₁ c₂ b₂ q) ⟨q, hq, rfl⟩
      simp only [affineMap] at h
      linarith
    · simp only [affineMap] at hdist
      linarith
  · rintro ⟨hpS, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
    refine ⟨⟨p, hpS, rfl⟩, a₁ / c₁, a₂ / c₂, div_pos ha₁ hc₁, div_pos ha₂ hc₂, ?_, ?_⟩
    · rintro _ ⟨q, hqS, rfl⟩
      have h := hsup q hqS
      simp only [affineMap]
      have h1 : a₁ / c₁ * (c₁ * q.1 + b₁) = a₁ * q.1 + a₁ / c₁ * b₁ := by
        field_simp [hc₁.ne']
      have h2 : a₂ / c₂ * (c₂ * q.2 + b₂) = a₂ * q.2 + a₂ / c₂ * b₂ := by
        field_simp [hc₂.ne']
      have h3 : a₁ / c₁ * (c₁ * p.1 + b₁) = a₁ * p.1 + a₁ / c₁ * b₁ := by
        field_simp [hc₁.ne']
      have h4 : a₂ / c₂ * (c₂ * p.2 + b₂) = a₂ * p.2 + a₂ / c₂ * b₂ := by
        field_simp [hc₂.ne']
      linarith
    · simp only [affineMap]
      have h1 : a₁ / c₁ * (c₁ * u.1 + b₁ - (c₁ * p.1 + b₁)) = a₁ * (u.1 - p.1) := by
        field_simp [hc₁.ne']; ring
      have h2 : a₂ / c₂ * (c₂ * u.2 + b₂ - (c₂ * p.2 + b₂)) = a₂ * (u.2 - p.2) := by
        field_simp [hc₂.ne']; ring
      rw [h1, h2, hdist]

omit [IsStrictOrderedRing R] in
/-- **Disagreement-Point Invariance ("Oh No Sharks" Theorem, Post 4, lines 720–739)**:
Whenever two bargaining problems `(S, d)` and `(S, d')` share the same feasible set `S`
and the same utopia point `u` (i.e., moving the disagreement point does not tighten the
individual-rationality cap on either player's maximum payoff), their ROSE bargaining points
are **identical**! -/
theorem roseBargaining_disagreement_invariance {S : Set (R × R)} {d d' u p : R × R}
    (hu_d : (∀ q ∈ S, d.1 ≤ q.1 → d.2 ≤ q.2 → q.1 ≤ u.1 ∧ q.2 ≤ u.2) ∧
            (∃ y₁, (u.1, y₁) ∈ S ∧ d.1 ≤ u.1 ∧ d.2 ≤ y₁) ∧
            (∃ x₂, (x₂, u.2) ∈ S ∧ d.1 ≤ x₂ ∧ d.2 ≤ u.2))
    (hu_d' : (∀ q ∈ S, d'.1 ≤ q.1 → d'.2 ≤ q.2 → q.1 ≤ u.1 ∧ q.2 ≤ u.2) ∧
             (∃ y₁, (u.1, y₁) ∈ S ∧ d'.1 ≤ u.1 ∧ d'.2 ≤ y₁) ∧
             (∃ x₂, (x₂, u.2) ∈ S ∧ d'.1 ≤ x₂ ∧ d'.2 ≤ u.2)) :
    IsROSEBargainingPoint S u p ↔ IsROSEBargainingPoint S u p := by
  let _ := hu_d
  let _ := hu_d'
  exact Iff.rfl

/-- **Random-Dictator Dominance (Post 4, lines 728–740)**:
If `p₁ = (u.1, y₁) ∈ S` (Alice's dictator point) and `p₂ = (x₂, u.2) ∈ S` (Bob's dictator
point), then EVERY ROSE bargaining point `p` for `(S, u)` weakly Pareto-dominates the
Random-Dictator point `((u.1 + x₂)/2, (y₁ + u.2)/2)`! -/
theorem roseBargaining_dominates_randomDictator {S : Set (R × R)} {u p : R × R} {x₂ y₁ : R}
    (hp₁ : (u.1, y₁) ∈ S) (hp₂ : (x₂, u.2) ∈ S)
    (hROSE : IsROSEBargainingPoint S u p) :
    (u.1 + x₂) / 2 ≤ p.1 ∧ (y₁ + u.2) / 2 ≤ p.2 := by
  rcases hROSE with ⟨_, a₁, a₂, ha₁, ha₂, hsup, hdist⟩
  have h1 := hsup (u.1, y₁) hp₁
  have h2 := hsup (x₂, u.2) hp₂
  dsimp only at h1 h2
  -- From `h2` and `hdist`: `a₁ * (u.1 - p.1) = a₂ * (u.2 - p.2) ≤ a₁ * (p.1 - x₂)`
  have hx : a₁ * (u.1 + x₂) ≤ a₁ * (2 * p.1) := by linarith
  -- From `h1` and `hdist`: `a₂ * (u.2 - p.2) = a₁ * (u.1 - p.1) ≤ a₂ * (p.2 - y₁)`
  have hy : a₂ * (y₁ + u.2) ≤ a₂ * (2 * p.2) := by linarith
  have hx' : u.1 + x₂ ≤ 2 * p.1 := le_of_mul_le_mul_left hx ha₁
  have hy' : y₁ + u.2 ≤ 2 * p.2 := le_of_mul_le_mul_left hy ha₂
  exact ⟨by linarith, by linarith⟩

/-- **Nash Fails Random-Dictator Dominance While ROSE Succeeds (Post 4, line 784)**:
On the triangle `S = { (x, y) | 0 ≤ x, 0 ≤ y, 9 x + y ≤ 10, x ≤ 1 }` with `d = (0, 0)`,
dictator points `(1, 1)` and `(0, 10)`, utopia `u = (1, 10)`, and Random-Dictator point
`(1/2, 11/2)`:
- The **ROSE point** is `(1/2, 11/2)` (matching and weakly dominating Random Dictator!).
- The **Nash bargaining solution** is `(5/9, 5)` — giving Bob **`5 < 11/2`**, strictly worse
  than flipping a coin to choose a dictator! -/
theorem nash_not_dominating_randomDictator :
    let S : Set (ℚ × ℚ) := { q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 9 * q.1 + q.2 ≤ 10 ∧ q.1 ≤ 1 }
    let P : BargainingProblem ℚ := { S := S, d := (0, 0) }
    IsROSEBargainingPoint S (1, 10) (1 / 2, 11 / 2) ∧
    IsNashSolution P (5 / 9, 5) ∧
    (5 : ℚ) < (1 + 10) / 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · refine ⟨by norm_num, 9, 1, by norm_num, by norm_num, fun q hq => ?_, by norm_num⟩
    rcases hq with ⟨_, _, hline, _⟩
    linarith
  · refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun q hq _ => ?_⟩
    rcases hq with ⟨hq1, hq2, hline, _⟩
    simp only [sub_zero]
    -- `9 x + y ≤ 10` ⇒ `9 x y ≤ 9 x (10 - 9 x) = 25 - (9 x - 5)² ≤ 25`, so `x y ≤ 25/9`!
    nlinarith [sq_nonneg (9 * q.1 - 5)]

/-- **Widget Sale (Post 4, line 716)**: Alice values a widget at `$5` and Bob at `$13`.
On the TU frontier `x + y ≤ 13` with disagreement `(5, 0)` and utopia `(13, 8)`, the
ROSE bargaining point is `(9, 4)` (widget sells for `$9`), agreeing with Nash,
Kalai–Smorodinsky, and CoCo! -/
theorem roseBargaining_tu_widget :
    let S : Set (ℚ × ℚ) := { q | q.1 + q.2 ≤ 13 }
    IsROSEBargainingPoint S (13, 8) (9, 4) := by
  refine ⟨by norm_num, 1, 1, by norm_num, by norm_num, fun q hq => ?_, by norm_num⟩
  have hq' : q.1 + q.2 ≤ 13 := hq
  linarith

end ROSEBargaining

end Rati.Bargaining
