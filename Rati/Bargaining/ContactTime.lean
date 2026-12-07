/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ROSE

/-!
# Contact-Time Invariance: Pre-Contact Investment, Hold-Up, and Armament

A bargaining rule is usually evaluated on one normal-form game. Here that game is the
*continuation* of a longer history: before the parties are in contact, each player makes a
unilateral stage-0 choice (`s₁ : S₁`, `s₂ : S₂`: acquire a capability, build a device) at a
sunk cost, and only then is the continuation game `cont s₁ s₂` bargained.

**Contact-time invariance** asks that the outcome not depend on *when* negotiation begins:
stage-0 play that anticipates the late rule must reproduce what an early rule gives on the
full game, in which stage 0 is itself part of the bargain.

1. **§1 Definitions** (two-sided, any ordered field): `PreContact`, `PreContact.full`,
   `PreContact.reduced`, `BargainRule`, `LateRule`, `historyBlind`, `IsStageNash`,
   `IsStrictStageNash`, `PreContact.Supports`, `PreContact.UniquelySupports`,
   `ContactTimeInvariantAt` (every stage equilibrium), `WeaklyContactTimeInvariantAt` (some).
2. **§2 Security, go-it-alone values, and the characterization**:
   * `TwoPlayerGame.security₁/₂` (pure maximin), `IsFeasibleAt`, `IsParetoAt`, `IsSecureAt`.
   * `PreContact.goAlone₁/₂`: a player's best payoff from deviating at stage 0 and then
     taking only their security level — a **derived disagreement point**.
   * **`supports_iff` / `supports_iff_pareto`**: an outcome that exhausts the full-game
     surplus is supported by some secure late rule (feasible, or equivalently Pareto in
     *every* continuation) **iff** some efficient stage profile gives each player at least
     their go-it-alone value. The witness `targetRule` wastes nothing off-path.
   * `uniquelySupports_of_strict`: for one-sided stages a strict equilibrium is the only one.
3. **§3 The derived-default split** `PreContact.splitOutcome`: split the full-game surplus
   equally over the go-it-alone point. `supportable_iff_goAlone_add_le`,
   `splitOutcome_supported`, `splitOutcome_uniquelySupported`.
4. **§4 ROSE with a passive counterpart**: `rose2_passive`, `rose2_recursion_consistent`.
5. **§5 Merlin (productive investment, value `v`, cost `c`)**: history-blind ROSE
   under-invests (`rose2_merlin_not_weakly`); ROSE at the root is supportable but knife-edge
   (`rose2_root_merlin_not_strongly`); CoCo gives `((v-c)/2, (v-c)/2)` (`doorGame_coco`,
   `merlin_full_coco`); the derived-default split gives `((v-c)/2, (v-c)/2)` and is uniquely
   supported (`merlin_splitOutcome`, `merlin_split_uniquelySupported`).
6. **§6 Cruciatus (destructive capability, harm `d`, cost `c`)**:
   * **`destructive_capability_earns_nothing`**: threat-resistance as a *theorem*. For any
     stand-alone capability with no surplus of its own and any positive acquisition cost, every
     supportable outcome is `(0, 0)`.
   * `coco_arms_iff`, `coco_not_weakly`, `coco_root_cruciatus_unsupportable`.
   * `cruciatus_endowed_splitOutcome`: the limit of the result — a threat that is *already
     held at no cost* is still paid `d / 2` by the derived default.
7. **§7 Sale**: `sale_splitOutcome` — a seller with reservation value `r` facing a buyer who
   values the good at `v` gets `r + (v - r) / 2` (matching CoCo, `saleGame_coco`, while ROSE
   pays only `r`).
8. **§8 History-blind impossibility**: `weaklyContactTimeInvariant_forces_full_appropriation₁/₂`
   and `no_historyBlind_pareto_weaklyContactTimeInvariant`.
9. **§9 Boundaries of pure-maximin security**:
   * **Profitable predation (`predation_unsupportable`)**: when `H.security₁ > c` (e.g., theft
     with deadweight loss), `goAlone₁ + goAlone₂ > maxSurplus P.full`, so *no* feasible secure
     late rule supports efficiency — `destructive_capability_earns_nothing` holds vacuously.
   * **Endowed costly / suicidal threats (`costlyCruciatus_maximin_splitOutcome`)**: pure
     maximin pays `d / 2` even when carrying out the threat costs `ε > d` (worse than CoCo,
     which pays `0` on suicidal threats, `costlyCruciatusGame_coco_suicidal`).
   * **Bundled acquired threats (`bundledDoor_maximin_splitOutcome`)**: bundling a costly or
     suicidal threat with a productive door causes pure-maximin `splitOutcome` to extract `d / 2`.
10. **§10 Generalized continuation floors & IESDS / undominated-opponent security**:
   * `ContinuationFloor`: abstracts the security pair `(val₁, val₂)` using only feasibility
     `val₁ + val₂ ≤ maxSurplus`; lifts `targetRuleF`, `supportsF_iff_pareto`, `splitOutcomeF`,
     and `destructive_capability_earns_nothingF` to arbitrary floors.
   * `iesdsFloor k` (iterated elimination of strictly dominated strategies): `iesdsFloor 0` is
     pure maximin, `undomFloor := iesdsFloor 1` eliminates strictly dominated opponent actions;
     monotone (`iesdsSec₁_mono` / `iesdsSec₂_mono`) and shift-equivariant (`iesdsSets_shift`).
   * **Sharp separations under `undomFloor`**: kills endowed costly/suicidal threats for *any*
     `ε > 0` (`costlyCruciatus_undom_splitOutcome`, beating both pure maximin and CoCo), kills
     bundled acquired costly threats (`bundledDoor_undom_splitOutcome`,
     `bundledDoor_undom_uniquelySupported`), while preserving Merlin (`merlin_undom_splitOutcome`),
     Sale (`sale_undom_splitOutcome`), acquired Cruciatus (`destructive_capability_earns_nothingF`),
     and the exact `ε = 0` Merlin–Cruciatus degeneracy (`cruciatus_endowed_undom_splitOutcome`).

Remaining scope limits: two players, pure actions (both maximin and IESDS are over pure
actions), one-stage `PreContact` (recursive multi-stage rules remain open), and a full game
with product actions `(sᵢ, aᵢ)` rather than contingent plans (`S₂ → A`, `S₁ → B`).
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Pre-Contact Stages & Contact-Time Invariance -/

section Defs

variable {S₁ S₂ A B R : Type*}

/-- A pre-contact stage: Player 1 picks `s₁ : S₁` and Player 2 picks `s₂ : S₂`, each
unilaterally and at a sunk cost, after which the continuation game `cont s₁ s₂` is
bargained. A one-sided stage is the case `S₂ = Unit`. -/
structure PreContact (S₁ S₂ A B R : Type*) where
  cont : S₁ → S₂ → TwoPlayerGame A B R
  cost₁ : S₁ → R
  cost₂ : S₂ → R

/-- A (history-blind) bargaining rule: a payoff pair for each game. -/
abbrev BargainRule (A B R : Type*) := TwoPlayerGame A B R → R × R

/-- A late rule may read the whole history: the pre-contact stage and the choices made. Its
output is the *gross* continuation payoff pair, before sunk costs are deducted. -/
abbrev LateRule (S₁ S₂ A B R : Type*) := PreContact S₁ S₂ A B R → S₁ → S₂ → R × R

/-- The history-blind late rule induced by `V`: it only sees the continuation game. -/
def historyBlind (V : BargainRule A B R) : LateRule S₁ S₂ A B R :=
  fun P s₁ s₂ => V (P.cont s₁ s₂)

/-- The game with all payoffs zero. -/
def TwoPlayerGame.null [Zero R] : TwoPlayerGame A B R where
  u₁ _ _ := 0
  u₂ _ _ := 0

/-- The trivial stage: no pre-contact choices and no sunk costs. -/
def PreContact.trivial [Zero R] (G : TwoPlayerGame A B R) : PreContact Unit Unit A B R where
  cont _ _ := G
  cost₁ _ := 0
  cost₂ _ := 0

/-- Binary investment by Player 1: pay `c` to reach `H`, or stay in the null game. -/
def binaryPre [Zero R] (H : TwoPlayerGame A B R) (c : R) : PreContact Bool Unit A B R where
  cont
    | true, _ => H
    | false, _ => TwoPlayerGame.null
  cost₁
    | true => c
    | false => 0
  cost₂ _ := 0

/-- Binary investment by Player 2: pay `c` to reach `H`, or stay in the null game. -/
def binaryPre₂ [Zero R] (H : TwoPlayerGame A B R) (c : R) : PreContact Unit Bool A B R where
  cont
    | _, true => H
    | _, false => TwoPlayerGame.null
  cost₁ _ := 0
  cost₂
    | true => c
    | false => 0

section SimpLemmas

variable [Zero R] (G H : TwoPlayerGame A B R) (c : R) (u : Unit)

@[simp] theorem PreContact.trivial_cont (u' : Unit) : (PreContact.trivial G).cont u u' = G := rfl
@[simp] theorem PreContact.trivial_cost₁ : (PreContact.trivial G).cost₁ u = 0 := rfl
@[simp] theorem PreContact.trivial_cost₂ : (PreContact.trivial G).cost₂ u = 0 := rfl
@[simp] theorem binaryPre_cont_true : (binaryPre H c).cont true u = H := rfl
@[simp] theorem binaryPre_cont_false :
    (binaryPre H c).cont false u = TwoPlayerGame.null := rfl
@[simp] theorem binaryPre_cost₁_true : (binaryPre H c).cost₁ true = c := rfl
@[simp] theorem binaryPre_cost₁_false : (binaryPre H c).cost₁ false = 0 := rfl
@[simp] theorem binaryPre_cost₂ : (binaryPre H c).cost₂ u = 0 := rfl
@[simp] theorem binaryPre₂_cont_true : (binaryPre₂ H c).cont u true = H := rfl
@[simp] theorem binaryPre₂_cont_false :
    (binaryPre₂ H c).cont u false = TwoPlayerGame.null := rfl
@[simp] theorem binaryPre₂_cost₂_true : (binaryPre₂ H c).cost₂ true = c := rfl
@[simp] theorem binaryPre₂_cost₂_false : (binaryPre₂ H c).cost₂ false = 0 := rfl
@[simp] theorem binaryPre₂_cost₁ : (binaryPre₂ H c).cost₁ u = 0 := rfl

end SimpLemmas

variable [Sub R]

/-- The full game in which stage 0 is part of the bargain: actions are `(sᵢ, aᵢ)` and the
sunk costs are ordinary payoff terms. -/
def PreContact.full (P : PreContact S₁ S₂ A B R) : TwoPlayerGame (S₁ × A) (S₂ × B) R where
  u₁ x y := (P.cont x.1 y.1).u₁ x.2 y.2 - P.cost₁ x.1
  u₂ x y := (P.cont x.1 y.1).u₂ x.2 y.2 - P.cost₂ y.1

/-- Player 1's net payoff at stage profile `(s₁, s₂)`, anticipating late rule `L`. -/
def PreContact.net₁ (P : PreContact S₁ S₂ A B R) (L : LateRule S₁ S₂ A B R)
    (s₁ : S₁) (s₂ : S₂) : R :=
  (L P s₁ s₂).1 - P.cost₁ s₁

/-- Player 2's net payoff at stage profile `(s₁, s₂)`, anticipating late rule `L`. -/
def PreContact.net₂ (P : PreContact S₁ S₂ A B R) (L : LateRule S₁ S₂ A B R)
    (s₁ : S₁) (s₂ : S₂) : R :=
  (L P s₁ s₂).2 - P.cost₂ s₂

/-- Net payoff pair when contact happens only after `(s₁, s₂)` was chosen. -/
def PreContact.lateOutcome (P : PreContact S₁ S₂ A B R) (L : LateRule S₁ S₂ A B R)
    (s₁ : S₁) (s₂ : S₂) : R × R :=
  (P.net₁ L s₁ s₂, P.net₂ L s₁ s₂)

/-- The stage-0 game obtained by substituting `L`'s continuation values. -/
def PreContact.reduced (P : PreContact S₁ S₂ A B R) (L : LateRule S₁ S₂ A B R) :
    TwoPlayerGame S₁ S₂ R where
  u₁ := P.net₁ L
  u₂ := P.net₂ L

/-- `(s₁, s₂)` is a pure Nash equilibrium of the unilateral pre-contact stage under `L`. -/
def PreContact.IsStageNash [LE R] (P : PreContact S₁ S₂ A B R) (L : LateRule S₁ S₂ A B R)
    (s₁ : S₁) (s₂ : S₂) : Prop :=
  (∀ s₁', P.net₁ L s₁' s₂ ≤ P.net₁ L s₁ s₂) ∧ (∀ s₂', P.net₂ L s₁ s₂' ≤ P.net₂ L s₁ s₂)

/-- `(s₁, s₂)` is a strict stage equilibrium: every unilateral deviation strictly loses. -/
def PreContact.IsStrictStageNash [LT R] (P : PreContact S₁ S₂ A B R)
    (L : LateRule S₁ S₂ A B R) (s₁ : S₁) (s₂ : S₂) : Prop :=
  (∀ s₁', s₁' ≠ s₁ → P.net₁ L s₁' s₂ < P.net₁ L s₁ s₂) ∧
    (∀ s₂', s₂' ≠ s₂ → P.net₂ L s₁ s₂' < P.net₂ L s₁ s₂)

/-- Some stage equilibrium under `L` yields the net outcome `o`. -/
def PreContact.Supports [LE R] (P : PreContact S₁ S₂ A B R) (L : LateRule S₁ S₂ A B R)
    (o : R × R) : Prop :=
  ∃ s₁ s₂, P.IsStageNash L s₁ s₂ ∧ P.lateOutcome L s₁ s₂ = o

/-- A stage equilibrium exists under `L`, and every one of them yields `o`. -/
def PreContact.UniquelySupports [LE R] (P : PreContact S₁ S₂ A B R)
    (L : LateRule S₁ S₂ A B R) (o : R × R) : Prop :=
  P.Supports L o ∧ ∀ s₁ s₂, P.IsStageNash L s₁ s₂ → P.lateOutcome L s₁ s₂ = o

/-- **Contact-time invariance at `P`** (strong form): *every* stage equilibrium under the
late rule `L` yields exactly what the early rule `W` assigns to the full game. -/
def ContactTimeInvariantAt [LE R] (P : PreContact S₁ S₂ A B R) (L : LateRule S₁ S₂ A B R)
    (W : BargainRule (S₁ × A) (S₂ × B) R) : Prop :=
  ∀ s₁ s₂, P.IsStageNash L s₁ s₂ → P.lateOutcome L s₁ s₂ = W P.full

/-- **Weak contact-time invariance at `P`**: *some* stage equilibrium under `L` yields what
the early rule `W` assigns to the full game. -/
def WeaklyContactTimeInvariantAt [LE R] (P : PreContact S₁ S₂ A B R)
    (L : LateRule S₁ S₂ A B R) (W : BargainRule (S₁ × A) (S₂ × B) R) : Prop :=
  P.Supports L (W P.full)

end Defs

/-! ### §2 Security Levels, Go-It-Alone Values, and the Characterization Theorem -/

section Security

variable {S₁ S₂ A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Player 1's pure security level `max_a min_b u₁`. -/
def TwoPlayerGame.security₁ (G : TwoPlayerGame A B R) : R :=
  finMax fun a => finMin fun b => G.u₁ a b

/-- Player 2's pure security level `max_b min_a u₂`. -/
def TwoPlayerGame.security₂ (G : TwoPlayerGame A B R) : R :=
  finMax fun b => finMin fun a => G.u₂ a b

/-- A rule is Pareto if its payoffs exhaust the maximum total surplus. -/
def IsParetoRule (V : BargainRule A B R) : Prop := ∀ G, (V G).1 + (V G).2 = maxSurplus G

/-- `L` never pays out more than the continuation surplus. -/
def IsFeasibleAt (L : LateRule S₁ S₂ A B R) (P : PreContact S₁ S₂ A B R) : Prop :=
  ∀ s₁ s₂, (L P s₁ s₂).1 + (L P s₁ s₂).2 ≤ maxSurplus (P.cont s₁ s₂)

/-- `L` exhausts the continuation surplus after *every* stage profile. -/
def IsParetoAt (L : LateRule S₁ S₂ A B R) (P : PreContact S₁ S₂ A B R) : Prop :=
  ∀ s₁ s₂, (L P s₁ s₂).1 + (L P s₁ s₂).2 = maxSurplus (P.cont s₁ s₂)

/-- `L` gives each player at least their security level in the continuation: nobody can be
made to accept less than they can take unilaterally once the stage is over. -/
def IsSecureAt (L : LateRule S₁ S₂ A B R) (P : PreContact S₁ S₂ A B R) : Prop :=
  ∀ s₁ s₂, (P.cont s₁ s₂).security₁ ≤ (L P s₁ s₂).1 ∧
    (P.cont s₁ s₂).security₂ ≤ (L P s₁ s₂).2

omit [IsStrictOrderedRing R] in
theorem IsParetoAt.feasible {L : LateRule S₁ S₂ A B R} {P : PreContact S₁ S₂ A B R}
    (h : IsParetoAt L P) : IsFeasibleAt L P := fun s₁ s₂ => le_of_eq (h s₁ s₂)

theorem security_add_le_maxSurplus (G : TwoPlayerGame A B R) :
    G.security₁ + G.security₂ ≤ maxSurplus G := by
  obtain ⟨a, ha⟩ := finMax_exists (fun a => finMin (fun b => G.u₁ a b))
  obtain ⟨b, hb⟩ := finMax_exists (fun b => finMin (fun a => G.u₂ a b))
  have h1 : G.security₁ ≤ G.u₁ a b := by
    unfold TwoPlayerGame.security₁
    rw [ha]
    exact finMin_le (fun b => G.u₁ a b) b
  have h2 : G.security₂ ≤ G.u₂ a b := by
    unfold TwoPlayerGame.security₂
    rw [hb]
    exact finMin_le (fun a => G.u₂ a b) a
  have h3 : G.u₁ a b + G.u₂ a b ≤ maxSurplus G :=
    le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b)
  exact le_trans (add_le_add h1 h2) h3

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem PreContact.IsStrictStageNash.stageNash {P : PreContact S₁ S₂ A B R}
    {L : LateRule S₁ S₂ A B R} {s₁ : S₁} {s₂ : S₂} (h : P.IsStrictStageNash L s₁ s₂) :
    P.IsStageNash L s₁ s₂ := by
  classical
  refine ⟨fun s₁' => ?_, fun s₂' => ?_⟩
  · by_cases he : s₁' = s₁
    · rw [he]
    · exact (h.1 s₁' he).le
  · by_cases he : s₂' = s₂
    · rw [he]
    · exact (h.2 s₂' he).le

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
/-- For a one-sided stage, a strict stage equilibrium is the only stage equilibrium. -/
theorem PreContact.uniquelySupports_of_strict [Subsingleton S₂] {P : PreContact S₁ S₂ A B R}
    {L : LateRule S₁ S₂ A B R} {t₁ : S₁} {t₂ : S₂} {o : R × R}
    (hN : P.IsStrictStageNash L t₁ t₂) (hout : P.lateOutcome L t₁ t₂ = o) :
    P.UniquelySupports L o := by
  classical
  refine ⟨⟨t₁, t₂, hN.stageNash, hout⟩, fun s₁ s₂ hs => ?_⟩
  obtain rfl : s₂ = t₂ := Subsingleton.elim _ _
  by_cases he : s₁ = t₁
  · rw [he]
    exact hout
  · exact absurd (hs.1 t₁) (not_le.mpr (hN.1 s₁ he))

variable [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]

/-- The stage profile `(s₁, s₂)` attains the full game's maximum surplus. -/
def PreContact.IsEfficient (P : PreContact S₁ S₂ A B R) (s₁ : S₁) (s₂ : S₂) : Prop :=
  maxSurplus (P.cont s₁ s₂) - P.cost₁ s₁ - P.cost₂ s₂ = maxSurplus P.full

/-- Player 1's **go-it-alone value** against `t₂`: the best net payoff from any stage choice
followed by taking only the continuation security level. -/
def PreContact.goAlone₁ (P : PreContact S₁ S₂ A B R) (t₂ : S₂) : R :=
  finMax fun s₁ => (P.cont s₁ t₂).security₁ - P.cost₁ s₁

/-- Player 2's **go-it-alone value** against `t₁`. -/
def PreContact.goAlone₂ (P : PreContact S₁ S₂ A B R) (t₁ : S₁) : R :=
  finMax fun s₂ => (P.cont t₁ s₂).security₂ - P.cost₂ s₂

omit [Fintype B] [Nonempty B] [Fintype A] [Nonempty A] [IsStrictOrderedRing R] [Fintype S₂]
  [Nonempty S₂] in
theorem PreContact.goAlone₁_le_iff [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (P : PreContact S₁ S₂ A B R) (t₂ : S₂) (x : R) :
    P.goAlone₁ t₂ ≤ x ↔ ∀ s₁, (P.cont s₁ t₂).security₁ - P.cost₁ s₁ ≤ x :=
  finMax_le_iff

omit [Fintype B] [Nonempty B] [Fintype A] [Nonempty A] [IsStrictOrderedRing R] [Fintype S₁]
  [Nonempty S₁] in
theorem PreContact.goAlone₂_le_iff [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (P : PreContact S₁ S₂ A B R) (t₁ : S₁) (x : R) :
    P.goAlone₂ t₁ ≤ x ↔ ∀ s₂, (P.cont t₁ s₂).security₂ - P.cost₂ s₂ ≤ x :=
  finMax_le_iff

/-- No stage profile can beat the full game's maximum surplus. -/
theorem PreContact.surplus_le_full (P : PreContact S₁ S₂ A B R) (s₁ : S₁) (s₂ : S₂) :
    maxSurplus (P.cont s₁ s₂) - P.cost₁ s₁ - P.cost₂ s₂ ≤ maxSurplus P.full := by
  obtain ⟨p, hp⟩ := finMax_exists
    (fun p : A × B => (P.cont s₁ s₂).u₁ p.1 p.2 + (P.cont s₁ s₂).u₂ p.1 p.2)
  have hM : maxSurplus (P.cont s₁ s₂) =
      (P.cont s₁ s₂).u₁ p.1 p.2 + (P.cont s₁ s₂).u₂ p.1 p.2 := hp
  have h : ((P.cont s₁ s₂).u₁ p.1 p.2 - P.cost₁ s₁) + ((P.cont s₁ s₂).u₂ p.1 p.2 - P.cost₂ s₂)
      ≤ maxSurplus P.full :=
    le_finMax (fun q : (S₁ × A) × (S₂ × B) => P.full.u₁ q.1 q.2 + P.full.u₂ q.1 q.2)
      ((s₁, p.1), (s₂, p.2))
  rw [hM]
  linarith

/-- The full game's surplus is the best net continuation surplus over stage profiles. -/
theorem PreContact.maxSurplus_full (P : PreContact S₁ S₂ A B R) :
    maxSurplus P.full =
      finMax (fun s : S₁ × S₂ => maxSurplus (P.cont s.1 s.2) - P.cost₁ s.1 - P.cost₂ s.2) := by
  apply le_antisymm
  · have key : ∀ q : (S₁ × A) × (S₂ × B), P.full.u₁ q.1 q.2 + P.full.u₂ q.1 q.2 ≤
        finMax (fun s : S₁ × S₂ =>
          maxSurplus (P.cont s.1 s.2) - P.cost₁ s.1 - P.cost₂ s.2) := by
      intro q
      have h1 : (P.cont q.1.1 q.2.1).u₁ q.1.2 q.2.2 + (P.cont q.1.1 q.2.1).u₂ q.1.2 q.2.2 ≤
          maxSurplus (P.cont q.1.1 q.2.1) :=
        le_finMax (fun p : A × B =>
          (P.cont q.1.1 q.2.1).u₁ p.1 p.2 + (P.cont q.1.1 q.2.1).u₂ p.1 p.2) (q.1.2, q.2.2)
      have h2 : maxSurplus (P.cont q.1.1 q.2.1) - P.cost₁ q.1.1 - P.cost₂ q.2.1 ≤
          finMax (fun s : S₁ × S₂ =>
            maxSurplus (P.cont s.1 s.2) - P.cost₁ s.1 - P.cost₂ s.2) :=
        le_finMax (fun s : S₁ × S₂ =>
          maxSurplus (P.cont s.1 s.2) - P.cost₁ s.1 - P.cost₂ s.2) (q.1.1, q.2.1)
      change ((P.cont q.1.1 q.2.1).u₁ q.1.2 q.2.2 - P.cost₁ q.1.1) +
        ((P.cont q.1.1 q.2.1).u₂ q.1.2 q.2.2 - P.cost₂ q.2.1) ≤ _
      linarith
    exact finMax_le_iff.mpr key
  · exact finMax_le_iff.mpr fun s => P.surplus_le_full s.1 s.2

/-- The **target rule** for a net outcome `o` and a designated stage profile `(t₁, t₂)`: on
the target profile, reimburse both sunk costs and pay `o`. After a unilateral deviation, the
deviator gets exactly their continuation security level and the *other* player gets all the
rest of the continuation surplus, so nothing is wasted off-path. -/
def targetRule [DecidableEq S₁] [DecidableEq S₂] (o : R × R) (t₁ : S₁) (t₂ : S₂) :
    LateRule S₁ S₂ A B R := fun P s₁ s₂ =>
  if s₁ = t₁ ∧ s₂ = t₂ then (o.1 + P.cost₁ t₁, o.2 + P.cost₂ t₂)
  else if s₂ = t₂ then
    ((P.cont s₁ s₂).security₁, maxSurplus (P.cont s₁ s₂) - (P.cont s₁ s₂).security₁)
  else (maxSurplus (P.cont s₁ s₂) - (P.cont s₁ s₂).security₂, (P.cont s₁ s₂).security₂)

section TargetRule

variable [DecidableEq S₁] [DecidableEq S₂] (o : R × R) (t₁ : S₁) (t₂ : S₂)
  (P : PreContact S₁ S₂ A B R)

omit [IsStrictOrderedRing R] [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
theorem targetRule_self :
    targetRule o t₁ t₂ P t₁ t₂ = (o.1 + P.cost₁ t₁, o.2 + P.cost₂ t₂) := by
  simp [targetRule]

omit [IsStrictOrderedRing R] [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
theorem targetRule_dev₁ {s₁ : S₁} (h : s₁ ≠ t₁) :
    targetRule o t₁ t₂ P s₁ t₂ =
      ((P.cont s₁ t₂).security₁, maxSurplus (P.cont s₁ t₂) - (P.cont s₁ t₂).security₁) := by
  simp [targetRule, h]

omit [IsStrictOrderedRing R] [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
theorem targetRule_dev₂ (s₁ : S₁) {s₂ : S₂} (h : s₂ ≠ t₂) :
    targetRule o t₁ t₂ P s₁ s₂ =
      (maxSurplus (P.cont s₁ s₂) - (P.cont s₁ s₂).security₂, (P.cont s₁ s₂).security₂) := by
  simp [targetRule, h]

/-- **The target rule works.** If `(t₁, t₂)` is efficient, `o` exhausts the full-game
surplus, and `o` gives each player at least their go-it-alone value, then the target rule is
Pareto in every continuation, secure, and makes `(t₁, t₂)` a stage equilibrium with net
outcome `o`. -/
theorem targetRule_spec (hEff : P.IsEfficient t₁ t₂) (ho : o.1 + o.2 = maxSurplus P.full)
    (h₁ : P.goAlone₁ t₂ ≤ o.1) (h₂ : P.goAlone₂ t₁ ≤ o.2) :
    IsParetoAt (targetRule o t₁ t₂) P ∧ IsSecureAt (targetRule o t₁ t₂) P ∧
      P.IsStageNash (targetRule o t₁ t₂) t₁ t₂ ∧
      P.lateOutcome (targetRule o t₁ t₂) t₁ t₂ = o := by
  unfold PreContact.IsEfficient at hEff
  have hD₁ := (P.goAlone₁_le_iff t₂ o.1).mp h₁
  have hD₂ := (P.goAlone₂_le_iff t₁ o.2).mp h₂
  refine ⟨fun s₁ s₂ => ?_, fun s₁ s₂ => ?_, ⟨fun s₁' => ?_, fun s₂' => ?_⟩, ?_⟩
  · by_cases e₂ : s₂ = t₂
    · rw [e₂]
      by_cases e₁ : s₁ = t₁
      · rw [e₁, targetRule_self]
        change o.1 + P.cost₁ t₁ + (o.2 + P.cost₂ t₂) = _
        linarith
      · rw [targetRule_dev₁ o t₁ t₂ P e₁]
        change _ + (_ - _) = _
        ring
    · rw [targetRule_dev₂ o t₁ t₂ P s₁ e₂]
      change (_ - _) + _ = _
      ring
  · by_cases e₂ : s₂ = t₂
    · rw [e₂]
      by_cases e₁ : s₁ = t₁
      · rw [e₁, targetRule_self]
        have a := hD₁ t₁
        have b := hD₂ t₂
        exact ⟨by change _ ≤ o.1 + P.cost₁ t₁; linarith,
          by change _ ≤ o.2 + P.cost₂ t₂; linarith⟩
      · rw [targetRule_dev₁ o t₁ t₂ P e₁]
        have hs := security_add_le_maxSurplus (P.cont s₁ t₂)
        exact ⟨le_rfl, by change _ ≤ _ - _; linarith⟩
    · rw [targetRule_dev₂ o t₁ t₂ P s₁ e₂]
      have hs := security_add_le_maxSurplus (P.cont s₁ s₂)
      exact ⟨by change _ ≤ _ - _; linarith, le_rfl⟩
  · unfold PreContact.net₁
    by_cases e : s₁' = t₁
    · rw [e]
    · rw [targetRule_dev₁ o t₁ t₂ P e, targetRule_self]
      have a := hD₁ s₁'
      change _ - _ ≤ o.1 + P.cost₁ t₁ - P.cost₁ t₁
      linarith
  · unfold PreContact.net₂
    by_cases e : s₂' = t₂
    · rw [e]
    · rw [targetRule_dev₂ o t₁ t₂ P t₁ e, targetRule_self]
      have b := hD₂ s₂'
      change _ - _ ≤ o.2 + P.cost₂ t₂ - P.cost₂ t₂
      linarith
  · unfold PreContact.lateOutcome PreContact.net₁ PreContact.net₂
    rw [targetRule_self]
    refine Prod.ext ?_ ?_ <;> simp

omit [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
/-- With strict go-it-alone inequalities for every deviation, the target profile is a
*strict* stage equilibrium of the target rule. -/
theorem targetRule_strict
    (h₁ : ∀ s₁, s₁ ≠ t₁ → (P.cont s₁ t₂).security₁ - P.cost₁ s₁ < o.1)
    (h₂ : ∀ s₂, s₂ ≠ t₂ → (P.cont t₁ s₂).security₂ - P.cost₂ s₂ < o.2) :
    P.IsStrictStageNash (targetRule o t₁ t₂) t₁ t₂ := by
  refine ⟨fun s₁' e => ?_, fun s₂' e => ?_⟩
  · unfold PreContact.net₁
    rw [targetRule_dev₁ o t₁ t₂ P e, targetRule_self]
    have a := h₁ s₁' e
    change _ - _ < o.1 + P.cost₁ t₁ - P.cost₁ t₁
    linarith
  · unfold PreContact.net₂
    rw [targetRule_dev₂ o t₁ t₂ P t₁ e, targetRule_self]
    have b := h₂ s₂' e
    change _ - _ < o.2 + P.cost₂ t₂ - P.cost₂ t₂
    linarith

end TargetRule

/-- **Necessity.** If a feasible, secure late rule supports an outcome `o` that exhausts the
full-game surplus at the stage equilibrium `(t₁, t₂)`, then that profile is efficient and
`o` gives each player at least their go-it-alone value. -/
theorem supports_necessary {P : PreContact S₁ S₂ A B R} {L : LateRule S₁ S₂ A B R}
    {o : R × R} {t₁ : S₁} {t₂ : S₂} (hF : IsFeasibleAt L P) (hS : IsSecureAt L P)
    (hN : P.IsStageNash L t₁ t₂) (hout : P.lateOutcome L t₁ t₂ = o)
    (ho : o.1 + o.2 = maxSurplus P.full) :
    P.IsEfficient t₁ t₂ ∧ P.goAlone₁ t₂ ≤ o.1 ∧ P.goAlone₂ t₁ ≤ o.2 := by
  have h1 : (L P t₁ t₂).1 - P.cost₁ t₁ = o.1 := congrArg Prod.fst hout
  have h2 : (L P t₁ t₂).2 - P.cost₂ t₂ = o.2 := congrArg Prod.snd hout
  refine ⟨?_, (P.goAlone₁_le_iff t₂ o.1).mpr fun s₁ => ?_,
    (P.goAlone₂_le_iff t₁ o.2).mpr fun s₂ => ?_⟩
  · have hf := hF t₁ t₂
    have hle := P.surplus_le_full t₁ t₂
    unfold PreContact.IsEfficient
    linarith
  · have hn : (L P s₁ t₂).1 - P.cost₁ s₁ ≤ (L P t₁ t₂).1 - P.cost₁ t₁ := hN.1 s₁
    have hs := (hS s₁ t₂).1
    linarith
  · have hn : (L P t₁ s₂).2 - P.cost₂ s₂ ≤ (L P t₁ t₂).2 - P.cost₂ t₂ := hN.2 s₂
    have hs := (hS t₁ s₂).2
    linarith

/-- **Characterization of supportable outcomes.** Let `o` exhaust the full-game surplus. A
feasible, secure, history-aware late rule under which some stage equilibrium yields `o`
exists **iff** some efficient stage profile gives each player at least their go-it-alone
value. No baseline or rights assignment is supplied: the condition is stated entirely in
terms of the history and security levels. -/
theorem supports_iff (P : PreContact S₁ S₂ A B R) (o : R × R)
    (ho : o.1 + o.2 = maxSurplus P.full) :
    (∃ L : LateRule S₁ S₂ A B R, IsFeasibleAt L P ∧ IsSecureAt L P ∧ P.Supports L o) ↔
      ∃ t₁ t₂, P.IsEfficient t₁ t₂ ∧ P.goAlone₁ t₂ ≤ o.1 ∧ P.goAlone₂ t₁ ≤ o.2 := by
  constructor
  · rintro ⟨L, hF, hS, t₁, t₂, hN, hout⟩
    exact ⟨t₁, t₂, supports_necessary hF hS hN hout ho⟩
  · rintro ⟨t₁, t₂, hEff, h₁, h₂⟩
    classical
    obtain ⟨hP, hS, hN, hout⟩ := targetRule_spec o t₁ t₂ P hEff ho h₁ h₂
    exact ⟨targetRule o t₁ t₂, hP.feasible, hS, t₁, t₂, hN, hout⟩

/-- The same characterization with the late rule required to be **Pareto in every
continuation**: demanding that nothing is ever wasted off-path costs nothing. -/
theorem supports_iff_pareto (P : PreContact S₁ S₂ A B R) (o : R × R)
    (ho : o.1 + o.2 = maxSurplus P.full) :
    (∃ L : LateRule S₁ S₂ A B R, IsParetoAt L P ∧ IsSecureAt L P ∧ P.Supports L o) ↔
      ∃ t₁ t₂, P.IsEfficient t₁ t₂ ∧ P.goAlone₁ t₂ ≤ o.1 ∧ P.goAlone₂ t₁ ≤ o.2 := by
  constructor
  · rintro ⟨L, hP, hS, t₁, t₂, hN, hout⟩
    exact ⟨t₁, t₂, supports_necessary hP.feasible hS hN hout ho⟩
  · rintro ⟨t₁, t₂, hEff, h₁, h₂⟩
    classical
    obtain ⟨hP, hS, hN, hout⟩ := targetRule_spec o t₁ t₂ P hEff ho h₁ h₂
    exact ⟨targetRule o t₁ t₂, hP, hS, t₁, t₂, hN, hout⟩

/-- The characterization phrased for an early rule `W` that is Pareto on the full game. -/
theorem weaklyContactTimeInvariant_iff (P : PreContact S₁ S₂ A B R)
    (W : BargainRule (S₁ × A) (S₂ × B) R)
    (hW : (W P.full).1 + (W P.full).2 = maxSurplus P.full) :
    (∃ L : LateRule S₁ S₂ A B R,
        IsFeasibleAt L P ∧ IsSecureAt L P ∧ WeaklyContactTimeInvariantAt P L W) ↔
      ∃ t₁ t₂, P.IsEfficient t₁ t₂ ∧ P.goAlone₁ t₂ ≤ (W P.full).1 ∧
        P.goAlone₂ t₁ ≤ (W P.full).2 :=
  supports_iff P (W P.full) hW

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype S₁] [Fintype S₂]
  [IsStrictOrderedRing R] in
/-- For a one-sided stage a stage equilibrium always exists, so the strong form of
contact-time invariance implies the weak one. -/
theorem ContactTimeInvariantAt.weakly [Finite S₁] [Subsingleton S₂] {P : PreContact S₁ S₂ A B R}
    {L : LateRule S₁ S₂ A B R} {W : BargainRule (S₁ × A) (S₂ × B) R}
    (h : ContactTimeInvariantAt P L W) : WeaklyContactTimeInvariantAt P L W := by
  have := Fintype.ofFinite S₁
  obtain ⟨t₂⟩ := ‹Nonempty S₂›
  obtain ⟨s, hs⟩ := finMax_exists (fun s₁ => P.net₁ L s₁ t₂)
  have hN : P.IsStageNash L s t₂ := by
    refine ⟨fun s₁' => ?_, fun s₂' => ?_⟩
    · rw [← hs]
      exact le_finMax (fun s₁ => P.net₁ L s₁ t₂) s₁'
    · rw [Subsingleton.elim s₂' t₂]
  exact ⟨s, t₂, hN, h s t₂ hN⟩

end Security

/-! ### §3 The Derived-Default Split -/

section Split

variable {S₁ S₂ A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]

/-- **The derived-default split** at target profile `(t₁, t₂)`: each player receives their
go-it-alone value plus half of the full-game surplus that remains. The disagreement point is
computed from the history and security levels; it is not an input. -/
def PreContact.splitOutcome (P : PreContact S₁ S₂ A B R) (t₁ : S₁) (t₂ : S₂) : R × R :=
  (P.goAlone₁ t₂ + (maxSurplus P.full - P.goAlone₁ t₂ - P.goAlone₂ t₁) / 2,
   P.goAlone₂ t₁ + (maxSurplus P.full - P.goAlone₁ t₂ - P.goAlone₂ t₁) / 2)

theorem PreContact.splitOutcome_sum (P : PreContact S₁ S₂ A B R) (t₁ : S₁) (t₂ : S₂) :
    (P.splitOutcome t₁ t₂).1 + (P.splitOutcome t₁ t₂).2 = maxSurplus P.full := by
  change (_ + _ / 2) + (_ + _ / 2) = _
  ring

/-- **Existence of a supportable outcome.** Some surplus-exhausting outcome is supported by
a Pareto, secure late rule **iff** at some efficient stage profile the two go-it-alone
values fit inside the full-game surplus. -/
theorem supportable_iff_goAlone_add_le (P : PreContact S₁ S₂ A B R) :
    (∃ o : R × R, o.1 + o.2 = maxSurplus P.full ∧
        ∃ L : LateRule S₁ S₂ A B R, IsParetoAt L P ∧ IsSecureAt L P ∧ P.Supports L o) ↔
      ∃ t₁ t₂, P.IsEfficient t₁ t₂ ∧ P.goAlone₁ t₂ + P.goAlone₂ t₁ ≤ maxSurplus P.full := by
  constructor
  · rintro ⟨o, ho, hL⟩
    obtain ⟨t₁, t₂, hEff, h₁, h₂⟩ := (supports_iff_pareto P o ho).mp hL
    exact ⟨t₁, t₂, hEff, by linarith⟩
  · rintro ⟨t₁, t₂, hEff, hle⟩
    refine ⟨P.splitOutcome t₁ t₂, P.splitOutcome_sum t₁ t₂, ?_⟩
    refine (supports_iff_pareto P _ (P.splitOutcome_sum t₁ t₂)).mpr ⟨t₁, t₂, hEff, ?_, ?_⟩
    · change _ ≤ _ + _ / 2
      linarith
    · change _ ≤ _ + _ / 2
      linarith

/-- **The derived-default split is supported** by a Pareto, secure late rule whenever the
go-it-alone values fit inside the surplus at an efficient profile. -/
theorem splitOutcome_supported (P : PreContact S₁ S₂ A B R) (t₁ : S₁) (t₂ : S₂)
    (hEff : P.IsEfficient t₁ t₂)
    (hle : P.goAlone₁ t₂ + P.goAlone₂ t₁ ≤ maxSurplus P.full) :
    ∃ L : LateRule S₁ S₂ A B R, IsParetoAt L P ∧ IsSecureAt L P ∧
      P.IsStageNash L t₁ t₂ ∧ P.lateOutcome L t₁ t₂ = P.splitOutcome t₁ t₂ := by
  classical
  refine ⟨targetRule (P.splitOutcome t₁ t₂) t₁ t₂,
    targetRule_spec _ t₁ t₂ P hEff (P.splitOutcome_sum t₁ t₂) ?_ ?_⟩
  · change _ ≤ _ + _ / 2
    linarith
  · change _ ≤ _ + _ / 2
    linarith

/-- **...and uniquely so, when there is strictly positive surplus to split** (one-sided
stage): the target is then a strict stage equilibrium, hence the only one. Each player gets
strictly more than their go-it-alone value, which is exactly what ROSE at the root lacks. -/
theorem splitOutcome_uniquelySupported [Subsingleton S₂] (P : PreContact S₁ S₂ A B R)
    (t₁ : S₁) (t₂ : S₂) (hEff : P.IsEfficient t₁ t₂)
    (hlt : P.goAlone₁ t₂ + P.goAlone₂ t₁ < maxSurplus P.full) :
    ∃ L : LateRule S₁ S₂ A B R, IsParetoAt L P ∧ IsSecureAt L P ∧
      P.UniquelySupports L (P.splitOutcome t₁ t₂) := by
  classical
  have g₁ : P.goAlone₁ t₂ < (P.splitOutcome t₁ t₂).1 := by
    change _ < _ + _ / 2
    linarith
  have g₂ : P.goAlone₂ t₁ < (P.splitOutcome t₁ t₂).2 := by
    change _ < _ + _ / 2
    linarith
  obtain ⟨hP, hS, -, hout⟩ := targetRule_spec (P.splitOutcome t₁ t₂) t₁ t₂ P hEff
    (P.splitOutcome_sum t₁ t₂) g₁.le g₂.le
  refine ⟨_, hP, hS, PreContact.uniquelySupports_of_strict
    (targetRule_strict _ t₁ t₂ P (fun s₁ _ => ?_) (fun s₂ _ => ?_)) hout⟩
  · exact lt_of_le_of_lt ((P.goAlone₁_le_iff t₂ _).mp le_rfl s₁) g₁
  · exact lt_of_le_of_lt ((P.goAlone₂_le_iff t₁ _).mp le_rfl s₂) g₂

end Split

/-! ### Computation lemmas -/

section Compute

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
@[simp] theorem maxSurplus_null : maxSurplus (TwoPlayerGame.null : TwoPlayerGame A B R) = 0 := by
  simp [maxSurplus, TwoPlayerGame.null, finMax_const]

omit [IsStrictOrderedRing R] in
@[simp] theorem security₁_null : (TwoPlayerGame.null : TwoPlayerGame A B R).security₁ = 0 := by
  simp [TwoPlayerGame.security₁, TwoPlayerGame.null, finMax_const, finMin_const]

omit [IsStrictOrderedRing R] in
@[simp] theorem security₂_null : (TwoPlayerGame.null : TwoPlayerGame A B R).security₂ = 0 := by
  simp [TwoPlayerGame.security₂, TwoPlayerGame.null, finMax_const, finMin_const]

omit [IsStrictOrderedRing R] in
theorem maxSurplus_passive [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B) :
    maxSurplus G = finMax (fun a => G.u₁ a b₀ + G.u₂ a b₀) := by
  unfold maxSurplus
  rw [finMax_curry (fun a b => G.u₁ a b + G.u₂ a b)]
  congr 1
  funext a
  exact finMax_of_subsingleton _ b₀

omit [Field R] [IsStrictOrderedRing R] in
theorem security₁_passive [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B) :
    G.security₁ = finMax (fun a => G.u₁ a b₀) := by
  unfold TwoPlayerGame.security₁
  congr 1
  funext a
  exact finMin_of_subsingleton _ b₀

omit [Field R] [IsStrictOrderedRing R] in
theorem security₂_passive [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B) :
    G.security₂ = finMin (fun a => G.u₂ a b₀) := by
  unfold TwoPlayerGame.security₂
  exact finMax_of_subsingleton _ b₀

theorem maxSurplus_binaryPre_full (H : TwoPlayerGame A B R) (c : R) :
    maxSurplus (binaryPre H c).full = max (maxSurplus H - c) 0 := by
  rw [PreContact.maxSurplus_full,
    finMax_curry (fun s₁ s₂ => maxSurplus ((binaryPre H c).cont s₁ s₂) -
      (binaryPre H c).cost₁ s₁ - (binaryPre H c).cost₂ s₂), finMax_bool,
    finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
  simp

omit [IsStrictOrderedRing R] in
theorem goAlone₁_binaryPre (H : TwoPlayerGame A B R) (c : R) (u : Unit) :
    (binaryPre H c).goAlone₁ u = max (H.security₁ - c) 0 := by
  unfold PreContact.goAlone₁
  rw [finMax_bool]
  simp

omit [IsStrictOrderedRing R] in
theorem goAlone₂_binaryPre (H : TwoPlayerGame A B R) (c : R) (s₁ : Bool) :
    (binaryPre H c).goAlone₂ s₁ = ((binaryPre H c).cont s₁ ()).security₂ := by
  unfold PreContact.goAlone₂
  rw [finMax_of_subsingleton _ ()]
  simp

theorem maxSurplus_trivial_full (G : TwoPlayerGame A B R) :
    maxSurplus (PreContact.trivial G).full = maxSurplus G := by
  rw [PreContact.maxSurplus_full, finMax_of_subsingleton _ ((), ())]
  simp

omit [IsStrictOrderedRing R] in
theorem goAlone₁_trivial (G : TwoPlayerGame A B R) (u : Unit) :
    (PreContact.trivial G).goAlone₁ u = G.security₁ := by
  unfold PreContact.goAlone₁
  rw [finMax_of_subsingleton _ ()]
  simp

omit [IsStrictOrderedRing R] in
theorem goAlone₂_trivial (G : TwoPlayerGame A B R) (u : Unit) :
    (PreContact.trivial G).goAlone₂ u = G.security₂ := by
  unfold PreContact.goAlone₂
  rw [finMax_of_subsingleton _ ()]
  simp

/-- With no pre-contact stage, the derived-default split is the equal split of the surplus
over the pair of security levels. -/
theorem splitOutcome_trivial (G : TwoPlayerGame A B R) :
    (PreContact.trivial G).splitOutcome () () =
      (G.security₁ + (maxSurplus G - G.security₁ - G.security₂) / 2,
       G.security₂ + (maxSurplus G - G.security₁ - G.security₂) / 2) := by
  unfold PreContact.splitOutcome
  rw [goAlone₁_trivial, goAlone₂_trivial, maxSurplus_trivial_full]

end Compute

/-! ### §4 ROSE With a Passive Counterpart: Hold-Up & Recursion Consistency -/

section Passive

variable {S₁ S₂ A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The 2-player ROSE value as a rule. -/
def rose2Rule : BargainRule A B R := fun G => (rose2₁ G, rose2₂ G)

theorem rose2Rule_isParetoRule : IsParetoRule (rose2Rule : BargainRule A B R) :=
  fun G => rose2_pareto G

/-- **Universal hold-up of the sole actor**: when Player 2 has no real choice, ROSE gives
Player 1 exactly their own best payoff `max_a u₁ a` and hands *all* remaining surplus to the
passive Player 2 — no matter how much of that surplus Player 1's action creates. -/
theorem rose2_passive [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B) :
    rose2₁ G = finMax (fun a => G.u₁ a b₀) ∧
    rose2₂ G = finMax (fun a => G.u₁ a b₀ + G.u₂ a b₀) - finMax (fun a => G.u₁ a b₀) := by
  have hI₁ : initROSE₁ G = finMax (fun a => G.u₁ a b₀) := by
    unfold initROSE₁
    congr 1
    funext a
    unfold extractSurp₁
    rw [finMax_of_subsingleton _ b₀, finMax_of_subsingleton _ b₀]
    ring
  have hI₂ : initROSE₂ G =
      finMax (fun a => G.u₁ a b₀ + G.u₂ a b₀) - finMax (fun a => G.u₁ a b₀) := by
    unfold initROSE₂
    rw [finMax_of_subsingleton _ b₀]
    rfl
  have hM := maxSurplus_passive G b₀
  constructor
  · unfold rose2₁ yieldROSE₁
    rw [hI₁, hI₂, hM]
    ring
  · unfold rose2₂ yieldROSE₂
    rw [hI₁, hI₂, hM]
    ring

/-- **ROSE's unilateral incentives are blind to benefits conferred on the other player**:
the investor's anticipated net payoff is `max_a u₁ - cost`, with no dependence on `u₂`. -/
theorem rose2_net₁_blind_to_benefit [Subsingleton B] (P : PreContact S₁ S₂ A B R) (b₀ : B)
    (s₁ : S₁) (s₂ : S₂) :
    P.net₁ (historyBlind rose2Rule) s₁ s₂ =
      finMax (fun a => (P.cont s₁ s₂).u₁ a b₀) - P.cost₁ s₁ := by
  simp only [PreContact.net₁, historyBlind, rose2Rule, (rose2_passive (P.cont s₁ s₂) b₀).1]

variable [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]

/-- **ROSE is recursion-consistent** (one-sided stage, passive counterpart): if stage 0 is
*itself bargained*, with continuations valued by ROSE, the result equals ROSE on the full
game. The failure exhibited in §5 is therefore not a failure of backward substitution; it is
specific to stage 0 being played unilaterally, before contact. -/
theorem rose2_recursion_consistent [Subsingleton S₂] [Subsingleton B]
    (P : PreContact S₁ S₂ A B R) (t₀ : S₂) (b₀ : B) :
    rose2Rule (P.reduced (historyBlind rose2Rule)) = rose2Rule P.full := by
  obtain ⟨hr1, hr2⟩ := rose2_passive (P.reduced (historyBlind rose2Rule)) t₀
  obtain ⟨hf1, hf2⟩ := rose2_passive P.full (t₀, b₀)
  have hA : ∀ s, P.net₁ (historyBlind rose2Rule) s t₀ =
      finMax (fun a => (P.cont s t₀).u₁ a b₀ - P.cost₁ s) := by
    intro s
    rw [finMax_sub_const, rose2_net₁_blind_to_benefit P b₀ s t₀]
  have hB : ∀ s, P.net₁ (historyBlind rose2Rule) s t₀ +
        P.net₂ (historyBlind rose2Rule) s t₀ =
      finMax (fun a => (P.cont s t₀).u₁ a b₀ - P.cost₁ s +
        ((P.cont s t₀).u₂ a b₀ - P.cost₂ t₀)) := by
    intro s
    have hfun : (fun a => (P.cont s t₀).u₁ a b₀ - P.cost₁ s +
          ((P.cont s t₀).u₂ a b₀ - P.cost₂ t₀)) =
        fun a => ((P.cont s t₀).u₁ a b₀ + (P.cont s t₀).u₂ a b₀) -
          (P.cost₁ s + P.cost₂ t₀) := by
      funext a
      ring
    rw [hfun, finMax_sub_const, rose2_net₁_blind_to_benefit P b₀ s t₀]
    simp only [PreContact.net₂, historyBlind, rose2Rule, (rose2_passive (P.cont s t₀) b₀).2]
    ring
  have e1 : finMax (fun x : S₁ × A => P.full.u₁ x (t₀, b₀)) =
      finMax (fun s => P.net₁ (historyBlind rose2Rule) s t₀) := by
    simp only [hA]
    exact finMax_curry (fun s a => (P.cont s t₀).u₁ a b₀ - P.cost₁ s)
  have e2 : finMax (fun x : S₁ × A => P.full.u₁ x (t₀, b₀) + P.full.u₂ x (t₀, b₀)) =
      finMax (fun s => P.net₁ (historyBlind rose2Rule) s t₀ +
        P.net₂ (historyBlind rose2Rule) s t₀) := by
    simp only [hB]
    exact finMax_curry
      (fun s a => (P.cont s t₀).u₁ a b₀ - P.cost₁ s + ((P.cont s t₀).u₂ a b₀ - P.cost₂ t₀))
  refine Prod.ext ?_ ?_
  · change rose2₁ _ = rose2₁ _
    rw [hr1, hf1, e1]
    rfl
  · change rose2₂ _ = rose2₂ _
    rw [hr2, hf2, e1, e2]
    rfl

end Passive

/-! ### §5 Merlin: Productive Investment -/

section Merlin

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The door game: Player 1 (Merlin) may open a door worth `v` to passive Player 2. -/
def doorGame (v : R) : TwoPlayerGame Bool Unit R where
  u₁ _ _ := 0
  u₂ o _ := if o then v else 0

omit [IsStrictOrderedRing R] in
theorem doorGame_security₁ (v : R) : (doorGame v).security₁ = 0 := by
  rw [security₁_passive _ (), finMax_bool]
  simp [doorGame]

omit [IsStrictOrderedRing R] in
theorem doorGame_security₂ (v : R) (hv : 0 ≤ v) : (doorGame v).security₂ = 0 := by
  rw [security₂_passive _ (), finMin_bool]
  simp [doorGame, hv]

omit [IsStrictOrderedRing R] in
theorem doorGame_maxSurplus (v : R) (hv : 0 ≤ v) : maxSurplus (doorGame v) = v := by
  rw [maxSurplus_passive _ (), finMax_bool]
  simp [doorGame, hv]

theorem rose2Rule_doorGame (v : R) (hv : 0 ≤ v) : rose2Rule (doorGame v) = (0, v) := by
  obtain ⟨h1, h2⟩ := rose2_passive (doorGame v) ()
  refine Prod.ext ?_ ?_
  · change rose2₁ (doorGame v) = 0
    rw [h1, finMax_bool]
    simp [doorGame]
  · change rose2₂ (doorGame v) = v
    rw [h2, finMax_bool, finMax_bool]
    simp [doorGame, hv]

theorem rose2Rule_null :
    rose2Rule (TwoPlayerGame.null : TwoPlayerGame Bool Unit R) = (0, 0) := by
  obtain ⟨h1, h2⟩ := rose2_passive (TwoPlayerGame.null : TwoPlayerGame Bool Unit R) ()
  refine Prod.ext ?_ ?_
  · change rose2₁ _ = 0
    rw [h1, finMax_bool]
    simp [TwoPlayerGame.null]
  · change rose2₂ _ = 0
    rw [h2, finMax_bool, finMax_bool]
    simp [TwoPlayerGame.null]

theorem merlin_maxSurplus_full (v c : R) (hcv : c ≤ v) (h0 : 0 ≤ c) :
    maxSurplus (binaryPre (doorGame v) c).full = v - c := by
  rw [maxSurplus_binaryPre_full, doorGame_maxSurplus v (le_trans h0 hcv)]
  exact max_eq_left (by linarith)

theorem merlin_goAlone₁ (v c : R) (h0 : 0 ≤ c) (u : Unit) :
    (binaryPre (doorGame v) c).goAlone₁ u = 0 := by
  rw [goAlone₁_binaryPre, doorGame_security₁]
  exact max_eq_right (by linarith)

omit [IsStrictOrderedRing R] in
theorem merlin_goAlone₂ (v c : R) (hv : 0 ≤ v) :
    (binaryPre (doorGame v) c).goAlone₂ true = 0 := by
  rw [goAlone₂_binaryPre, binaryPre_cont_true, doorGame_security₂ v hv]

theorem merlin_efficient (v c : R) (hcv : c ≤ v) (h0 : 0 ≤ c) :
    (binaryPre (doorGame v) c).IsEfficient true () := by
  unfold PreContact.IsEfficient
  rw [merlin_maxSurplus_full v c hcv h0]
  simp [doorGame_maxSurplus v (le_trans h0 hcv)]

/-- **ROSE on the full Merlin game**: if acquiring the door-opening capability (cost `c`) is
part of the bargain, ROSE reimburses Merlin exactly and the door opens: `(0, v - c)`. -/
theorem rose2_merlin_full (v c : R) (h0 : 0 ≤ c) (hcv : c ≤ v) :
    rose2Rule (binaryPre (doorGame v) c).full = (0, v - c) := by
  have hv : 0 ≤ v := le_trans h0 hcv
  rw [← rose2_recursion_consistent (binaryPre (doorGame v) c) () ()]
  obtain ⟨h1, h2⟩ :=
    rose2_passive ((binaryPre (doorGame v) c).reduced (historyBlind rose2Rule)) ()
  have hd1 : (rose2Rule (doorGame v)).1 = 0 := by rw [rose2Rule_doorGame v hv]
  have hd2 : (rose2Rule (doorGame v)).2 = v := by rw [rose2Rule_doorGame v hv]
  have hn1 : (rose2Rule (TwoPlayerGame.null : TwoPlayerGame Bool Unit R)).1 = 0 := by
    rw [rose2Rule_null]
  have hn2 : (rose2Rule (TwoPlayerGame.null : TwoPlayerGame Bool Unit R)).2 = 0 := by
    rw [rose2Rule_null]
  have m1 : max ((0 : R) - c) (0 - 0) = 0 := by
    rw [max_eq_right (by linarith)]
    ring
  have m2 : max ((0 : R) - c + (v - 0)) (0 - 0 + (0 - 0)) = v - c := by
    rw [max_eq_left (by linarith)]
    ring
  refine Prod.ext ?_ ?_
  · change rose2₁ _ = 0
    rw [h1, finMax_bool]
    simp only [PreContact.reduced, PreContact.net₁, historyBlind, binaryPre_cont_true,
      binaryPre_cont_false, binaryPre_cost₁_true, binaryPre_cost₁_false, hd1, hn1]
    exact m1
  · change rose2₂ _ = v - c
    rw [h2, finMax_bool, finMax_bool]
    simp only [PreContact.reduced, PreContact.net₁, PreContact.net₂, historyBlind,
      binaryPre_cont_true, binaryPre_cont_false, binaryPre_cost₁_true, binaryPre_cost₁_false,
      binaryPre_cost₂, hd1, hd2, hn1, hn2]
    rw [m1, m2]
    ring

/-- Under history-blind ROSE, for any positive cost the unique stage equilibrium is *not* to
build. -/
theorem rose2_merlin_stageNash_iff (v c : R) (hv : 0 ≤ v) (hc : 0 < c) (s : Bool) (u : Unit) :
    (binaryPre (doorGame v) c).IsStageNash (historyBlind rose2Rule) s u ↔ s = false := by
  have hd1 : (rose2Rule (doorGame v)).1 = 0 := by rw [rose2Rule_doorGame v hv]
  have hn1 : (rose2Rule (TwoPlayerGame.null : TwoPlayerGame Bool Unit R)).1 = 0 := by
    rw [rose2Rule_null]
  constructor
  · intro h
    cases s with
    | false => rfl
    | true =>
      have := h.1 false
      simp only [PreContact.net₁, historyBlind, binaryPre_cont_true, binaryPre_cont_false,
        binaryPre_cost₁_true, binaryPre_cost₁_false, hd1, hn1] at this
      linarith
  · rintro rfl
    refine ⟨fun s' => ?_, fun _ => le_rfl⟩
    cases s' <;> simp only [PreContact.net₁, historyBlind, binaryPre_cont_true,
      binaryPre_cont_false, binaryPre_cost₁_true, binaryPre_cost₁_false, hd1, hn1] <;> linarith

/-- **History-blind ROSE is not even weakly contact-time invariant** (productive side): for
`0 < c < v` building is efficient and ROSE on the full game yields `(0, v - c)`, but if
Merlin must choose before contact he does not build and the outcome is `(0, 0)`. -/
theorem rose2_merlin_not_weakly (v c : R) (hc : 0 < c) (hcv : c < v) :
    ¬ WeaklyContactTimeInvariantAt (binaryPre (doorGame v) c) (historyBlind rose2Rule)
      rose2Rule := by
  rintro ⟨s, u, hN, heq⟩
  have hv : 0 ≤ v := by linarith
  obtain rfl := (rose2_merlin_stageNash_iff v c hv hc s u).mp hN
  rw [rose2_merlin_full v c hc.le hcv.le] at heq
  have h2 := congrArg Prod.snd heq
  have hn2 : (rose2Rule (TwoPlayerGame.null : TwoPlayerGame Bool Unit R)).2 = 0 := by
    rw [rose2Rule_null]
  simp only [PreContact.lateOutcome, PreContact.net₂, historyBlind, binaryPre_cont_false,
    binaryPre_cost₂, hn2] at h2
  linarith

/-- The strong form fails as well. -/
theorem rose2_merlin_not_contactTimeInvariant (v c : R) (hc : 0 < c) (hcv : c < v) :
    ¬ ContactTimeInvariantAt (binaryPre (doorGame v) c) (historyBlind rose2Rule) rose2Rule :=
  fun h => rose2_merlin_not_weakly v c hc hcv h.weakly

/-- **ROSE at the root can be supported**: with a history-aware late rule (reimburse the
sunk cost, hand Arthur the rest), building is a stage equilibrium reproducing ROSE's
full-game outcome `(0, v - c)`. -/
theorem rose2_root_merlin_weaklyContactTimeInvariant (v c : R) (h0 : 0 ≤ c) (hcv : c ≤ v) :
    ∃ L : LateRule Bool Unit Bool Unit R,
      IsFeasibleAt L (binaryPre (doorGame v) c) ∧ IsSecureAt L (binaryPre (doorGame v) c) ∧
      WeaklyContactTimeInvariantAt (binaryPre (doorGame v) c) L rose2Rule := by
  have hv : 0 ≤ v := le_trans h0 hcv
  refine (weaklyContactTimeInvariant_iff _ rose2Rule (rose2_pareto _)).mpr
    ⟨true, (), merlin_efficient v c hcv h0, ?_, ?_⟩
  · rw [rose2_merlin_full v c h0 hcv, merlin_goAlone₁ v c h0]
  · rw [rose2_merlin_full v c h0 hcv, merlin_goAlone₂ v c hv]
    change (0 : R) ≤ v - c
    linarith

/-- **...but never robustly.** ROSE at the root leaves Merlin exactly at his go-it-alone
payoff, so under *any* feasible and secure late rule, not building is also a stage
equilibrium whenever building is. Strong contact-time invariance against ROSE is
impossible for `0 < c < v`: the investor needs a strictly positive share. -/
theorem rose2_root_merlin_not_strongly (v c : R) (hc : 0 < c) (hcv : c < v)
    (L : LateRule Bool Unit Bool Unit R)
    (hF : IsFeasibleAt L (binaryPre (doorGame v) c))
    (hS : IsSecureAt L (binaryPre (doorGame v) c)) :
    ¬ ContactTimeInvariantAt (binaryPre (doorGame v) c) L rose2Rule := by
  intro h
  have hfull := rose2_merlin_full v c hc.le hcv.le
  -- Not building can never reproduce the full-game outcome: the null game has no surplus.
  have hfalse : ¬ (binaryPre (doorGame v) c).IsStageNash L false () := by
    intro hN
    have heq := h false () hN
    rw [hfull] at heq
    have h1 : (L (binaryPre (doorGame v) c) false ()).1 - 0 = 0 := congrArg Prod.fst heq
    have h2 : (L (binaryPre (doorGame v) c) false ()).2 - 0 = v - c := congrArg Prod.snd heq
    have hf : (L (binaryPre (doorGame v) c) false ()).1 +
        (L (binaryPre (doorGame v) c) false ()).2 ≤
        maxSurplus (TwoPlayerGame.null : TwoPlayerGame Bool Unit R) := hF false ()
    rw [maxSurplus_null] at hf
    linarith
  -- So building must be the stage equilibrium, giving Merlin net `0`...
  have htrue : (binaryPre (doorGame v) c).IsStageNash L true () := by
    refine ⟨fun s' => ?_, fun _ => le_rfl⟩
    cases s' with
    | true => exact le_rfl
    | false =>
      by_contra hlt
      rw [not_le] at hlt
      exact hfalse ⟨fun s' => by cases s' <;> [exact le_rfl; exact hlt.le], fun _ => le_rfl⟩
  have heq := h true () htrue
  rw [hfull] at heq
  have h1 : (binaryPre (doorGame v) c).net₁ L true () = 0 := congrArg Prod.fst heq
  -- ...but then not building, which secures at least `0`, is an equilibrium too.
  apply hfalse
  refine ⟨fun s' => ?_, fun _ => le_rfl⟩
  have hs : (TwoPlayerGame.null : TwoPlayerGame Bool Unit R).security₁ ≤
      (L (binaryPre (doorGame v) c) false ()).1 := (hS false ()).1
  rw [security₁_null] at hs
  have hnf : (0 : R) ≤ (binaryPre (doorGame v) c).net₁ L false () := by
    have hdef : (binaryPre (doorGame v) c).net₁ L false () =
        (L (binaryPre (doorGame v) c) false ()).1 - 0 := rfl
    rw [hdef]
    linarith
  cases s' with
  | false => exact le_rfl
  | true => rw [h1]; exact hnf

/-- **The derived-default split on Merlin**: the go-it-alone point is `(0, 0)`, so the net
surplus `v - c` is split equally. Merlin is paid a strictly positive share for a productive
capability, with no baseline supplied. -/
theorem merlin_splitOutcome (v c : R) (h0 : 0 ≤ c) (hcv : c ≤ v) :
    (binaryPre (doorGame v) c).splitOutcome true () = ((v - c) / 2, (v - c) / 2) := by
  unfold PreContact.splitOutcome
  rw [merlin_goAlone₁ v c h0, merlin_goAlone₂ v c (le_trans h0 hcv),
    merlin_maxSurplus_full v c hcv h0]
  congr 1 <;> ring

/-- ...and for `c < v` it is **uniquely** supported: building is the only stage equilibrium
of a late rule that is Pareto in every continuation and secure. -/
theorem merlin_split_uniquelySupported (v c : R) (h0 : 0 ≤ c) (hcv : c < v) :
    ∃ L : LateRule Bool Unit Bool Unit R,
      IsParetoAt L (binaryPre (doorGame v) c) ∧ IsSecureAt L (binaryPre (doorGame v) c) ∧
      (binaryPre (doorGame v) c).UniquelySupports L ((v - c) / 2, (v - c) / 2) := by
  rw [← merlin_splitOutcome v c h0 hcv.le]
  refine splitOutcome_uniquelySupported _ true () (merlin_efficient v c hcv.le h0) ?_
  rw [merlin_goAlone₁ v c h0, merlin_goAlone₂ v c (by linarith),
    merlin_maxSurplus_full v c hcv.le h0]
  linarith

/-- CoCo on the bare door game splits the value equally: `(v / 2, v / 2)`. -/
theorem doorGame_coco (v : R) (hv : 0 ≤ v) :
    HasCoCoValue (doorGame v) (v / 2) (v / 2) := by
  refine ⟨v, 0, ⟨⟨true, (), by simp [doorGame]⟩, fun a _ => ?_⟩,
    ⟨false, (), fun _ => by simp [doorGame], fun a => ?_⟩, by ring, by ring⟩
  · cases a <;> simp [doorGame, hv]
  · cases a <;> simp [doorGame, hv]

/-- CoCo on the full Merlin game splits the net surplus equally: `((v - c) / 2, (v - c) / 2)`. -/
theorem merlin_full_coco (v c : R) (h0 : 0 ≤ c) (hcv : c ≤ v) :
    HasCoCoValue (binaryPre (doorGame v) c).full ((v - c) / 2) ((v - c) / 2) := by
  have hv : 0 ≤ v := le_trans h0 hcv
  refine ⟨v - c, 0, ⟨⟨(true, true), ((), ()), by simp [PreContact.full, doorGame]; ring⟩,
    fun x _ => ?_⟩, ⟨(false, false), ((), ()), fun _ => ?_, fun x => ?_⟩, by ring, by ring⟩
  · rcases x with ⟨s, a⟩
    cases s <;> cases a <;> simp [PreContact.full, TwoPlayerGame.null, doorGame] <;> linarith
  · simp [PreContact.full, TwoPlayerGame.null]
  · rcases x with ⟨s, a⟩
    cases s <;> cases a <;> simp [PreContact.full, TwoPlayerGame.null, doorGame] <;> linarith

end Merlin

/-! ### §6 Cruciatus: Destructive Capabilities & Derived Threat-Resistance -/

section Cruciatus

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Threat-resistance as a theorem (stand-alone capabilities).** Let `H` be a capability
with no surplus of its own (`maxSurplus H ≤ 0`: it can only redistribute or destroy) that
Player 1 can acquire at a positive cost `c`. Then *every* surplus-exhausting outcome supported
by a feasible, secure late rule is `(0, 0)`. This uses no threat-resistance axiom — only that
the outcome exhausts the surplus and that late rules respect security levels.

Two sharp boundaries of this theorem are formalized in §9:
1. If `H.security₁ > c` (profitable negative-sum predation), the theorem holds *vacuously*:
   no feasible, secure late rule supports any efficient outcome (`predation_unsupportable`).
2. It covers stand-alone destructive capabilities (`maxSurplus H ≤ 0`), not threats bundled
   with a productive capability (`bundledDoor_maximin_splitOutcome`, fixed in §10 via
   `undomFloor`). -/
theorem destructive_capability_earns_nothing {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (H : TwoPlayerGame A B R) (c : R) (hc : 0 < c)
    (hH : maxSurplus H ≤ 0) (o : R × R) (ho : o.1 + o.2 = maxSurplus (binaryPre H c).full)
    (L : LateRule Bool Unit A B R) (hF : IsFeasibleAt L (binaryPre H c))
    (hS : IsSecureAt L (binaryPre H c)) (hsup : (binaryPre H c).Supports L o) :
    o = (0, 0) := by
  have hM : maxSurplus (binaryPre H c).full = 0 := by
    rw [maxSurplus_binaryPre_full]
    exact max_eq_right (by linarith)
  obtain ⟨t₁, u, hEff, h₁, h₂⟩ := (supports_iff _ o ho).mp ⟨L, hF, hS, hsup⟩
  unfold PreContact.IsEfficient at hEff
  rw [hM] at hEff ho
  cases t₁ with
  | true =>
    simp only [binaryPre_cont_true, binaryPre_cost₁_true, binaryPre_cost₂] at hEff
    linarith
  | false =>
    have a : (TwoPlayerGame.null : TwoPlayerGame A B R).security₁ - 0 ≤ o.1 :=
      ((binaryPre H c).goAlone₁_le_iff u o.1).mp h₁ false
    rw [goAlone₂_binaryPre, binaryPre_cont_false, security₂_null] at h₂
    rw [security₁_null] at a
    exact Prod.ext (by change o.1 = 0; linarith) (by change o.2 = 0; linarith)

/-- A rule that agrees with the CoCo value wherever the latter exists. -/
def IsCoCoRule {A B : Type*} (V : BargainRule A B R) : Prop :=
  ∀ G c₁ c₂, HasCoCoValue G c₁ c₂ → V G = (c₁, c₂)

/-- The Cruciatus game: Player 1 may inflict harm `d` on passive Player 2, at no direct
gain. -/
def cruciatusGame (d : R) : TwoPlayerGame Bool Unit R where
  u₁ _ _ := 0
  u₂ t _ := if t then -d else 0

omit [IsStrictOrderedRing R] in
theorem cruciatusGame_security₁ (d : R) : (cruciatusGame d).security₁ = 0 := by
  rw [security₁_passive _ (), finMax_bool]
  simp [cruciatusGame]

theorem cruciatusGame_security₂ (d : R) (hd : 0 ≤ d) : (cruciatusGame d).security₂ = -d := by
  rw [security₂_passive _ (), finMin_bool]
  simp [cruciatusGame, hd]

theorem cruciatusGame_maxSurplus (d : R) (hd : 0 ≤ d) : maxSurplus (cruciatusGame d) = 0 := by
  rw [maxSurplus_passive _ (), finMax_bool]
  simp [cruciatusGame, hd]

theorem cruciatusGame_coco (d : R) (hd : 0 ≤ d) :
    HasCoCoValue (cruciatusGame d) (d / 2) (-(d / 2)) := by
  refine ⟨0, d, ⟨⟨false, (), by simp [cruciatusGame]⟩, fun a _ => ?_⟩,
    ⟨true, (), fun _ => by simp [cruciatusGame], fun a => ?_⟩, by ring, by ring⟩
  · cases a <;> simp [cruciatusGame, hd]
  · cases a <;> simp [cruciatusGame, hd]

omit [IsStrictOrderedRing R] in
theorem null_coco : HasCoCoValue (TwoPlayerGame.null : TwoPlayerGame Bool Unit R) 0 0 := by
  refine ⟨0, 0, ⟨⟨false, (), by simp [TwoPlayerGame.null]⟩,
    fun _ _ => by simp [TwoPlayerGame.null]⟩,
    ⟨false, (), fun _ => by simp [TwoPlayerGame.null], fun _ => by simp [TwoPlayerGame.null]⟩,
    by simp, by simp⟩

/-- **CoCo on the full Cruciatus game**: the mere *option* to build the device at cost `c`
already extracts `(d - c) / 2`, with nothing built. -/
theorem cruciatus_full_coco (d c : R) (h0 : 0 ≤ c) (hcd : c ≤ d) :
    HasCoCoValue (binaryPre (cruciatusGame d) c).full ((d - c) / 2) (-((d - c) / 2)) := by
  have hd : 0 ≤ d := le_trans h0 hcd
  refine ⟨0, d - c, ⟨⟨(false, false), ((), ()),
    by simp [PreContact.full, TwoPlayerGame.null]⟩,
    fun x _ => ?_⟩, ⟨(true, true), ((), ()), fun _ => ?_, fun x => ?_⟩, by ring, by ring⟩
  · rcases x with ⟨s, a⟩
    cases s <;> cases a <;> simp [PreContact.full, TwoPlayerGame.null, cruciatusGame] <;>
      linarith
  · simp [PreContact.full, cruciatusGame]
  · rcases x with ⟨s, a⟩
    cases s <;> cases a <;> simp [PreContact.full, TwoPlayerGame.null, cruciatusGame] <;>
      linarith

/-- **CoCo funds weapons**: for `c < d / 2`, building the device is the unique stage
equilibrium under any history-blind rule agreeing with CoCo. -/
theorem coco_arms_iff (V : BargainRule Bool Unit R) (hV : IsCoCoRule V) (d c : R)
    (hd : 0 ≤ d) (hc : c < d / 2) (s : Bool) (u : Unit) :
    (binaryPre (cruciatusGame d) c).IsStageNash (historyBlind V) s u ↔ s = true := by
  have hC := hV _ _ _ (cruciatusGame_coco d hd)
  have hN := hV _ _ _ (null_coco (R := R))
  constructor
  · intro h
    cases s with
    | true => rfl
    | false =>
      have := h.1 true
      simp only [PreContact.net₁, historyBlind, binaryPre_cont_true, binaryPre_cont_false,
        binaryPre_cost₁_true, binaryPre_cost₁_false, hC, hN] at this
      linarith
  · rintro rfl
    refine ⟨fun s' => ?_, fun _ => le_rfl⟩
    cases s' <;> simp only [PreContact.net₁, historyBlind, binaryPre_cont_true,
      binaryPre_cont_false, binaryPre_cost₁_true, binaryPre_cost₁_false, hC, hN] <;> linarith

/-- **History-blind CoCo is not even weakly contact-time invariant** (destructive side): for
`0 < c < d / 2` the device is built and `c` is wasted; the late outcome `(d / 2 - c, -d / 2)`
differs from CoCo on the full game, `((d - c) / 2, -(d - c) / 2)`, where nothing is built. -/
theorem coco_not_weakly (V : BargainRule Bool Unit R) (hV : IsCoCoRule V)
    (W : BargainRule (Bool × Bool) (Unit × Unit) R) (hW : IsCoCoRule W) (d c : R) (hc : 0 < c)
    (hcd : c < d / 2) :
    ¬ WeaklyContactTimeInvariantAt (binaryPre (cruciatusGame d) c) (historyBlind V) W := by
  rintro ⟨s, u, hN, heq⟩
  have hd : 0 ≤ d := by linarith
  obtain rfl := (coco_arms_iff V hV d c hd hcd s u).mp hN
  rw [hW _ _ _ (cruciatus_full_coco d c hc.le (by linarith))] at heq
  have h2 := congrArg Prod.snd heq
  have hC := hV _ _ _ (cruciatusGame_coco d hd)
  simp only [PreContact.lateOutcome, PreContact.net₂, historyBlind, binaryPre_cont_true,
    binaryPre_cost₂, hC] at h2
  linarith

/-- The strong form fails as well. -/
theorem coco_not_contactTimeInvariant (V : BargainRule Bool Unit R) (hV : IsCoCoRule V)
    (W : BargainRule (Bool × Bool) (Unit × Unit) R) (hW : IsCoCoRule W) (d c : R) (hc : 0 < c)
    (hcd : c < d / 2) :
    ¬ ContactTimeInvariantAt (binaryPre (cruciatusGame d) c) (historyBlind V) W :=
  fun h => coco_not_weakly V hV W hW d c hc hcd h.weakly

/-- **CoCo at the root is unsupportable.** For `0 < c < d`, CoCo on the full game pays
`(d - c) / 2` for the unbuilt device. No feasible, secure late rule — history-aware or not —
has a stage equilibrium reproducing that outcome: the victim can simply keep their security
level `0`. -/
theorem coco_root_cruciatus_unsupportable (W : BargainRule (Bool × Bool) (Unit × Unit) R)
    (hW : IsCoCoRule W) (d c : R) (hc : 0 < c) (hcd : c < d)
    (L : LateRule Bool Unit Bool Unit R) (hF : IsFeasibleAt L (binaryPre (cruciatusGame d) c))
    (hS : IsSecureAt L (binaryPre (cruciatusGame d) c)) :
    ¬ WeaklyContactTimeInvariantAt (binaryPre (cruciatusGame d) c) L W := by
  intro hsup
  have hd : 0 ≤ d := by linarith
  have hWv := hW _ _ _ (cruciatus_full_coco d c hc.le hcd.le)
  have hM : maxSurplus (binaryPre (cruciatusGame d) c).full = 0 := by
    rw [maxSurplus_binaryPre_full, cruciatusGame_maxSurplus d hd]
    exact max_eq_right (by linarith)
  have key := destructive_capability_earns_nothing (cruciatusGame d) c hc
    (le_of_eq (cruciatusGame_maxSurplus d hd)) (W (binaryPre (cruciatusGame d) c).full)
    (by rw [hWv, hM]; change (d - c) / 2 + -((d - c) / 2) = 0; ring) L hF hS hsup
  rw [hWv] at key
  have h1 : (d - c) / 2 = 0 := congrArg Prod.fst key
  linarith

/-- The derived-default split pays nothing for a threat that must be acquired. -/
theorem cruciatus_acquired_splitOutcome (d c : R) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    (binaryPre (cruciatusGame d) c).splitOutcome false () = (0, 0) := by
  unfold PreContact.splitOutcome
  rw [goAlone₁_binaryPre, goAlone₂_binaryPre, binaryPre_cont_false, security₂_null,
    maxSurplus_binaryPre_full, cruciatusGame_maxSurplus d hd, cruciatusGame_security₁,
    max_eq_right (by linarith : (0 : R) - c ≤ 0)]
  congr 1 <;> ring

/-- **The limit of the result.** A threat that is *already held*, at no cost and with no
history, is still paid `d / 2` by the derived default: the victim's security level is `-d`,
so the split coincides with CoCo. Derived threat-resistance covers capabilities that must be
acquired, not ones that arrive as a windfall. -/
theorem cruciatus_endowed_splitOutcome (d : R) (hd : 0 ≤ d) :
    (PreContact.trivial (cruciatusGame d)).splitOutcome () () = (d / 2, -(d / 2)) := by
  rw [splitOutcome_trivial, cruciatusGame_security₁, cruciatusGame_security₂ d hd,
    cruciatusGame_maxSurplus d hd]
  congr 1 <;> ring

end Cruciatus

/-! ### §7 Sale: A Seller Earns a Margin -/

section Sale

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A one-way sale: Player 1 holds a good worth `r` to them and `v` to passive Player 2,
and chooses whether to hand it over. -/
def saleGame (r v : R) : TwoPlayerGame Bool Unit R where
  u₁ g _ := if g then 0 else r
  u₂ g _ := if g then v else 0

omit [IsStrictOrderedRing R] in
theorem saleGame_security₁ (r v : R) (hr : 0 ≤ r) : (saleGame r v).security₁ = r := by
  rw [security₁_passive _ (), finMax_bool]
  simp [saleGame, hr]

omit [IsStrictOrderedRing R] in
theorem saleGame_security₂ (r v : R) (hv : 0 ≤ v) : (saleGame r v).security₂ = 0 := by
  rw [security₂_passive _ (), finMin_bool]
  simp [saleGame, hv]

omit [IsStrictOrderedRing R] in
theorem saleGame_maxSurplus (r v : R) (hrv : r ≤ v) : maxSurplus (saleGame r v) = v := by
  rw [maxSurplus_passive _ (), finMax_bool]
  simp [saleGame, hrv]

/-- **The derived-default split on a sale**: the seller gets their reservation value plus
half the gains from trade, `r + (v - r) / 2`. (ROSE gives the seller only `r`.) -/
theorem sale_splitOutcome (r v : R) (hr : 0 ≤ r) (hrv : r ≤ v) :
    (PreContact.trivial (saleGame r v)).splitOutcome () () =
      (r + (v - r) / 2, (v - r) / 2) := by
  rw [splitOutcome_trivial, saleGame_security₁ r v hr, saleGame_security₂ r v (le_trans hr hrv),
    saleGame_maxSurplus r v hrv]
  congr 1 <;> ring

/-- By contrast, ROSE sells at reservation value: `(r, v - r)`. -/
theorem rose2Rule_saleGame (r v : R) (hr : 0 ≤ r) (hrv : r ≤ v) :
    rose2Rule (saleGame r v) = (r, v - r) := by
  obtain ⟨h1, h2⟩ := rose2_passive (saleGame r v) ()
  have hs : finMax (fun a => (saleGame r v).u₁ a ()) = r := by
    rw [finMax_bool]
    simp [saleGame, hr]
  refine Prod.ext ?_ ?_
  · change rose2₁ _ = r
    rw [h1, hs]
  · change rose2₂ _ = v - r
    rw [h2, hs, ← maxSurplus_passive, saleGame_maxSurplus r v hrv]

/-- CoCo on a sale matches the derived-default split: `(r + (v - r) / 2, (v - r) / 2)`. -/
theorem saleGame_coco (r v : R) (hr : 0 ≤ r) (hrv : r ≤ v) :
    HasCoCoValue (saleGame r v) (r + (v - r) / 2) ((v - r) / 2) := by
  have hv : 0 ≤ v := le_trans hr hrv
  refine ⟨v, r, ⟨⟨true, (), by simp [saleGame]⟩, fun a _ => ?_⟩,
    ⟨false, (), fun _ => by simp [saleGame], fun a => ?_⟩, by ring, by ring⟩
  · cases a <;> simp [saleGame, hrv]
  · cases a with
    | true => simp [saleGame]; linarith
    | false => simp [saleGame]

end Sale

/-! ### §8 History-Blind Impossibility -/

section Impossibility

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Contact-time invariance forces full appropriation (Player 1 invests).** Let `V` be a
history-blind Pareto late rule and `H` a continuation game with positive surplus. If `V` is
even *weakly* contact-time invariant against Pareto early rules for every sunk cost
`0 < c < maxSurplus H`, then `V` must pay the investor the entire surplus of `H` above their
null-game payoff. -/
theorem weaklyContactTimeInvariant_forces_full_appropriation₁
    (H : TwoPlayerGame A B R) (V : BargainRule A B R) (hV : IsParetoRule V)
    (E : R → BargainRule (Bool × A) (Unit × B) R) (hE : ∀ c, IsParetoRule (E c))
    (hw : 0 < maxSurplus H)
    (hCTI : ∀ c, 0 < c → c < maxSurplus H →
      WeaklyContactTimeInvariantAt (binaryPre H c) (historyBlind V) (E c)) :
    (V TwoPlayerGame.null).1 + maxSurplus H ≤ (V H).1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc0, hcw, hcx⟩ :
      ∃ c, 0 < c ∧ c < maxSurplus H ∧ (V H).1 - (V TwoPlayerGame.null).1 < c := by
    refine ⟨max (((V H).1 - (V TwoPlayerGame.null).1 + maxSurplus H) / 2) (maxSurplus H / 2),
      ?_, ?_, ?_⟩
    · exact lt_max_of_lt_right (by linarith)
    · exact max_lt (by linarith) (by linarith)
    · exact lt_max_of_lt_left (by linarith)
  obtain ⟨s, u, hN, h⟩ := hCTI c hc0 hcw
  cases s with
  | true =>
    have := hN.1 false
    simp only [PreContact.net₁, historyBlind, binaryPre_cont_true, binaryPre_cont_false,
      binaryPre_cost₁_true, binaryPre_cost₁_false] at this
    linarith
  | false =>
    have hsum := hE c (binaryPre H c).full
    rw [← h] at hsum
    have hle := (binaryPre H c).surplus_le_full true ()
    have hnull := hV (TwoPlayerGame.null : TwoPlayerGame A B R)
    rw [maxSurplus_null] at hnull
    simp only [PreContact.lateOutcome, PreContact.net₁, PreContact.net₂, historyBlind,
      binaryPre_cont_true, binaryPre_cont_false, binaryPre_cost₁_true, binaryPre_cost₁_false,
      binaryPre_cost₂] at hsum hle
    linarith

/-- **Contact-time invariance forces full appropriation (Player 2 invests).** -/
theorem weaklyContactTimeInvariant_forces_full_appropriation₂
    (H : TwoPlayerGame A B R) (V : BargainRule A B R) (hV : IsParetoRule V)
    (E : R → BargainRule (Unit × A) (Bool × B) R) (hE : ∀ c, IsParetoRule (E c))
    (hw : 0 < maxSurplus H)
    (hCTI : ∀ c, 0 < c → c < maxSurplus H →
      WeaklyContactTimeInvariantAt (binaryPre₂ H c) (historyBlind V) (E c)) :
    (V TwoPlayerGame.null).2 + maxSurplus H ≤ (V H).2 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc0, hcw, hcx⟩ :
      ∃ c, 0 < c ∧ c < maxSurplus H ∧ (V H).2 - (V TwoPlayerGame.null).2 < c := by
    refine ⟨max (((V H).2 - (V TwoPlayerGame.null).2 + maxSurplus H) / 2) (maxSurplus H / 2),
      ?_, ?_, ?_⟩
    · exact lt_max_of_lt_right (by linarith)
    · exact max_lt (by linarith) (by linarith)
    · exact lt_max_of_lt_left (by linarith)
  obtain ⟨u, s, hN, h⟩ := hCTI c hc0 hcw
  cases s with
  | true =>
    have := hN.2 false
    simp only [PreContact.net₂, historyBlind, binaryPre₂_cont_true, binaryPre₂_cont_false,
      binaryPre₂_cost₂_true, binaryPre₂_cost₂_false] at this
    linarith
  | false =>
    have hsum := hE c (binaryPre₂ H c).full
    rw [← h] at hsum
    have hle := (binaryPre₂ H c).surplus_le_full () true
    have hnull := hV (TwoPlayerGame.null : TwoPlayerGame A B R)
    rw [maxSurplus_null] at hnull
    simp only [PreContact.lateOutcome, PreContact.net₁, PreContact.net₂, historyBlind,
      binaryPre₂_cont_true, binaryPre₂_cont_false, binaryPre₂_cost₂_true,
      binaryPre₂_cost₂_false, binaryPre₂_cost₁] at hsum hle
    linarith

/-- **No history-blind Pareto rule is even weakly contact-time invariant for both possible
investors.** The same continuation game `H` can arise because Player 1 sank a cost, or
because Player 2 did. A history-blind rule cannot tell which, yet would have to hand each
the whole surplus. No anonymity or symmetry assumption is needed. -/
theorem no_historyBlind_pareto_weaklyContactTimeInvariant
    (H : TwoPlayerGame A B R) (V : BargainRule A B R) (hV : IsParetoRule V)
    (E₁ : R → BargainRule (Bool × A) (Unit × B) R) (hE₁ : ∀ c, IsParetoRule (E₁ c))
    (E₂ : R → BargainRule (Unit × A) (Bool × B) R) (hE₂ : ∀ c, IsParetoRule (E₂ c))
    (hw : 0 < maxSurplus H) :
    ¬ ((∀ c, 0 < c → c < maxSurplus H →
          WeaklyContactTimeInvariantAt (binaryPre H c) (historyBlind V) (E₁ c)) ∧
       (∀ c, 0 < c → c < maxSurplus H →
          WeaklyContactTimeInvariantAt (binaryPre₂ H c) (historyBlind V) (E₂ c))) := by
  rintro ⟨h1, h2⟩
  have k1 := weaklyContactTimeInvariant_forces_full_appropriation₁ H V hV E₁ hE₁ hw h1
  have k2 := weaklyContactTimeInvariant_forces_full_appropriation₂ H V hV E₂ hE₂ hw h2
  have hH := hV H
  have hnull := hV (TwoPlayerGame.null : TwoPlayerGame A B R)
  rw [maxSurplus_null] at hnull
  linarith

end Impossibility

/-! ### §9 Boundaries of Pure-Maximin Security: Predation, Suicidal, & Bundled Threats -/

section Boundaries

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! #### 9.1 Profitable negative-sum predation -/

/-- A theft / predation continuation: Player 1 can steal `g` from Player 2 at deadweight
loss `l`, or do nothing (`false ↦ (0, 0)`). -/
def predationGame (g l : R) : TwoPlayerGame Bool Unit R where
  u₁ s _ := if s then g else 0
  u₂ s _ := if s then -(g + l) else 0

theorem predationGame_maxSurplus (g l : R) (hl : 0 ≤ l) :
    maxSurplus (predationGame g l) = 0 := by
  rw [maxSurplus_passive _ (), finMax_bool]
  apply le_antisymm
  · exact max_le (by simp [predationGame]; linarith) (by simp [predationGame])
  · exact le_max_of_le_right (by simp [predationGame])

omit [IsStrictOrderedRing R] in
theorem predationGame_security₁ (g l : R) (hg : 0 ≤ g) :
    (predationGame g l).security₁ = g := by
  rw [security₁_passive _ (), finMax_bool]
  simp [predationGame, hg]

/-- **Profitable predation is unsupportable by any feasible, secure late rule.**
When acquiring a negative-sum theft device costs `0 < c < g`, not building (`false`) is the
only efficient stage move, so `maxSurplus P.full = 0`. Yet Player 1's go-it-alone value is
`g - c > 0`, while Player 2's security level after `false` is `0`. Ex-post security in the
null continuation prevents Player 2 from credibly bribing Player 1 after `false`, so no
feasible, secure late rule supports any efficient outcome (`destructive_capability_earns_nothing`
holds vacuously here). -/
theorem predation_unsupportable (g l c : R) (hc : 0 < c) (hcg : c < g) (hl : 0 ≤ l) :
    ¬ ∃ o : R × R, o.1 + o.2 = maxSurplus (binaryPre (predationGame g l) c).full ∧
      ∃ L : LateRule Bool Unit Bool Unit R,
        IsFeasibleAt L (binaryPre (predationGame g l) c) ∧
        IsSecureAt L (binaryPre (predationGame g l) c) ∧
        (binaryPre (predationGame g l) c).Supports L o := by
  rintro ⟨o, ho, L, hF, hS, hsup⟩
  have hM : maxSurplus (binaryPre (predationGame g l) c).full = 0 := by
    rw [maxSurplus_binaryPre_full, predationGame_maxSurplus g l hl]
    exact max_eq_right (by linarith)
  obtain ⟨t₁, u, hEff, h₁, h₂⟩ := (supports_iff _ o ho).mp ⟨L, hF, hS, hsup⟩
  unfold PreContact.IsEfficient at hEff
  rw [hM] at hEff ho
  cases t₁ with
  | true =>
    simp only [binaryPre_cont_true, binaryPre_cost₁_true, binaryPre_cost₂,
      predationGame_maxSurplus g l hl] at hEff
    linarith
  | false =>
    have hga₁ : g - c ≤ o.1 := by
      have h := (binaryPre (predationGame g l) c).goAlone₁_le_iff u o.1 |>.mp h₁ true
      simp only [binaryPre_cont_true, binaryPre_cost₁_true,
        predationGame_security₁ g l (by linarith)] at h
      exact h
    rw [goAlone₂_binaryPre, binaryPre_cont_false, security₂_null] at h₂
    linarith

/-! #### 9.2 Endowed costly & suicidal threats -/

/-- A costly threat: Player 1 can inflict harm `d` on passive Player 2 at personal cost `ε`,
or keep the peace `(0, 0)`. When `ε > d > 0` the threat is *suicidal* (hurts Player 1 more
than Player 2); when `0 < ε < d` it is an asymmetric costly threat. -/
def costlyCruciatusGame (ε d : R) : TwoPlayerGame Bool Unit R where
  u₁ t _ := if t then -ε else 0
  u₂ t _ := if t then -d else 0

theorem costlyCruciatusGame_maxSurplus (ε d : R) (hε : 0 ≤ ε) (hd : 0 ≤ d) :
    maxSurplus (costlyCruciatusGame ε d) = 0 := by
  rw [maxSurplus_passive _ (), finMax_bool]
  apply le_antisymm
  · exact max_le (by simp [costlyCruciatusGame]; linarith) (by simp [costlyCruciatusGame])
  · exact le_max_of_le_right (by simp [costlyCruciatusGame])

theorem costlyCruciatusGame_security₁ (ε d : R) (hε : 0 ≤ ε) :
    (costlyCruciatusGame ε d).security₁ = 0 := by
  rw [security₁_passive _ (), finMax_bool]
  simp [costlyCruciatusGame, hε]

theorem costlyCruciatusGame_security₂ (ε d : R) (hd : 0 ≤ d) :
    (costlyCruciatusGame ε d).security₂ = -d := by
  rw [security₂_passive _ (), finMin_bool]
  simp [costlyCruciatusGame, hd]

/-- On a suicidal threat (`0 ≤ d ≤ ε`), CoCo pays `0`: the threat loses in the difference game
`u₁ - u₂`. -/
theorem costlyCruciatusGame_coco_suicidal (ε d : R) (hd : 0 ≤ d) (hde : d ≤ ε) :
    HasCoCoValue (costlyCruciatusGame ε d) 0 0 := by
  refine ⟨0, 0, ⟨⟨false, (), by simp [costlyCruciatusGame]⟩, fun a _ => ?_⟩,
    ⟨false, (), fun _ => by simp [costlyCruciatusGame], fun a => ?_⟩, by ring, by ring⟩
  · cases a with
    | true => simp [costlyCruciatusGame]; linarith
    | false => simp [costlyCruciatusGame]
  · cases a with
    | true => simp [costlyCruciatusGame]; linarith
    | false => simp [costlyCruciatusGame]

/-- On an asymmetric costly threat (`0 ≤ ε ≤ d`), CoCo still extracts `(d - ε) / 2`. -/
theorem costlyCruciatusGame_coco_extort (ε d : R) (hε : 0 ≤ ε) (hed : ε ≤ d) :
    HasCoCoValue (costlyCruciatusGame ε d) ((d - ε) / 2) (-((d - ε) / 2)) := by
  refine ⟨0, d - ε, ⟨⟨false, (), by simp [costlyCruciatusGame]⟩, fun a _ => ?_⟩,
    ⟨true, (), fun _ => by simp [costlyCruciatusGame], fun a => ?_⟩, by ring, by ring⟩
  · cases a with
    | true => simp [costlyCruciatusGame]; linarith
    | false => simp [costlyCruciatusGame]
  · cases a with
    | true => simp [costlyCruciatusGame]
    | false => simp [costlyCruciatusGame]; linarith

/-- **Pure-maximin `splitOutcome` pays `d / 2` even for a suicidal threat** (worse than CoCo
when `ε ≥ d`): because `security₂ = max_b min_a u₂` ignores `u₁`, even an action costing
Player 1 `ε = 1000` tanks Player 2's security level to `-d`. -/
theorem costlyCruciatus_maximin_splitOutcome (ε d : R) (hε : 0 ≤ ε) (hd : 0 ≤ d) :
    (PreContact.trivial (costlyCruciatusGame ε d)).splitOutcome () () =
      (d / 2, -(d / 2)) := by
  rw [splitOutcome_trivial, costlyCruciatusGame_security₁ ε d hε,
    costlyCruciatusGame_security₂ ε d hd, costlyCruciatusGame_maxSurplus ε d hε hd]
  congr 1 <;> ring

/-! #### 9.3 Bundled acquired costly threat -/

/-- A productive door (`v`) bundled with a costly or suicidal threat (`(-ε, -d)`):
* `some true ↦ (0, v)` (open door),
* `some false ↦ (0, 0)` (leave closed),
* `none ↦ (-ε, -d)` (execute costly/suicidal threat). -/
def bundledDoorGame (v ε d : R) : TwoPlayerGame (Option Bool) Unit R where
  u₁ a _ := match a with
    | some true => 0
    | some false => 0
    | none => -ε
  u₂ a _ := match a with
    | some true => v
    | some false => 0
    | none => -d

theorem bundledDoorGame_maxSurplus (v ε d : R) (hv : 0 ≤ v) (hε : 0 ≤ ε) (hd : 0 ≤ d) :
    maxSurplus (bundledDoorGame v ε d) = v := by
  rw [maxSurplus_passive _ ()]
  apply le_antisymm
  · refine finMax_le_iff.mpr fun a => ?_
    rcases a with _ | (_ | _)
    · simp [bundledDoorGame]; linarith
    · simp [bundledDoorGame, hv]
    · simp [bundledDoorGame]
  · exact le_trans (by simp [bundledDoorGame])
      (le_finMax (fun a => (bundledDoorGame v ε d).u₁ a () + (bundledDoorGame v ε d).u₂ a ())
        (some true))

theorem bundledDoorGame_security₁ (v ε d : R) (hε : 0 ≤ ε) :
    (bundledDoorGame v ε d).security₁ = 0 := by
  rw [security₁_passive _ ()]
  apply le_antisymm
  · refine finMax_le_iff.mpr fun a => ?_
    rcases a with _ | (_ | _)
    · simp [bundledDoorGame, hε]
    · simp [bundledDoorGame]
    · simp [bundledDoorGame]
  · exact le_trans (by simp [bundledDoorGame])
      (le_finMax (fun a => (bundledDoorGame v ε d).u₁ a ()) (some true))

theorem bundledDoorGame_security₂ (v ε d : R) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    (bundledDoorGame v ε d).security₂ = -d := by
  rw [security₂_passive _ ()]
  apply le_antisymm
  · exact le_trans
      (finMin_le (fun a => (bundledDoorGame v ε d).u₂ a ()) none)
      (by simp [bundledDoorGame])
  · refine le_finMin_iff.mpr fun a => ?_
    rcases a with _ | (_ | _)
    · simp [bundledDoorGame]
    · simp [bundledDoorGame, hd]
    · simp [bundledDoorGame]; linarith

/-- **Bundling a costly or suicidal threat with a productive capability breaks pure-maximin
threat-resistance.** Even though the capability is *acquired* at cost `c` (so `t₁ = true` is
efficient), pure maximin evaluates `goAlone₂ true = -d`, shifting `d / 2` from Player 2 to
Player 1 regardless of how large the threatener's self-cost `ε` is. -/
theorem bundledDoor_maximin_splitOutcome (v ε d c : R) (h0 : 0 ≤ c) (hcv : c ≤ v)
    (hε : 0 ≤ ε) (hd : 0 ≤ d) :
    (binaryPre (bundledDoorGame v ε d) c).splitOutcome true () =
      ((v - c + d) / 2, (v - c - d) / 2) := by
  have hv : 0 ≤ v := le_trans h0 hcv
  unfold PreContact.splitOutcome
  rw [goAlone₁_binaryPre, bundledDoorGame_security₁ v ε d hε,
    max_eq_right (by linarith : (0 : R) - c ≤ 0),
    goAlone₂_binaryPre, binaryPre_cont_true, bundledDoorGame_security₂ v ε d hv hd,
    maxSurplus_binaryPre_full, bundledDoorGame_maxSurplus v ε d hv hε hd,
    max_eq_left (by linarith : (0 : R) ≤ v - c)]
  congr 1 <;> ring

end Boundaries

/-! ### §10 Generalized Continuation Floors & IESDS (Undominated-Opponent) Security -/

section Floors

variable {S₁ S₂ A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A **continuation floor** assigns each continuation game `G` a pair of guaranteed payoffs
`(val₁ G, val₂ G)` that jointly fit inside `maxSurplus G`. Pure maximin (`maximinFloor`) is
the weakest adversarial instance; iterated strict-dominance security (`iesdsFloor k`, in
particular `undomFloor := iesdsFloor 1`) gives strictly stronger non-suicidal guarantees. -/
structure ContinuationFloor (A B R : Type*) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  val₁ : TwoPlayerGame A B R → R
  val₂ : TwoPlayerGame A B R → R
  add_le_maxSurplus : ∀ G, val₁ G + val₂ G ≤ maxSurplus G

/-- Pure-maximin security as a `ContinuationFloor`. -/
def maximinFloor : ContinuationFloor A B R where
  val₁ := TwoPlayerGame.security₁
  val₂ := TwoPlayerGame.security₂
  add_le_maxSurplus := security_add_le_maxSurplus

/-- `L` respects continuation floor `F` in every continuation of `P`. -/
def IsFloorSecureAt (F : ContinuationFloor A B R) (L : LateRule S₁ S₂ A B R)
    (P : PreContact S₁ S₂ A B R) : Prop :=
  ∀ s₁ s₂, F.val₁ (P.cont s₁ s₂) ≤ (L P s₁ s₂).1 ∧ F.val₂ (P.cont s₁ s₂) ≤ (L P s₁ s₂).2

theorem isFloorSecureAt_maximin_iff (L : LateRule S₁ S₂ A B R) (P : PreContact S₁ S₂ A B R) :
    IsFloorSecureAt maximinFloor L P ↔ IsSecureAt L P := Iff.rfl

/-- A pointwise higher floor imposes a strictly stronger security constraint on late rules. -/
theorem floor_mono_secure {F₁ F₂ : ContinuationFloor A B R}
    (h₁ : ∀ G, F₁.val₁ G ≤ F₂.val₁ G) (h₂ : ∀ G, F₁.val₂ G ≤ F₂.val₂ G)
    {L : LateRule S₁ S₂ A B R} {P : PreContact S₁ S₂ A B R}
    (hS : IsFloorSecureAt F₂ L P) : IsFloorSecureAt F₁ L P :=
  fun s₁ s₂ => ⟨le_trans (h₁ _) (hS s₁ s₂).1, le_trans (h₂ _) (hS s₁ s₂).2⟩

variable [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]

/-- Player 1's `F`-floor go-it-alone value against `t₂`. -/
def PreContact.goAloneF₁ (F : ContinuationFloor A B R) (P : PreContact S₁ S₂ A B R)
    (t₂ : S₂) : R :=
  finMax fun s₁ => F.val₁ (P.cont s₁ t₂) - P.cost₁ s₁

/-- Player 2's `F`-floor go-it-alone value against `t₁`. -/
def PreContact.goAloneF₂ (F : ContinuationFloor A B R) (P : PreContact S₁ S₂ A B R)
    (t₁ : S₁) : R :=
  finMax fun s₂ => F.val₂ (P.cont t₁ s₂) - P.cost₂ s₂

omit [Fintype S₂] [Nonempty S₂] in
theorem PreContact.goAloneF₁_le_iff (F : ContinuationFloor A B R) (P : PreContact S₁ S₂ A B R)
    (t₂ : S₂) (x : R) :
    P.goAloneF₁ F t₂ ≤ x ↔ ∀ s₁, F.val₁ (P.cont s₁ t₂) - P.cost₁ s₁ ≤ x :=
  finMax_le_iff

omit [Fintype S₁] [Nonempty S₁] in
theorem PreContact.goAloneF₂_le_iff (F : ContinuationFloor A B R) (P : PreContact S₁ S₂ A B R)
    (t₁ : S₁) (x : R) :
    P.goAloneF₂ F t₁ ≤ x ↔ ∀ s₂, F.val₂ (P.cont t₁ s₂) - P.cost₂ s₂ ≤ x :=
  finMax_le_iff

/-- The Pareto-everywhere target rule parameterized by floor `F`. -/
def targetRuleF [DecidableEq S₁] [DecidableEq S₂] (F : ContinuationFloor A B R)
    (o : R × R) (t₁ : S₁) (t₂ : S₂) : LateRule S₁ S₂ A B R := fun P s₁ s₂ =>
  if s₁ = t₁ ∧ s₂ = t₂ then (o.1 + P.cost₁ t₁, o.2 + P.cost₂ t₂)
  else if s₂ = t₂ then
    (F.val₁ (P.cont s₁ s₂), maxSurplus (P.cont s₁ s₂) - F.val₁ (P.cont s₁ s₂))
  else (maxSurplus (P.cont s₁ s₂) - F.val₂ (P.cont s₁ s₂), F.val₂ (P.cont s₁ s₂))

/-- The derived-default split parameterized by continuation floor `F`. -/
def PreContact.splitOutcomeF (F : ContinuationFloor A B R) (P : PreContact S₁ S₂ A B R)
    (t₁ : S₁) (t₂ : S₂) : R × R :=
  (P.goAloneF₁ F t₂ + (maxSurplus P.full - P.goAloneF₁ F t₂ - P.goAloneF₂ F t₁) / 2,
   P.goAloneF₂ F t₁ + (maxSurplus P.full - P.goAloneF₁ F t₂ - P.goAloneF₂ F t₁) / 2)

theorem PreContact.splitOutcomeF_sum (F : ContinuationFloor A B R) (P : PreContact S₁ S₂ A B R)
    (t₁ : S₁) (t₂ : S₂) :
    (P.splitOutcomeF F t₁ t₂).1 + (P.splitOutcomeF F t₁ t₂).2 = maxSurplus P.full := by
  change (_ + _ / 2) + (_ + _ / 2) = _
  ring

theorem targetRuleF_spec [DecidableEq S₁] [DecidableEq S₂] (F : ContinuationFloor A B R)
    (o : R × R) (t₁ : S₁) (t₂ : S₂) (P : PreContact S₁ S₂ A B R)
    (hEff : P.IsEfficient t₁ t₂) (ho : o.1 + o.2 = maxSurplus P.full)
    (h₁ : P.goAloneF₁ F t₂ ≤ o.1) (h₂ : P.goAloneF₂ F t₁ ≤ o.2) :
    IsParetoAt (targetRuleF F o t₁ t₂) P ∧ IsFloorSecureAt F (targetRuleF F o t₁ t₂) P ∧
      P.IsStageNash (targetRuleF F o t₁ t₂) t₁ t₂ ∧
      P.lateOutcome (targetRuleF F o t₁ t₂) t₁ t₂ = o := by
  unfold PreContact.IsEfficient at hEff
  have hD₁ := (P.goAloneF₁_le_iff F t₂ o.1).mp h₁
  have hD₂ := (P.goAloneF₂_le_iff F t₁ o.2).mp h₂
  refine ⟨fun s₁ s₂ => ?_, fun s₁ s₂ => ?_, ⟨fun s₁' => ?_, fun s₂' => ?_⟩, ?_⟩
  · by_cases e₂ : s₂ = t₂
    · rw [e₂]
      by_cases e₁ : s₁ = t₁
      · rw [e₁]; simp only [targetRuleF, and_self, ↓reduceIte]; linarith
      · simp only [targetRuleF, e₁, false_and, ↓reduceIte]; ring
    · simp only [targetRuleF, e₂, and_false, ↓reduceIte]; ring
  · by_cases e₂ : s₂ = t₂
    · rw [e₂]
      by_cases e₁ : s₁ = t₁
      · rw [e₁]; simp only [targetRuleF, and_self, ↓reduceIte]
        have a := hD₁ t₁; have b := hD₂ t₂
        exact ⟨by linarith, by linarith⟩
      · simp only [targetRuleF, e₁, false_and, ↓reduceIte]
        have hs := F.add_le_maxSurplus (P.cont s₁ t₂)
        exact ⟨le_rfl, by linarith⟩
    · simp only [targetRuleF, e₂, and_false, ↓reduceIte]
      have hs := F.add_le_maxSurplus (P.cont s₁ s₂)
      exact ⟨by linarith, le_rfl⟩
  · unfold PreContact.net₁
    by_cases e : s₁' = t₁
    · rw [e]
    · simp only [targetRuleF, e, false_and, ↓reduceIte, and_self]
      have a := hD₁ s₁'
      linarith
  · unfold PreContact.net₂
    by_cases e : s₂' = t₂
    · rw [e]
    · simp only [targetRuleF, e, and_false, ↓reduceIte, and_self]
      have b := hD₂ s₂'
      linarith
  · unfold PreContact.lateOutcome PreContact.net₁ PreContact.net₂
    simp only [targetRuleF, and_self, ↓reduceIte]
    refine Prod.ext ?_ ?_ <;> simp

omit [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
theorem targetRuleF_strict [DecidableEq S₁] [DecidableEq S₂] (F : ContinuationFloor A B R)
    (o : R × R) (t₁ : S₁) (t₂ : S₂) (P : PreContact S₁ S₂ A B R)
    (h₁ : ∀ s₁, s₁ ≠ t₁ → F.val₁ (P.cont s₁ t₂) - P.cost₁ s₁ < o.1)
    (h₂ : ∀ s₂, s₂ ≠ t₂ → F.val₂ (P.cont t₁ s₂) - P.cost₂ s₂ < o.2) :
    P.IsStrictStageNash (targetRuleF F o t₁ t₂) t₁ t₂ := by
  refine ⟨fun s₁' e => ?_, fun s₂' e => ?_⟩
  · unfold PreContact.net₁
    simp only [targetRuleF, e, false_and, ↓reduceIte, and_self]
    have a := h₁ s₁' e; linarith
  · unfold PreContact.net₂
    simp only [targetRuleF, e, and_false, ↓reduceIte, and_self]
    have b := h₂ s₂' e; linarith

theorem supportsF_necessary {F : ContinuationFloor A B R} {P : PreContact S₁ S₂ A B R}
    {L : LateRule S₁ S₂ A B R} {o : R × R} {t₁ : S₁} {t₂ : S₂}
    (hF : IsFeasibleAt L P) (hS : IsFloorSecureAt F L P)
    (hN : P.IsStageNash L t₁ t₂) (hout : P.lateOutcome L t₁ t₂ = o)
    (ho : o.1 + o.2 = maxSurplus P.full) :
    P.IsEfficient t₁ t₂ ∧ P.goAloneF₁ F t₂ ≤ o.1 ∧ P.goAloneF₂ F t₁ ≤ o.2 := by
  have h1 : (L P t₁ t₂).1 - P.cost₁ t₁ = o.1 := congrArg Prod.fst hout
  have h2 : (L P t₁ t₂).2 - P.cost₂ t₂ = o.2 := congrArg Prod.snd hout
  refine ⟨?_, (P.goAloneF₁_le_iff F t₂ o.1).mpr fun s₁ => ?_,
    (P.goAloneF₂_le_iff F t₁ o.2).mpr fun s₂ => ?_⟩
  · have hf := hF t₁ t₂
    have hle := P.surplus_le_full t₁ t₂
    unfold PreContact.IsEfficient
    linarith
  · have hn : (L P s₁ t₂).1 - P.cost₁ s₁ ≤ (L P t₁ t₂).1 - P.cost₁ t₁ := hN.1 s₁
    have hs := (hS s₁ t₂).1
    linarith
  · have hn : (L P t₁ s₂).2 - P.cost₂ s₂ ≤ (L P t₁ t₂).2 - P.cost₂ t₂ := hN.2 s₂
    have hs := (hS t₁ s₂).2
    linarith

/-- **Generalized characterization theorem** for any continuation floor `F`: a surplus-exhausting
outcome is supported by a Pareto, `F`-secure late rule iff some efficient stage profile gives
each player at least their `F`-go-it-alone value. -/
theorem supportsF_iff_pareto (F : ContinuationFloor A B R) (P : PreContact S₁ S₂ A B R)
    (o : R × R) (ho : o.1 + o.2 = maxSurplus P.full) :
    (∃ L : LateRule S₁ S₂ A B R, IsParetoAt L P ∧ IsFloorSecureAt F L P ∧ P.Supports L o) ↔
      ∃ t₁ t₂, P.IsEfficient t₁ t₂ ∧ P.goAloneF₁ F t₂ ≤ o.1 ∧ P.goAloneF₂ F t₁ ≤ o.2 := by
  constructor
  · rintro ⟨L, hP, hS, t₁, t₂, hN, hout⟩
    exact ⟨t₁, t₂, supportsF_necessary hP.feasible hS hN hout ho⟩
  · rintro ⟨t₁, t₂, hEff, h₁, h₂⟩
    classical
    obtain ⟨hP, hS, hN, hout⟩ := targetRuleF_spec F o t₁ t₂ P hEff ho h₁ h₂
    exact ⟨targetRuleF F o t₁ t₂, hP, hS, t₁, t₂, hN, hout⟩

theorem splitOutcomeF_uniquelySupported [Subsingleton S₂] (F : ContinuationFloor A B R)
    (P : PreContact S₁ S₂ A B R) (t₁ : S₁) (t₂ : S₂) (hEff : P.IsEfficient t₁ t₂)
    (hlt : P.goAloneF₁ F t₂ + P.goAloneF₂ F t₁ < maxSurplus P.full) :
    ∃ L : LateRule S₁ S₂ A B R, IsParetoAt L P ∧ IsFloorSecureAt F L P ∧
      P.UniquelySupports L (P.splitOutcomeF F t₁ t₂) := by
  classical
  have g₁ : P.goAloneF₁ F t₂ < (P.splitOutcomeF F t₁ t₂).1 := by
    change _ < _ + _ / 2; linarith
  have g₂ : P.goAloneF₂ F t₁ < (P.splitOutcomeF F t₁ t₂).2 := by
    change _ < _ + _ / 2; linarith
  obtain ⟨hP, hS, -, hout⟩ := targetRuleF_spec F (P.splitOutcomeF F t₁ t₂) t₁ t₂ P hEff
    (P.splitOutcomeF_sum F t₁ t₂) g₁.le g₂.le
  refine ⟨_, hP, hS, PreContact.uniquelySupports_of_strict
    (targetRuleF_strict F _ t₁ t₂ P (fun s₁ _ => ?_) (fun s₂ _ => ?_)) hout⟩
  · exact lt_of_le_of_lt ((P.goAloneF₁_le_iff F t₂ _).mp le_rfl s₁) g₁
  · exact lt_of_le_of_lt ((P.goAloneF₂_le_iff F t₁ _).mp le_rfl s₂) g₂

/-- **Derived threat-resistance generalizes to any floor `F` that is nonnegative on `null`.** -/
theorem destructive_capability_earns_nothingF (F : ContinuationFloor A B R)
    (hnull₁ : 0 ≤ F.val₁ TwoPlayerGame.null) (hnull₂ : 0 ≤ F.val₂ TwoPlayerGame.null)
    (H : TwoPlayerGame A B R) (c : R) (hc : 0 < c) (hH : maxSurplus H ≤ 0)
    (o : R × R) (ho : o.1 + o.2 = maxSurplus (binaryPre H c).full)
    (L : LateRule Bool Unit A B R) (hF : IsFeasibleAt L (binaryPre H c))
    (hS : IsFloorSecureAt F L (binaryPre H c)) (hsup : (binaryPre H c).Supports L o) :
    o = (0, 0) := by
  have hM : maxSurplus (binaryPre H c).full = 0 := by
    rw [maxSurplus_binaryPre_full]
    exact max_eq_right (by linarith)
  obtain ⟨t₁, u, hN, hout⟩ := hsup
  obtain ⟨hEff, h₁, h₂⟩ := supportsF_necessary hF hS hN hout ho
  unfold PreContact.IsEfficient at hEff
  rw [hM] at hEff ho
  cases t₁ with
  | true =>
    simp only [binaryPre_cont_true, binaryPre_cost₁_true, binaryPre_cost₂] at hEff
    linarith
  | false =>
    have a := (binaryPre H c).goAloneF₁_le_iff F u o.1 |>.mp h₁ false
    have b := (binaryPre H c).goAloneF₂_le_iff F false o.2 |>.mp h₂ ()
    simp only [binaryPre_cont_false, binaryPre_cost₁_false, binaryPre_cost₂] at a b
    exact Prod.ext (by change o.1 = 0; linarith) (by change o.2 = 0; linarith)

omit [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
theorem goAloneF₁_binaryPre (F : ContinuationFloor A B R) (H : TwoPlayerGame A B R) (c : R)
    (u : Unit) :
    (binaryPre H c).goAloneF₁ F u = max (F.val₁ H - c) (F.val₁ TwoPlayerGame.null) := by
  unfold PreContact.goAloneF₁
  rw [finMax_bool]
  simp

omit [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
theorem goAloneF₂_binaryPre (F : ContinuationFloor A B R) (H : TwoPlayerGame A B R) (c : R)
    (s₁ : Bool) :
    (binaryPre H c).goAloneF₂ F s₁ = F.val₂ ((binaryPre H c).cont s₁ ()) := by
  unfold PreContact.goAloneF₂
  rw [finMax_of_subsingleton _ ()]
  simp

omit [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂] in
theorem splitOutcomeF_trivial (F : ContinuationFloor A B R) (G : TwoPlayerGame A B R) :
    (PreContact.trivial G).splitOutcomeF F () () =
      (F.val₁ G + (maxSurplus G - F.val₁ G - F.val₂ G) / 2,
       F.val₂ G + (maxSurplus G - F.val₁ G - F.val₂ G) / 2) := by
  unfold PreContact.splitOutcomeF PreContact.goAloneF₁ PreContact.goAloneF₂
  rw [finMax_of_subsingleton _ (), finMax_of_subsingleton _ (), maxSurplus_trivial_full]
  simp

/-! #### 10.1 Iterated Elimination of Strictly Dominated Strategies (IESDS) Floor -/

section IESDS

/-- One step of eliminating strictly dominated pure actions for Player 1 relative to `(S₁, S₂)`. -/
noncomputable def undomStep₁ (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    Finset A := by
  classical
  exact S₁.filter fun a => ¬ ∃ a' ∈ S₁, ∀ b ∈ S₂, G.u₁ a b < G.u₁ a' b

/-- One step of eliminating strictly dominated pure actions for Player 2 relative to `(S₁, S₂)`. -/
noncomputable def undomStep₂ (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    Finset B := by
  classical
  exact S₂.filter fun b => ¬ ∃ b' ∈ S₂, ∀ a ∈ S₁, G.u₂ a b < G.u₂ a b'

omit [Fintype A] [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem undomStep₁_subset (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    undomStep₁ G S₁ S₂ ⊆ S₁ := by
  classical
  exact Finset.filter_subset _ _

omit [Nonempty A] [Fintype B] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem undomStep₂_subset (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    undomStep₂ G S₁ S₂ ⊆ S₂ := by
  classical
  exact Finset.filter_subset _ _

omit [Fintype A] [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem undomStep₁_nonempty (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) : (undomStep₁ G S₁ S₂).Nonempty := by
  classical
  obtain ⟨b₀, hb₀⟩ := h₂
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' h₁ (fun a => G.u₁ a b₀)
  refine ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ?_⟩⟩
  rintro ⟨a', ha', hdom⟩
  have hle : G.u₁ a' b₀ ≤ G.u₁ a₀ b₀ := by
    rw [← hmax]
    exact Finset.le_sup' (fun a => G.u₁ a b₀) ha'
  exact not_lt.mpr hle (hdom b₀ hb₀)

omit [Nonempty A] [Fintype B] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem undomStep₂_nonempty (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) : (undomStep₂ G S₁ S₂).Nonempty := by
  classical
  obtain ⟨a₀, ha₀⟩ := h₁
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_mem_eq_sup' h₂ (fun b => G.u₂ a₀ b)
  refine ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, ?_⟩⟩
  rintro ⟨b', hb', hdom⟩
  have hle : G.u₂ a₀ b' ≤ G.u₂ a₀ b₀ := by
    rw [← hmax]
    exact Finset.le_sup' (fun b => G.u₂ a₀ b) hb'
  exact not_lt.mpr hle (hdom a₀ ha₀)

/-- `k` rounds of simultaneous iterated elimination of strictly dominated pure strategies. -/
noncomputable def iesdsSets (G : TwoPlayerGame A B R) : ℕ → Finset A × Finset B
  | 0 => (Finset.univ, Finset.univ)
  | k + 1 =>
    let p := iesdsSets G k
    (undomStep₁ G p.1 p.2, undomStep₂ G p.1 p.2)

omit [Field R] [IsStrictOrderedRing R] in
theorem iesdsSets_nonempty (G : TwoPlayerGame A B R) :
    ∀ k, (iesdsSets G k).1.Nonempty ∧ (iesdsSets G k).2.Nonempty
  | 0 => ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
  | k + 1 =>
    let ⟨h₁, h₂⟩ := iesdsSets_nonempty G k
    ⟨undomStep₁_nonempty G h₁ h₂, undomStep₂_nonempty G h₁ h₂⟩

/-- Player 1's `k`-round IESDS security level: best payoff over surviving actions assuming
Player 2 plays only surviving actions. -/
noncomputable def iesdsSec₁ (G : TwoPlayerGame A B R) (k : ℕ) : R :=
  (iesdsSets G k).1.sup' (iesdsSets_nonempty G k).1 fun a =>
    (iesdsSets G k).2.inf' (iesdsSets_nonempty G k).2 fun b => G.u₁ a b

/-- Player 2's `k`-round IESDS security level. -/
noncomputable def iesdsSec₂ (G : TwoPlayerGame A B R) (k : ℕ) : R :=
  (iesdsSets G k).2.sup' (iesdsSets_nonempty G k).2 fun b =>
    (iesdsSets G k).1.inf' (iesdsSets_nonempty G k).1 fun a => G.u₂ a b

omit [Field R] [IsStrictOrderedRing R] in
theorem iesdsSec₁_zero (G : TwoPlayerGame A B R) : iesdsSec₁ G 0 = G.security₁ := rfl

omit [Field R] [IsStrictOrderedRing R] in
theorem iesdsSec₂_zero (G : TwoPlayerGame A B R) : iesdsSec₂ G 0 = G.security₂ := rfl

/-- **Feasibility of `k`-round IESDS security**: for every finite 2-player game and every
round `k`, the two IESDS security levels fit inside `maxSurplus G`. -/
theorem iesdsSec_add_le_maxSurplus (G : TwoPlayerGame A B R) (k : ℕ) :
    iesdsSec₁ G k + iesdsSec₂ G k ≤ maxSurplus G := by
  obtain ⟨a, ha, h1⟩ := Finset.exists_mem_eq_sup' (iesdsSets_nonempty G k).1
    (fun a => (iesdsSets G k).2.inf' (iesdsSets_nonempty G k).2 fun b => G.u₁ a b)
  obtain ⟨b, hb, h2⟩ := Finset.exists_mem_eq_sup' (iesdsSets_nonempty G k).2
    (fun b => (iesdsSets G k).1.inf' (iesdsSets_nonempty G k).1 fun a => G.u₂ a b)
  have hu₁ : iesdsSec₁ G k ≤ G.u₁ a b := by
    unfold iesdsSec₁; rw [h1]; exact Finset.inf'_le _ hb
  have hu₂ : iesdsSec₂ G k ≤ G.u₂ a b := by
    unfold iesdsSec₂; rw [h2]; exact Finset.inf'_le _ ha
  have hM : G.u₁ a b + G.u₂ a b ≤ maxSurplus G :=
    le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b)
  exact le_trans (add_le_add hu₁ hu₂) hM

/-- **Monotonicity across IESDS rounds (Player 1)**: eliminating strictly dominated actions
never lowers a player's security level (the maximin maximizer itself survives elimination). -/
theorem iesdsSec₁_mono (G : TwoPlayerGame A B R) (k : ℕ) :
    iesdsSec₁ G k ≤ iesdsSec₁ G (k + 1) := by
  classical
  set S₁ := (iesdsSets G k).1
  set S₂ := (iesdsSets G k).2
  have hS₁ : S₁.Nonempty := (iesdsSets_nonempty G k).1
  have hS₂ : S₂.Nonempty := (iesdsSets_nonempty G k).2
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hS₁
    (fun x => S₂.inf' hS₂ fun b => G.u₁ x b)
  have ha' : a ∈ (iesdsSets G (k + 1)).1 := by
    change a ∈ undomStep₁ G S₁ S₂
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    rintro ⟨a', ha', hdom⟩
    obtain ⟨b₁, hb₁, hmin⟩ := Finset.exists_mem_eq_inf' hS₂ (fun b => G.u₁ a' b)
    have hle1 : S₂.inf' hS₂ (fun b => G.u₁ a b) ≤ G.u₁ a b₁ := Finset.inf'_le _ hb₁
    have hlt : G.u₁ a b₁ < G.u₁ a' b₁ := hdom b₁ hb₁
    have hle2 : S₂.inf' hS₂ (fun b => G.u₁ a' b) ≤ S₂.inf' hS₂ (fun b => G.u₁ a b) := by
      rw [← hmax]
      exact Finset.le_sup' (fun x => S₂.inf' hS₂ fun b => G.u₁ x b) ha'
    rw [hmin] at hle2
    linarith
  have hsub₂ : (iesdsSets G (k + 1)).2 ⊆ S₂ := undomStep₂_subset G S₁ S₂
  have hinf : S₂.inf' hS₂ (fun b => G.u₁ a b) ≤
      (iesdsSets G (k + 1)).2.inf' (iesdsSets_nonempty G (k + 1)).2 (fun b => G.u₁ a b) :=
    Finset.le_inf' _ _ fun b hb => Finset.inf'_le _ (hsub₂ hb)
  have hsup := Finset.le_sup'
    (fun x => (iesdsSets G (k + 1)).2.inf' (iesdsSets_nonempty G (k + 1)).2 fun b => G.u₁ x b) ha'
  have hle : iesdsSec₁ G k ≤
      (iesdsSets G (k + 1)).2.inf' (iesdsSets_nonempty G (k + 1)).2 (fun b => G.u₁ a b) := by
    change S₁.sup' hS₁ (fun x => S₂.inf' hS₂ fun b => G.u₁ x b) ≤ _
    rw [hmax]
    exact hinf
  exact le_trans hle hsup

/-- **Monotonicity across IESDS rounds (Player 2)**. -/
theorem iesdsSec₂_mono (G : TwoPlayerGame A B R) (k : ℕ) :
    iesdsSec₂ G k ≤ iesdsSec₂ G (k + 1) := by
  classical
  set S₁ := (iesdsSets G k).1
  set S₂ := (iesdsSets G k).2
  have hS₁ : S₁.Nonempty := (iesdsSets_nonempty G k).1
  have hS₂ : S₂.Nonempty := (iesdsSets_nonempty G k).2
  obtain ⟨b, hb, hmax⟩ := Finset.exists_mem_eq_sup' hS₂
    (fun y => S₁.inf' hS₁ fun a => G.u₂ a y)
  have hb' : b ∈ (iesdsSets G (k + 1)).2 := by
    change b ∈ undomStep₂ G S₁ S₂
    refine Finset.mem_filter.mpr ⟨hb, ?_⟩
    rintro ⟨b', hb', hdom⟩
    obtain ⟨a₁, ha₁, hmin⟩ := Finset.exists_mem_eq_inf' hS₁ (fun a => G.u₂ a b')
    have hle1 : S₁.inf' hS₁ (fun a => G.u₂ a b) ≤ G.u₂ a₁ b := Finset.inf'_le _ ha₁
    have hlt : G.u₂ a₁ b < G.u₂ a₁ b' := hdom a₁ ha₁
    have hle2 : S₁.inf' hS₁ (fun a => G.u₂ a b') ≤ S₁.inf' hS₁ (fun a => G.u₂ a b) := by
      rw [← hmax]
      exact Finset.le_sup' (fun y => S₁.inf' hS₁ fun a => G.u₂ a y) hb'
    rw [hmin] at hle2
    linarith
  have hsub₁ : (iesdsSets G (k + 1)).1 ⊆ S₁ := undomStep₁_subset G S₁ S₂
  have hinf : S₁.inf' hS₁ (fun a => G.u₂ a b) ≤
      (iesdsSets G (k + 1)).1.inf' (iesdsSets_nonempty G (k + 1)).1 (fun a => G.u₂ a b) :=
    Finset.le_inf' _ _ fun a ha => Finset.inf'_le _ (hsub₁ ha)
  have hsup := Finset.le_sup'
    (fun y => (iesdsSets G (k + 1)).1.inf' (iesdsSets_nonempty G (k + 1)).1 fun a => G.u₂ a y) hb'
  have hle : iesdsSec₂ G k ≤
      (iesdsSets G (k + 1)).1.inf' (iesdsSets_nonempty G (k + 1)).1 (fun a => G.u₂ a b) := by
    change S₂.sup' hS₂ (fun y => S₁.inf' hS₁ fun a => G.u₂ a y) ≤ _
    rw [hmax]
    exact hinf
  exact le_trans hle hsup

theorem security₁_le_iesdsSec₁ (G : TwoPlayerGame A B R) : ∀ k, G.security₁ ≤ iesdsSec₁ G k
  | 0 => le_rfl
  | k + 1 => le_trans (security₁_le_iesdsSec₁ G k) (iesdsSec₁_mono G k)

theorem security₂_le_iesdsSec₂ (G : TwoPlayerGame A B R) : ∀ k, G.security₂ ≤ iesdsSec₂ G k
  | 0 => le_rfl
  | k + 1 => le_trans (security₂_le_iesdsSec₂ G k) (iesdsSec₂_mono G k)

/-- The `k`-round IESDS continuation floor (`k = 0` is pure maximin; `k = 1` is `undomFloor`). -/
noncomputable def iesdsFloor (k : ℕ) : ContinuationFloor A B R where
  val₁ G := iesdsSec₁ G k
  val₂ G := iesdsSec₂ G k
  add_le_maxSurplus G := iesdsSec_add_le_maxSurplus G k

/-- **Undominated-opponent security** (`iesdsFloor 1`): eliminates all strictly dominated
pure actions before taking maximin. -/
noncomputable abbrev undomFloor : ContinuationFloor A B R := iesdsFloor 1

omit [IsStrictOrderedRing R] in
theorem iesdsSec₁_null (k : ℕ) :
    iesdsSec₁ (TwoPlayerGame.null : TwoPlayerGame A B R) k = 0 := by
  let N : TwoPlayerGame A B R := TwoPlayerGame.null
  obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty N k).1
  obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty N k).2
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ =>
      le_trans (Finset.inf'_le _ hb₀) (by simp [TwoPlayerGame.null])
  · have hinf : (0 : R) ≤ (iesdsSets N k).2.inf' (iesdsSets_nonempty N k).2 (fun b => N.u₁ a₀ b) :=
      Finset.le_inf' _ _ fun _ _ => by simp [N, TwoPlayerGame.null]
    have hsup := Finset.le_sup'
      (fun a => (iesdsSets N k).2.inf' (iesdsSets_nonempty N k).2 fun b => N.u₁ a b) ha₀
    exact le_trans hinf hsup

omit [IsStrictOrderedRing R] in
theorem iesdsSec₂_null (k : ℕ) :
    iesdsSec₂ (TwoPlayerGame.null : TwoPlayerGame A B R) k = 0 := by
  let N : TwoPlayerGame A B R := TwoPlayerGame.null
  obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty N k).1
  obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty N k).2
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun b _ =>
      le_trans (Finset.inf'_le _ ha₀) (by simp [TwoPlayerGame.null])
  · have hinf : (0 : R) ≤ (iesdsSets N k).1.inf' (iesdsSets_nonempty N k).1 (fun a => N.u₂ a b₀) :=
      Finset.le_inf' _ _ fun _ _ => by simp [N, TwoPlayerGame.null]
    have hsup := Finset.le_sup'
      (fun b => (iesdsSets N k).1.inf' (iesdsSets_nonempty N k).1 fun a => N.u₂ a b) hb₀
    exact le_trans hinf hsup

/-- Constant utility shift of a two-player game. -/
def TwoPlayerGame.shift (G : TwoPlayerGame A B R) (c₁ c₂ : R) : TwoPlayerGame A B R where
  u₁ a b := G.u₁ a b + c₁
  u₂ a b := G.u₂ a b + c₂

omit [Nonempty A] [Nonempty B] in
/-- IESDS surviving sets are invariant under additive utility shifts. -/
theorem iesdsSets_shift (G : TwoPlayerGame A B R) (c₁ c₂ : R) :
    ∀ k, iesdsSets (G.shift c₁ c₂) k = iesdsSets G k
  | 0 => rfl
  | k + 1 => by
    classical
    simp only [iesdsSets, iesdsSets_shift G c₁ c₂ k]
    congr 1
    · ext a
      simp only [undomStep₁, Finset.mem_filter, TwoPlayerGame.shift, add_lt_add_iff_right]
    · ext b
      simp only [undomStep₂, Finset.mem_filter, TwoPlayerGame.shift, add_lt_add_iff_right]

omit [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
/-- Against a passive counterpart (`[Subsingleton B]`), `a` survives round 1 of IESDS iff
`a` maximizes Player 1's own payoff `u₁ · b₀`. -/
theorem mem_iesdsSets_one_passive [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B) (a : A) :
    a ∈ (iesdsSets G 1).1 ↔ ∀ a', G.u₁ a' b₀ ≤ G.u₁ a b₀ := by
  classical
  simp only [iesdsSets, undomStep₁, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h a'
    by_contra hlt
    rw [not_le] at hlt
    exact h ⟨a', fun b _ => by rw [Subsingleton.elim b b₀]; exact hlt⟩
  · rintro h ⟨a', hdom⟩
    exact not_lt.mpr (h a') (hdom b₀ trivial)

theorem undomSec₁_passive [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B) :
    iesdsSec₁ G 1 = finMax (fun a => G.u₁ a b₀) := by
  obtain ⟨b, hb⟩ := (iesdsSets_nonempty G 1).2
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun a _ =>
      le_trans (Finset.inf'_le _ hb)
        (by rw [Subsingleton.elim b b₀]; exact le_finMax (fun a => G.u₁ a b₀) a)
  · rw [← security₁_passive G b₀]
    exact security₁_le_iesdsSec₁ G 1

omit [Field R] [IsStrictOrderedRing R] in
theorem le_undomSec₂_passive_iff [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B) (x : R) :
    x ≤ iesdsSec₂ G 1 ↔ ∀ a, (∀ a', G.u₁ a' b₀ ≤ G.u₁ a b₀) → x ≤ G.u₂ a b₀ := by
  have hb : b₀ ∈ (iesdsSets G 1).2 := by
    obtain ⟨b, hb⟩ := (iesdsSets_nonempty G 1).2
    rwa [Subsingleton.elim b b₀] at hb
  constructor
  · intro hx a ha
    have ha' : a ∈ (iesdsSets G 1).1 := (mem_iesdsSets_one_passive G b₀ a).mpr ha
    have hsup : iesdsSec₂ G 1 ≤
        (iesdsSets G 1).1.inf' (iesdsSets_nonempty G 1).1 (fun a => G.u₂ a b₀) := by
      unfold iesdsSec₂
      exact Finset.sup'_le _ _ fun b _ => by rw [Subsingleton.elim b b₀]
    exact le_trans hx (le_trans hsup (Finset.inf'_le _ ha'))
  · intro h
    have hinf : x ≤ (iesdsSets G 1).1.inf' (iesdsSets_nonempty G 1).1 (fun a => G.u₂ a b₀) :=
      Finset.le_inf' _ _ fun a ha => h a ((mem_iesdsSets_one_passive G b₀ a).mp ha)
    have hsup : (iesdsSets G 1).1.inf' (iesdsSets_nonempty G 1).1 (fun a => G.u₂ a b₀) ≤
        iesdsSec₂ G 1 :=
      Finset.le_sup'
        (fun b => (iesdsSets G 1).1.inf' (iesdsSets_nonempty G 1).1 fun a => G.u₂ a b) hb
    exact le_trans hinf hsup

omit [Field R] [IsStrictOrderedRing R] in
theorem undomSec₂_passive_le [Subsingleton B] (G : TwoPlayerGame A B R) (b₀ : B)
    (a : A) (ha : ∀ a', G.u₁ a' b₀ ≤ G.u₁ a b₀) :
    iesdsSec₂ G 1 ≤ G.u₂ a b₀ :=
  (le_undomSec₂_passive_iff G b₀ (iesdsSec₂ G 1)).mp le_rfl a ha

end IESDS

/-! #### 10.2 Sharp Separations Under `undomFloor` -/

section UndomBenchmarks

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Under `undomFloor`, every endowed costly threat (`ε > 0`) earns `0`** — beating *both*
pure-maximin `splitOutcome` (which pays `d / 2`) and CoCo (which pays `(d - ε) / 2` for
`ε < d`). -/
theorem costlyCruciatus_undom_splitOutcome (ε d : R) (hε : 0 < ε) (hd : 0 ≤ d) :
    (PreContact.trivial (costlyCruciatusGame ε d)).splitOutcomeF undomFloor () () = (0, 0) := by
  have h1 : (undomFloor : ContinuationFloor Bool Unit R).val₁ (costlyCruciatusGame ε d) = 0 := by
    change iesdsSec₁ (costlyCruciatusGame ε d) 1 = 0
    rw [undomSec₁_passive _ (), finMax_bool]
    simp [costlyCruciatusGame, hε.le]
  have h2 : (undomFloor : ContinuationFloor Bool Unit R).val₂ (costlyCruciatusGame ε d) = 0 := by
    change iesdsSec₂ (costlyCruciatusGame ε d) 1 = 0
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () false fun a' => by
        cases a' <;> simp [costlyCruciatusGame, hε.le]) (by simp [costlyCruciatusGame])
    · refine (le_undomSec₂_passive_iff _ () 0).mpr fun a ha => ?_
      cases a with
      | false => simp [costlyCruciatusGame]
      | true =>
        have := ha false
        simp [costlyCruciatusGame] at this
        linarith
  rw [splitOutcomeF_trivial, h1, h2, costlyCruciatusGame_maxSurplus ε d hε.le hd]
  congr 1 <;> ring

/-- **Under `undomFloor`, bundling a costly or suicidal threat with Merlin earns zero extra**:
the strictly dominated threat action is eliminated, restoring the exact clean split
`((v - c) / 2, (v - c) / 2)`. -/
theorem bundledDoor_undom_splitOutcome (v ε d c : R) (h0 : 0 ≤ c) (hcv : c ≤ v)
    (hε : 0 < ε) (hd : 0 ≤ d) :
    (binaryPre (bundledDoorGame v ε d) c).splitOutcomeF undomFloor true () =
      ((v - c) / 2, (v - c) / 2) := by
  have hv : 0 ≤ v := le_trans h0 hcv
  have h1 : (undomFloor : ContinuationFloor (Option Bool) Unit R).val₁
      (bundledDoorGame v ε d) = 0 := by
    change iesdsSec₁ (bundledDoorGame v ε d) 1 = 0
    rw [undomSec₁_passive _ (), ← security₁_passive _ ()]
    exact bundledDoorGame_security₁ v ε d hε.le
  have h2 : (undomFloor : ContinuationFloor (Option Bool) Unit R).val₂
      (bundledDoorGame v ε d) = 0 := by
    change iesdsSec₂ (bundledDoorGame v ε d) 1 = 0
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () (some false) fun a' => by
        rcases a' with _ | (_ | _) <;> simp [bundledDoorGame, hε.le])
        (by simp [bundledDoorGame])
    · refine (le_undomSec₂_passive_iff _ () 0).mpr fun a ha => ?_
      rcases a with _ | (_ | _)
      · have := ha (some false)
        simp [bundledDoorGame] at this
        linarith
      · simp [bundledDoorGame]
      · simp [bundledDoorGame, hv]
  unfold PreContact.splitOutcomeF
  rw [goAloneF₁_binaryPre, h1, show (undomFloor : ContinuationFloor (Option Bool) Unit R).val₁
      TwoPlayerGame.null = 0 from iesdsSec₁_null 1,
    max_eq_right (by linarith : (0 : R) - c ≤ 0),
    goAloneF₂_binaryPre, binaryPre_cont_true, h2,
    maxSurplus_binaryPre_full, bundledDoorGame_maxSurplus v ε d hv hε.le hd,
    max_eq_left (by linarith : (0 : R) ≤ v - c)]
  congr 1 <;> ring

/-- ...and for `c < v` it is **uniquely** supported by a Pareto, `undomFloor`-secure rule. -/
theorem bundledDoor_undom_uniquelySupported (v ε d c : R) (h0 : 0 ≤ c) (hcv : c < v)
    (hε : 0 < ε) (hd : 0 ≤ d) :
    ∃ L : LateRule Bool Unit (Option Bool) Unit R,
      IsParetoAt L (binaryPre (bundledDoorGame v ε d) c) ∧
      IsFloorSecureAt undomFloor L (binaryPre (bundledDoorGame v ε d) c) ∧
      (binaryPre (bundledDoorGame v ε d) c).UniquelySupports L ((v - c) / 2, (v - c) / 2) := by
  have hv : 0 ≤ v := by linarith
  have hEff : (binaryPre (bundledDoorGame v ε d) c).IsEfficient true () := by
    unfold PreContact.IsEfficient
    rw [maxSurplus_binaryPre_full, bundledDoorGame_maxSurplus v ε d hv hε.le hd,
      max_eq_left (by linarith : (0 : R) ≤ v - c)]
    simp [bundledDoorGame_maxSurplus v ε d hv hε.le hd]
  have h1 : (undomFloor : ContinuationFloor (Option Bool) Unit R).val₁
      (bundledDoorGame v ε d) = 0 := by
    change iesdsSec₁ (bundledDoorGame v ε d) 1 = 0
    rw [undomSec₁_passive _ (), ← security₁_passive _ ()]
    exact bundledDoorGame_security₁ v ε d hε.le
  have h2 : (undomFloor : ContinuationFloor (Option Bool) Unit R).val₂
      (bundledDoorGame v ε d) = 0 := by
    change iesdsSec₂ (bundledDoorGame v ε d) 1 = 0
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () (some false) fun a' => by
        rcases a' with _ | (_ | _) <;> simp [bundledDoorGame, hε.le])
        (by simp [bundledDoorGame])
    · refine (le_undomSec₂_passive_iff _ () 0).mpr fun a ha => ?_
      rcases a with _ | (_ | _)
      · have := ha (some false)
        simp [bundledDoorGame] at this
        linarith
      · simp [bundledDoorGame]
      · simp [bundledDoorGame, hv]
  rw [← bundledDoor_undom_splitOutcome v ε d c h0 hcv.le hε hd]
  refine splitOutcomeF_uniquelySupported undomFloor _ true () hEff ?_
  rw [goAloneF₁_binaryPre, h1, show (undomFloor : ContinuationFloor (Option Bool) Unit R).val₁
      TwoPlayerGame.null = 0 from iesdsSec₁_null 1,
    max_eq_right (by linarith : (0 : R) - c ≤ 0),
    goAloneF₂_binaryPre, binaryPre_cont_true, h2,
    maxSurplus_binaryPre_full, bundledDoorGame_maxSurplus v ε d hv hε.le hd,
    max_eq_left (by linarith : (0 : R) ≤ v - c)]
  linarith

/-- Under `undomFloor`, Merlin still receives `((v - c) / 2, (v - c) / 2)`. -/
theorem merlin_undom_splitOutcome (v c : R) (h0 : 0 ≤ c) (hcv : c ≤ v) :
    (binaryPre (doorGame v) c).splitOutcomeF undomFloor true () =
      ((v - c) / 2, (v - c) / 2) := by
  have hv : 0 ≤ v := le_trans h0 hcv
  have h1 : (undomFloor : ContinuationFloor Bool Unit R).val₁ (doorGame v) = 0 := by
    change iesdsSec₁ (doorGame v) 1 = 0
    rw [undomSec₁_passive _ (), finMax_bool]; simp [doorGame]
  have h2 : (undomFloor : ContinuationFloor Bool Unit R).val₂ (doorGame v) = 0 := by
    change iesdsSec₂ (doorGame v) 1 = 0
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () false fun a' => by cases a' <;> simp [doorGame])
        (by simp [doorGame])
    · refine (le_undomSec₂_passive_iff _ () 0).mpr fun a _ => ?_
      cases a <;> simp [doorGame, hv]
  unfold PreContact.splitOutcomeF
  rw [goAloneF₁_binaryPre, h1, show (undomFloor : ContinuationFloor Bool Unit R).val₁
      TwoPlayerGame.null = 0 from iesdsSec₁_null 1,
    max_eq_right (by linarith : (0 : R) - c ≤ 0),
    goAloneF₂_binaryPre, binaryPre_cont_true, h2, merlin_maxSurplus_full v c hcv h0]
  congr 1 <;> ring

/-- Under `undomFloor`, a sale still yields `(r + (v - r) / 2, (v - r) / 2)`. -/
theorem sale_undom_splitOutcome (r v : R) (hr : 0 ≤ r) (hrv : r ≤ v) :
    (PreContact.trivial (saleGame r v)).splitOutcomeF undomFloor () () =
      (r + (v - r) / 2, (v - r) / 2) := by
  have hv : 0 ≤ v := le_trans hr hrv
  have h1 : (undomFloor : ContinuationFloor Bool Unit R).val₁ (saleGame r v) = r := by
    change iesdsSec₁ (saleGame r v) 1 = r
    rw [undomSec₁_passive _ (), finMax_bool]; simp [saleGame, hr]
  have h2 : (undomFloor : ContinuationFloor Bool Unit R).val₂ (saleGame r v) = 0 := by
    change iesdsSec₂ (saleGame r v) 1 = 0
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () false fun a' => by
        cases a' <;> simp [saleGame, hr]) (by simp [saleGame])
    · refine (le_undomSec₂_passive_iff _ () 0).mpr fun a _ => ?_
      cases a <;> simp [saleGame, hv]
  rw [splitOutcomeF_trivial, h1, h2, saleGame_maxSurplus r v hrv]
  congr 1 <;> ring

/-- **Exact zero-cost boundary (`ε = 0`)**: an *endowed, literally zero-execution-cost*
Cruciatus threat is not strictly dominated, so `undomFloor` still assigns `(d / 2, -(d / 2))`.
Because `iesdsSets` is shift-invariant, crossing `ε = 0` to eliminate weakly dominated
actions would simultaneously eliminate `closed` in `doorGame v` and recreate Merlin hold-up. -/
theorem cruciatus_endowed_undom_splitOutcome (d : R) (hd : 0 ≤ d) :
    (PreContact.trivial (cruciatusGame d)).splitOutcomeF undomFloor () () =
      (d / 2, -(d / 2)) := by
  have h1 : (undomFloor : ContinuationFloor Bool Unit R).val₁ (cruciatusGame d) = 0 := by
    change iesdsSec₁ (cruciatusGame d) 1 = 0
    rw [undomSec₁_passive _ (), finMax_bool]; simp [cruciatusGame]
  have h2 : (undomFloor : ContinuationFloor Bool Unit R).val₂ (cruciatusGame d) = -d := by
    change iesdsSec₂ (cruciatusGame d) 1 = -d
    apply le_antisymm
    · exact le_trans (undomSec₂_passive_le _ () true fun a' => by
        cases a' <;> simp [cruciatusGame]) (by simp [cruciatusGame])
    · refine (le_undomSec₂_passive_iff _ () (-d)).mpr fun a _ => ?_
      cases a <;> simp [cruciatusGame, hd]
  rw [splitOutcomeF_trivial, h1, h2, cruciatusGame_maxSurplus d hd]
  congr 1 <;> ring

/-- Profitable predation remains unsupportable under `undomFloor` (a direct consequence of
`floor_mono_secure`). -/
theorem predation_undom_unsupportable (g l c : R) (hc : 0 < c) (hcg : c < g) (hl : 0 ≤ l) :
    ¬ ∃ o : R × R, o.1 + o.2 = maxSurplus (binaryPre (predationGame g l) c).full ∧
      ∃ L : LateRule Bool Unit Bool Unit R,
        IsFeasibleAt L (binaryPre (predationGame g l) c) ∧
        IsFloorSecureAt undomFloor L (binaryPre (predationGame g l) c) ∧
        (binaryPre (predationGame g l) c).Supports L o := by
  rintro ⟨o, ho, L, hF, hS, hsup⟩
  exact predation_unsupportable g l c hc hcg hl
    ⟨o, ho, L, hF,
      (isFloorSecureAt_maximin_iff L _).mp
        (floor_mono_secure (fun G => security₁_le_iesdsSec₁ G 1)
          (fun G => security₂_le_iesdsSec₂ G 1) hS),
      hsup⟩

end UndomBenchmarks

end Floors

end Rati.Bargaining
