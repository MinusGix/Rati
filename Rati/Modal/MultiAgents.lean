/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.MultiFixedPoint
import Rati.Modal.Agents
import Rati.Modal.Decision

/-!
# Multi-Agent Modal Realizability, Network Cooperation, & $N$-Player Modal Folk Theorem

This module applies the Multi-Variable Sambin–De Jongh–Smoryński engine from
`Rati.Modal.MultiFixedPoint` to open-source game theory and $N$-player modal decision theory:

1. **Automatic Constructive Realizability of Guarded Agent Arenas (`AgentSpec`,
   `realizeAgentArena`, `realizeAgentArena_exists_unique`)**:
   Any finite roster of mutually referential modal bots whose specifications are guarded
   `ModalExpr` equations admits a **unique** joint cooperation matrix in *every*
   `ProvabilityAlgebra`.
2. **Automatic Realizability & Uniqueness of the 6-Bot Canonical Arena (`canonicalArenaSpec`,
   `canonicalCoop_unique`)**:
   Recovers `Rati.Modal.Agents.canonicalCoop` automatically from 6 guarded modal equations and
   proves that no other cooperation matrix can satisfy the 6 canonical bot specifications.
3. **Arbitrary-Network `LevelFairBot` Cooperation (`IsNetworkFairBot`,
   `networkFairBot_exists_unique`, `networkFairBot_all_cooperate`)**:
   For *any* finite directed dependency graph `deps : ι → Finset ι` and arbitrary per-agent
   theory extensions `k : ι → α`, the simultaneous network of `LevelFairBot`s exists uniquely
   and provably achieves universal mutual cooperation (`∀ i, c i = ⊤`) — subsuming cyclic rings,
   cliques, stars, and heterogeneous consistency hierarchies.
4. **$N$-Player Joint Partitions & $N$-Player Modal Folk Theorem (`Partition.pi`, `NPlayerGame`,
   `IsMultiTargetBot`, `multiTargetBot_all_achieve_target`, `multiTargetBot_punishes_deviator`,
   `multiTargetBot_realizable`)**:
   Generalizes `Rati.Modal.Decision`'s 2-player Modal Folk Theorem to arbitrary finite $N$-player
   normal-form games, including automatic realizability of all-`MultiTargetBot` profiles in every
   Heyting `ProvabilityAlgebra` and of arbitrary mixed `TargetBot`/deviator rosters in every
   Boolean `ProvabilityAlgebra` (such as `NatKripke`).
5. **Concrete `NatKripke` Evaluation of the 2-Box Fixed-Point Benchmark (`natKripke_twoBox_eq`)**:
   Proves that the unique solution of `x = (□x)ᶜ ⊓ □(xᶜ)` in `NatKripke` is literally `{1}`.
-/

namespace Rati.Modal.MultiAgents

open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Agents
open scoped Provability

/-! ### 1. Automatic Realizability of Arbitrary Guarded Agent Arenas -/

/-- A guarded modal specification for a finite arena of binary-action open-source agents:
each entry `spec A B` is an arbitrary `ModalExpr` referencing the full cooperation matrix
`Agent × Agent`, with every variable occurrence guarded beneath at least one `□`. -/
structure AgentSpec (α Agent : Type*) where
  /-- Guarded modal formula specifying `coop A B`. -/
  spec : Agent → Agent → ModalExpr α (Empty ⊕ (Agent × Agent))
  /-- Every matrix reference in `spec A B` lies beneath at least one `□`. -/
  guarded : ∀ A B, ModalExpr.GuardedRight (spec A B)

variable {α : Type*} [ProvabilityAlgebra α]

/-- Automatically constructs the unique cooperation matrix realizing a guarded `AgentSpec`
in any Heyting `ProvabilityAlgebra` via `ModalExpr.sambinDeJonghMulti`. -/
noncomputable def realizeAgentArena {Agent : Type*} [Fintype Agent]
    (S : AgentSpec α Agent) : Agent → Agent → α :=
  let E : (Agent × Agent) → ModalExpr α (Empty ⊕ (Agent × Agent)) :=
    fun p => S.spec p.1 p.2
  let hE : ∀ p, ModalExpr.GuardedRight (E p) := fun p => S.guarded p.1 p.2
  let sol := ModalExpr.sambinDeJonghMulti E hE
  fun A B => (sol (A, B)).eval Empty.elim

theorem realizeAgentArena_spec {Agent : Type*} [Fintype Agent]
    (S : AgentSpec α Agent) (A B : Agent) :
    realizeAgentArena S A B =
      (S.spec A B).eval (Sum.elim Empty.elim (Function.uncurry (realizeAgentArena S))) := by
  let E : (Agent × Agent) → ModalExpr α (Empty ⊕ (Agent × Agent)) :=
    fun p => S.spec p.1 p.2
  let hE : ∀ p, ModalExpr.GuardedRight (E p) := fun p => S.guarded p.1 p.2
  have hfn : Function.uncurry (realizeAgentArena S) =
      fun j => (ModalExpr.sambinDeJonghMulti E hE j).eval Empty.elim := by
    funext ⟨a, b⟩; rfl
  rw [hfn]
  exact ModalExpr.eval_sambinDeJonghMulti E hE Empty.elim (A, B)

theorem realizeAgentArena_unique {Agent : Type*} [Fintype Agent]
    (S : AgentSpec α Agent) {coop : Agent → Agent → α}
    (hcoop : ∀ A B, coop A B =
      (S.spec A B).eval (Sum.elim Empty.elim (Function.uncurry coop))) :
    coop = realizeAgentArena S := by
  let E : (Agent × Agent) → ModalExpr α (Empty ⊕ (Agent × Agent)) :=
    fun p => S.spec p.1 p.2
  let hE : ∀ p, ModalExpr.GuardedRight (E p) := fun p => S.guarded p.1 p.2
  have h := ModalExpr.sambinDeJonghMulti_unique E hE Empty.elim
    (y := Function.uncurry coop) (fun p => hcoop p.1 p.2)
  funext A B
  exact h (A, B)

/-- **Automatic Arena Realizability Theorem**: Every finite guarded `AgentSpec` has a unique
realizing cooperation matrix in every Heyting `ProvabilityAlgebra`. -/
theorem realizeAgentArena_exists_unique {Agent : Type*} [Finite Agent]
    (S : AgentSpec α Agent) :
    ∃! coop : Agent → Agent → α,
      ∀ A B, coop A B = (S.spec A B).eval (Sum.elim Empty.elim (Function.uncurry coop)) := by
  let _ : Fintype Agent := Fintype.ofFinite Agent
  exact ⟨realizeAgentArena S, realizeAgentArena_spec S, fun _ h => realizeAgentArena_unique S h⟩

/-! ### 2. Automatic Realizability & Uniqueness of the 6-Bot Canonical Arena -/

instance : Fintype CanonicalBot where
  elems := {.cooperate, .defect, .fair, .prudent, .troll, .masochist}
  complete b := by cases b <;> simp

/-- The 6 canonical bots (`cooperate`, `defect`, `fair`, `prudent`, `troll`, `masochist`)
specified declaratively as a 6-line guarded `AgentSpec`. -/
def canonicalArenaSpec : AgentSpec α CanonicalBot where
  spec
    | .cooperate, _ => .top
    | .defect, _ => .bot
    | .fair, B => .box (.himp (.var (.inr (.fair, B))) (.var (.inr (B, .fair))))
    | .prudent, B =>
        .inf (.box (.var (.inr (B, .prudent))))
             (.boxCon (.compl (.var (.inr (B, .defect)))))
    | .troll, B => .box (.var (.inr (B, .defect)))
    | .masochist, B => .box (.compl (.var (.inr (B, .masochist))))
  guarded A B := by
    cases A with
    | prudent => exact ⟨trivial, trivial⟩
    | _ => trivial

/-- A cooperation matrix on `CanonicalBot` realizes `canonicalArenaSpec` iff it satisfies all
six behavioral specifications from `Rati.Modal.Agents`. -/
theorem realizes_canonicalArenaSpec_iff (coop : CanonicalBot → CanonicalBot → α) :
    (∀ A B, coop A B =
      (canonicalArenaSpec.spec A B).eval (Sum.elim Empty.elim (Function.uncurry coop))) ↔
    IsCooperateBot coop .cooperate ∧
    IsDefectBot coop .defect ∧
    IsFairBot coop .fair ∧
    IsPrudentBot coop .defect .prudent ∧
    IsTrollBot coop .defect .troll ∧
    IsMasochistBot coop .masochist := by
  constructor
  · intro h
    refine ⟨fun B => h .cooperate B, fun B => h .defect B, fun B => h .fair B,
      fun B => h .prudent B, fun B => h .troll B, fun B => h .masochist B⟩
  · rintro ⟨hC, hD, hF, hP, hT, hM⟩ A B
    cases A with
    | cooperate => exact hC B
    | defect => exact hD B
    | fair => exact hF B
    | prudent => exact hP B
    | troll => exact hT B
    | masochist => exact hM B

/-- **Automatic Realizability of the 6-Bot Arena**: `realizeAgentArena canonicalArenaSpec`
equals `canonicalCoop` identically — eliminating the need for manual matrix construction. -/
theorem realizeAgentArena_canonical_eq :
    realizeAgentArena (α := α) canonicalArenaSpec = canonicalCoop := by
  have hcan : ∀ A B, canonicalCoop (α := α) A B =
      (canonicalArenaSpec.spec A B).eval
        (Sum.elim Empty.elim (Function.uncurry (canonicalCoop (α := α)))) :=
    (realizes_canonicalArenaSpec_iff canonicalCoop).mpr
      ⟨canonical_cooperate, canonical_defect, canonical_fair,
        canonical_prudent, canonical_troll, canonical_masochist⟩
  exact (realizeAgentArena_unique canonicalArenaSpec hcan).symm

/-- **Uniqueness of the 6-Bot Combat Matrix**: Any cooperation matrix on `CanonicalBot`
satisfying the 6 canonical bot specs in any `ProvabilityAlgebra` must equal `canonicalCoop`. -/
theorem canonicalCoop_unique {coop : CanonicalBot → CanonicalBot → α}
    (hC : IsCooperateBot coop .cooperate)
    (hD : IsDefectBot coop .defect)
    (hF : IsFairBot coop .fair)
    (hP : IsPrudentBot coop .defect .prudent)
    (hT : IsTrollBot coop .defect .troll)
    (hM : IsMasochistBot coop .masochist) :
    coop = canonicalCoop := by
  have hspec := (realizes_canonicalArenaSpec_iff coop).mpr ⟨hC, hD, hF, hP, hT, hM⟩
  exact (realizeAgentArena_unique canonicalArenaSpec hspec).trans realizeAgentArena_canonical_eq

/-! ### 3. Arbitrary-Network $N$-Player `LevelFairBot` Cooperation -/

/-- A network of `LevelFairBot`s over a finite agent set `ι`, where each agent `i` uses theory
extension `k i : α` and requires cooperation from its peer set `deps i : Finset ι`:
`c i = □[k i] (c i ⇨ ⋀_{j ∈ deps i} c j)`. -/
def IsNetworkFairBot {ι : Type*} [Fintype ι] (k : ι → α) (deps : ι → Finset ι)
    (c : ι → α) : Prop :=
  ∀ i : ι, c i = □[k i] (c i ⇨ (deps i).inf c)

/-- Every agent in a `LevelFairBot` network simplifies via 1-variable reduction to
`c i = □[k i] (⋀_{j ∈ deps i} c j)`. -/
theorem networkFairBot_eq_relBox_deps {ι : Type*} [Fintype ι]
    {k : ι → α} {deps : ι → Finset ι} {c : ι → α}
    (hc : IsNetworkFairBot k deps c) (i : ι) :
    c i = □[k i] ((deps i).inf c) := by
  have h := @eq_box_top_of_eq_box_comp α (relativize (k i))
    (fun x => x ⇨ (deps i).inf c) (@nonExpansive_himp_const α (relativize (k i)) ((deps i).inf c))
    (c i) (hc i)
  rw [top_himp] at h
  exact h

/-- **Universal Network Cooperation**: For *any* finite directed dependency graph `deps` and
*any* per-agent theory extensions `k`, every `IsNetworkFairBot` system provably achieves
universal mutual cooperation (`∀ i, c i = ⊤`). -/
theorem networkFairBot_all_cooperate {ι : Type*} [Fintype ι]
    {k : ι → α} {deps : ι → Finset ι} {c : ι → α}
    (hc : IsNetworkFairBot k deps c) :
    ∀ i : ι, c i = ⊤ := by
  let m : α := Finset.univ.inf c
  have hlob : □m ≤ m := by
    rw [Finset.le_inf_iff]
    intro i _
    calc
      □m ≤ □((deps i).inf c) :=
        box_mono (Finset.inf_mono (Finset.subset_univ (deps i)))
      _ ≤ □[k i] ((deps i).inf c) := box_le_relBox (k i) _
      _ = c i := (networkFairBot_eq_relBox_deps hc i).symm
  have hm : m = ⊤ := lob_rule hlob
  intro i
  exact eq_top_iff.mpr (hm ▸ Finset.inf_le (Finset.mem_univ i))

/-- **Existence & Uniqueness of Network `LevelFairBot`s** (via Multi-Variable Fixed Points):
`c = fun _ => ⊤` is the unique solution to `IsNetworkFairBot k deps c`. -/
theorem networkFairBot_exists_unique {ι : Type*} [Fintype ι]
    (k : ι → α) (deps : ι → Finset ι) :
    ∃! c : ι → α, IsNetworkFairBot k deps c := by
  refine ⟨fun _ => ⊤, ?_, ?_⟩
  · intro i
    have hinf : (deps i).inf (fun _ : ι => (⊤ : α)) = ⊤ := by
      rw [eq_top_iff, Finset.le_inf_iff]
      intro _ _; exact le_rfl
    rw [hinf, himp_top, relBox_top]
  · intro c hc
    funext i
    exact networkFairBot_all_cooperate hc i

/-- Corollary: A directed cyclic ring of `n + 1` `FairBot`s (`A_i` cooperates iff
`A_i ⇨ A_{(i+1) mod (n+1)}`) provably all cooperate. -/
theorem cyclicFairBot_all_cooperate {n : ℕ} {c : Fin (n + 1) → α}
    (hc : ∀ i : Fin (n + 1),
      c i = □(c i ⇨ c ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)) :
    ∀ i : Fin (n + 1), c i = ⊤ := by
  have hnet : IsNetworkFairBot (fun _ : Fin (n + 1) => (⊤ : α))
      (fun i => {⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩}) c := by
    intro i
    simpa [relBox, top_himp] using hc i
  exact networkFairBot_all_cooperate hnet

/-! ### 4. $N$-Player Joint Partitions & the $N$-Player Modal Folk Theorem -/

section NPlayerPartitions

/-- Helper: building a 2-action-support `Partition` from any complemented proposition
`p ⊔ pᶜ = ⊤` in a `HeytingAlgebra` (automatic for all `p` in any `BooleanAlgebra`). -/
def partitionOfCompl {Act : Type*} [Fintype Act] [DecidableEq Act]
    (aStar aFallback : Act) (hne : aStar ≠ aFallback)
    (p : α) (hcompl : p ⊔ pᶜ = ⊤) : Partition α Act where
  prop a := if a = aStar then p else if a = aFallback then pᶜ else ⊥
  disjoint a b hab := by
    by_cases ha : a = aStar
    · subst ha
      have hb : b ≠ a := hab.symm
      by_cases hbf : b = aFallback
      · subst hbf; simp [hb]
      · simp [hb, hbf]
    · by_cases haf : a = aFallback
      · subst haf
        by_cases hb : b = aStar
        · subst hb; simp [ha]
        · have hbf : b ≠ a := hab.symm
          simp [ha, hb, hbf]
      · simp [ha, haf]
  exhaustive := by
    refine eq_top_iff.mpr ?_
    calc
      (⊤ : α) = p ⊔ pᶜ := hcompl.symm
      _ ≤ Finset.univ.sup (fun a => if a = aStar then p else if a = aFallback then pᶜ else ⊥) := by
        refine sup_le ?_ ?_
        · have h1 := Finset.le_sup
            (f := fun a => if a = aStar then p else if a = aFallback then pᶜ else ⊥)
            (Finset.mem_univ aStar)
          simpa using h1
        · have h2 := Finset.le_sup
            (f := fun a => if a = aStar then p else if a = aFallback then pᶜ else ⊥)
            (Finset.mem_univ aFallback)
          simpa [hne.symm] using h2

/-- Joint $N$-player product partition `Partition α ((i : ι) → Act i)` in any `HeytingAlgebra`. -/
def partitionPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
    (P : ∀ i, Partition α (Act i)) : Partition α ((i : ι) → Act i) where
  prop f := Finset.univ.inf (fun i => P i (f i))
  disjoint f g hne := by
    have hex : ∃ i, f i ≠ g i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    refine le_antisymm ?_ bot_le
    calc
      Finset.univ.inf (fun j => P j (f j)) ⊓ Finset.univ.inf (fun j => P j (g j))
          ≤ P i (f i) ⊓ P i (g i) :=
            inf_le_inf (Finset.inf_le (Finset.mem_univ i)) (Finset.inf_le (Finset.mem_univ i))
      _ = ⊥ := (P i).disjoint hi
  exhaustive := by
    by_cases hne : ∀ i, Nonempty (Act i)
    · have hsub : ∀ s : Finset ι,
          Finset.univ.sup (fun f : (i : ι) → Act i => s.inf (fun i => P i (f i))) = ⊤ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          refine eq_top_iff.mpr ?_
          let f₀ : (i : ι) → Act i := fun i => Classical.choice (hne i)
          simpa using Finset.le_sup
            (f := fun _ : (i : ι) → Act i => (⊤ : α)) (Finset.mem_univ f₀)
        | insert j s hjs ih =>
          refine eq_top_iff.mpr ?_
          have htop : (⊤ : α) = (Finset.univ.sup (P j)) ⊓
              Finset.univ.sup (fun f : (i : ι) → Act i => s.inf (fun i => P i (f i))) := by
            rw [(P j).exhaustive, ih, top_inf_eq]
          rw [htop, finset_sup_inf, Finset.sup_le_iff]
          intro a _
          rw [inf_finset_sup, Finset.sup_le_iff]
          intro f _
          let f' : (i : ι) → Act i := Function.update f j a
          have hupd : P j a ⊓ s.inf (fun i => P i (f i)) =
              (insert j s).inf (fun i => P i (f' i)) := by
            rw [Finset.inf_insert]
            congr 1
            · simp [f']
            · refine Finset.inf_congr rfl fun i hi => ?_
              have hij : i ≠ j := fun h => hjs (h ▸ hi)
              simp [f', hij]
          rw [hupd]
          exact Finset.le_sup
            (f := fun g : (i : ι) → Act i => (insert j s).inf (fun i => P i (g i)))
            (Finset.mem_univ f')
      exact hsub Finset.univ
    · push Not at hne
      rcases hne with ⟨i, hi⟩
      have hemp : (Finset.univ : Finset (Act i)) = ∅ := by
        ext a; exact False.elim (hi.false a)
      have hbot_top : (⊥ : α) = ⊤ := by
        simpa [hemp] using (P i).exhaustive
      exact eq_top_iff.mpr (hbot_top ▸ bot_le)

theorem partitionPi_eq_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
    {P : ∀ i, Partition α (Act i)} {f : (i : ι) → Act i}
    (hf : ∀ i, P i (f i) = ⊤) :
    partitionPi P f = ⊤ := by
  change Finset.univ.inf (fun i => P i (f i)) = ⊤
  rw [eq_top_iff, Finset.le_inf_iff]
  intro i _
  rw [hf i]

theorem eval_partitionPi_of_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
    (M : StandardModel α) {P : ∀ i, Partition α (Act i)} {f : (i : ι) → Act i}
    (hf : ∀ i, M.eval (P i (f i))) :
    M.eval (partitionPi P f) := by
  change M.eval (Finset.univ.inf (fun i => P i (f i)))
  have hsub : ∀ s : Finset ι, M.eval (s.inf (fun i => P i (f i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using M.eval_top
    | insert j s _ ih =>
      rw [Finset.inf_insert]
      exact (M.eval_inf _ _).mpr ⟨hf j, ih⟩
  exact hsub Finset.univ

end NPlayerPartitions

/-- An $N$-player finite normal-form game with arbitrary per-player action and utility types. -/
structure NPlayerGame (ι : Type*) [Fintype ι]
    (Act U : ι → Type*) [∀ i, Fintype (Act i)] [∀ i, Fintype (U i)] where
  /-- Player `i`'s payoff function from the joint action profile. -/
  payoff : ∀ i, ((j : ι) → Act j) → U i

namespace NPlayerGame

/-- Player `i`'s utility partition induced by the joint action partitions `A`. -/
def outcome {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act U : ι → Type*} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (G : NPlayerGame ι Act U) (A : ∀ j, Partition α (Act j)) (i : ι) :
    Partition α (U i) :=
  (partitionPi A).map (G.payoff i)

end NPlayerGame

/-- **$N$-Player `MultiTargetBot`**: Player `i` plays target action `aStar i` iff it proves that
playing `aStar i` implies all other players `j ≠ i` play `aStar j`; otherwise it plays its
fallback/punishment action `aFallback i`. -/
structure IsMultiTargetBot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ j, Fintype (Act j)]
    (A : ∀ j, Partition α (Act j)) (i : ι)
    (aStar : ∀ j, Act j) (aFallback : Act i) : Prop where
  ne_fallback : aStar i ≠ aFallback
  target_eq : A i (aStar i) =
    □(A i (aStar i) ⇨ (Finset.univ.erase i).inf (fun j => A j (aStar j)))
  fallback_eq : A i aFallback = (A i (aStar i))ᶜ
  other_eq_bot : ∀ a, a ≠ aStar i → a ≠ aFallback → A i a = ⊥

/-- Any `MultiTargetBot`'s target proposition reduces to `□(⋀_{j ≠ i} A j (aStar j))`. -/
theorem multiTargetBot_eq_box_others {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ j, Fintype (Act j)]
    {A : ∀ j, Partition α (Act j)} {i : ι}
    {aStar : ∀ j, Act j} {aFallback : Act i}
    (h : IsMultiTargetBot A i aStar aFallback) :
    A i (aStar i) = □((Finset.univ.erase i).inf (fun j => A j (aStar j))) := by
  have hred := eq_box_top_of_eq_box_comp
    (nonExpansive_himp_const ((Finset.univ.erase i).inf (fun j => A j (aStar j)))) h.target_eq
  simpa using hred

/-- **$N$-Player Modal Folk Theorem (Mutual Target Realization)**: In *any* finite $N$-player
normal-form game over any Heyting `ProvabilityAlgebra`, if every player `i` runs a
`MultiTargetBot` targeting the joint profile `aStar`, then the entire profile `aStar` and all
its payoffs are provably achieved (`⊤`). -/
theorem multiTargetBot_all_achieve_target {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act U : ι → Type*} [∀ j, Fintype (Act j)] [∀ j, DecidableEq (Act j)]
    [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (G : NPlayerGame ι Act U)
    (A : ∀ j, Partition α (Act j))
    (aStar aFallback : ∀ j, Act j)
    (hbots : ∀ i, IsMultiTargetBot A i aStar (aFallback i)) :
    (∀ i, A i (aStar i) = ⊤) ∧
      (∀ i, G.outcome A i (G.payoff i aStar) = ⊤) := by
  have hnet : IsNetworkFairBot (fun _ : ι => (⊤ : α)) (fun i => Finset.univ.erase i)
      (fun i => A i (aStar i)) := by
    intro i
    simpa [relBox, top_himp] using (hbots i).target_eq
  have hall : ∀ i, A i (aStar i) = ⊤ := networkFairBot_all_cooperate hnet
  have hpi : partitionPi A aStar = ⊤ := partitionPi_eq_top hall
  refine ⟨hall, fun i => ?_⟩
  exact (partitionPi A).map_eq_top_of_eq_top (G.payoff i) hpi

/-- **$N$-Player Punishment of Static Deviations**: If any player `j₀` unconditionally plays a
deviating action `aDev ≠ aStar j₀`, then every other player `i ≠ j₀` running a `MultiTargetBot`
reduces `A i (aStar i)` to `□⊥` and executes its fallback/punishment action `aFallback i` in any
nontrivial `StandardModel`. -/
theorem multiTargetBot_punishes_deviator [Nontrivial α] (M : StandardModel α)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ j, Fintype (Act j)]
    (A : ∀ j, Partition α (Act j))
    {aStar : ∀ j, Act j} {i j₀ : ι} {aFallback : Act i} {aDev : Act j₀}
    (hi : IsMultiTargetBot A i aStar aFallback)
    (hne_ij : j₀ ≠ i) (hdev : A j₀ aDev = ⊤) (hne_act : aDev ≠ aStar j₀) :
    A i (aStar i) = □⊥ ∧ M.eval (A i aFallback) := by
  have hj₀_bot : A j₀ (aStar j₀) = ⊥ := (A j₀).eq_bot_of_eq_top hdev hne_act.symm
  have hinf_bot : (Finset.univ.erase i).inf (fun j => A j (aStar j)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc
      (Finset.univ.erase i).inf (fun j => A j (aStar j))
          ≤ A j₀ (aStar j₀) := Finset.inf_le (Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_univ j₀⟩)
      _ = ⊥ := hj₀_bot
  have haStar : A i (aStar i) = □⊥ := by
    rw [multiTargetBot_eq_box_others hi, hinf_bot]
  have hfall : M.eval (A i aFallback) := by
    rw [hi.fallback_eq, haStar]
    exact (M.eval_compl _).mpr M.not_eval_box_bot
  exact ⟨haStar, hfall⟩

/-- **Realizability of $N$-Player `MultiTargetBot`s (All Heyting `ProvabilityAlgebra`s)**:
For any target profile `aStar` and distinct fallbacks `aFallback`, there exists a family of
action partitions realizing `IsMultiTargetBot` for every player `i`. -/
theorem multiTargetBot_realizable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ j, Fintype (Act j)]
    (aStar aFallback : ∀ j, Act j) (hne : ∀ i, aStar i ≠ aFallback i) :
    ∃ A : ∀ j, Partition α (Act j), ∀ i, IsMultiTargetBot A i aStar (aFallback i) := by
  classical
  refine ⟨fun i => Partition.const (aStar i), fun i => ?_⟩
  exact
    { ne_fallback := hne i
      target_eq := by simp [Partition.const, box_top]
      fallback_eq := by simp [Partition.const, (hne i).symm]
      other_eq_bot := fun a ha _ => by simp [Partition.const, ha] }

/-- **Realizability of Arbitrary Mixed $N$-Player Rosters (`MultiTargetBot`s + Static Deviators)
in Any Classical (Complemented) `ProvabilityAlgebra` (`∀ a, a ⊔ aᶜ = ⊤`)**:
Given any subset of players running `MultiTargetBot` and the remaining players statically fixed
to arbitrary actions `aStatic`, `boxedSysFix` automatically constructs the joint family
of `Partition`s satisfying every player's specification simultaneously. -/
theorem mixedMultiTargetBot_realizable (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Act : ι → Type*} [∀ j, Fintype (Act j)]
    (isTarget : ι → Prop)
    (aStar aFallback aStatic : ∀ j, Act j)
    (hne : ∀ i, aStar i ≠ aFallback i) :
    ∃ A : ∀ j, Partition α (Act j),
      (∀ i, isTarget i → IsMultiTargetBot A i aStar (aFallback i)) ∧
      (∀ i, ¬ isTarget i → A i (aStatic i) = ⊤) := by
  classical
  let targetProp : (ι → α) → ι → α := fun x j =>
    if isTarget j then x j else if aStatic j = aStar j then ⊤ else ⊥
  let H : (ι → α) → (ι → α) := fun x i =>
    x i ⇨ (Finset.univ.erase i).inf (targetProp x)
  have htargetLip : ∀ j, BoxdotLipFun (fun x : ι → α => targetProp x j) := by
    intro j
    by_cases hj : isTarget j
    · simp only [targetProp, hj, ↓reduceIte]
      exact boxdotLipFun_proj j
    · simp only [targetProp, hj, ↓reduceIte]
      exact boxdotLipFun_const _
  have hinfLip : ∀ s : Finset ι, BoxdotLipFun (fun x : ι → α => s.inf (targetProp x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using boxdotLipFun_const (α := α) (ι := ι) ⊤
    | insert j s _ ih =>
      simpa [Finset.inf_insert] using boxdotLipFun_inf (htargetLip j) ih
  have hH : BoxdotLipSys H :=
    boxdotLipSys_iff.mpr fun i =>
      boxdotLipFun_himp (boxdotLipFun_proj i) (hinfLip (Finset.univ.erase i))
  let xStar : ι → α := boxedSysFix H
  have hxStar : ∀ i, xStar i = □(H xStar i) := boxedSysFix_eq hH
  let A : ∀ j, Partition α (Act j) := fun j =>
    if isTarget j then
      partitionOfCompl (aStar j) (aFallback j) (hne j) (xStar j) (hcompl (xStar j))
    else
      Partition.const (aStatic j)
  have hA_aStar : ∀ j, A j (aStar j) = targetProp xStar j := by
    intro j
    by_cases hj : isTarget j
    · simp [A, targetProp, hj, partitionOfCompl]
    · by_cases heq : aStatic j = aStar j
      · simp [A, targetProp, hj, Partition.const, heq]
      · simp [A, targetProp, hj, Partition.const, Ne.symm heq, heq]
  refine ⟨A, ?_, ?_⟩
  · intro i hi
    refine
      { ne_fallback := hne i
        target_eq := by
          have h1 : A i (aStar i) = xStar i := by simp [A, hi, partitionOfCompl]
          have h2 : (Finset.univ.erase i).inf (fun j => A j (aStar j)) =
              (Finset.univ.erase i).inf (targetProp xStar) :=
            Finset.inf_congr rfl fun j _ => hA_aStar j
          rw [h1, h2]
          exact hxStar i
        fallback_eq := by
          simp [A, hi, partitionOfCompl, (hne i).symm]
        other_eq_bot := fun a ha haf => by
          simp [A, hi, partitionOfCompl, ha, haf] }
  · intro i hni
    simp [A, hni, Partition.const]

/-- `NatKripke` is a classical (complemented) `ProvabilityAlgebra`, so
`mixedMultiTargetBot_realizable` applies directly to `NatKripke`. -/
theorem natKripke_compl_sup (a : NatKripke) : a ⊔ aᶜ = ⊤ := by
  ext n
  change n ∈ a.toSet ∪ a.toSetᶜ ↔ n ∈ Set.univ
  simp

/-! ### 5. Concrete `NatKripke` Evaluation of the 2-Box Fixed-Point Benchmark -/

/-- In `NatKripke`, the unique fixed point of `x = (□x)ᶜ ⊓ □(xᶜ)` is literally the singleton
`{1}` — verifying concretely that multi-box elimination reaches height `1` (neither `F(⊤) = ∅`
nor `F(⊥) = {1, 2, ...}`). -/
theorem natKripke_twoBox_eq {x : NatKripke} (hx : x = (□x)ᶜ ⊓ □(xᶜ)) :
    x = ⟨{1}⟩ := by
  have hclosed := twoBox_benchmark_closedForm hx
  rw [hclosed]
  ext n
  have hbox_bot : (□(⊥ : NatKripke)).toSet = {0} := by
    ext k
    change (∀ m < k, m ∈ (∅ : Set ℕ)) ↔ k = 0
    constructor
    · intro h
      by_contra hk
      exact h 0 (Nat.pos_of_ne_zero hk)
    · rintro rfl m hm
      omega
  change n ∈ (□(⊥ : NatKripke)).toSetᶜ ∩ {k | ∀ m < k, m ∈ ((□(⊥ : NatKripke)).toSetᶜ)ᶜ} ↔ n = 1
  rw [hbox_bot]
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    not_not]
  constructor
  · rintro ⟨hn0, hall⟩
    have hlt : ¬ (1 < n) := fun h1 => absurd (hall 1 h1) (by decide)
    omega
  · rintro rfl
    refine ⟨by decide, fun m hm => by omega⟩

end Rati.Modal.MultiAgents
