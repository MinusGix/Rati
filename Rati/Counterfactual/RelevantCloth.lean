/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Rati.Counterfactual.Bargaining

/-!
# Relevant Shared-Cloth Systems: Directed Dependencies, Blast Radius & Endogenous Fan-Out

This module upgrades flat `ClothSystem`s to **directed relevant cloth systems (`RelCloth W`)**,
where each wire `u` declares its upstream premises `deps u : Finset W`:

1. **§1 Transitive Dependency & Fixed-Point Cone (`DependsOn`, `depCone`)**:
   * `DependsOn sys u v`: reflexive-transitive closure of `v ∈ sys.deps u`.
   * On any `[Fintype W]`, `depCone sys u` computes the exact transitive dependency cone in
     `Fintype.card W` steps (`mem_depCone_iff_dependsOn`), giving decidable `DependsOn`,
     `IsSupported`, `IsContaminated`, and `evalRelWire`.
2. **§2 Relevant Paraconsistent Semantics (`evalRelWire`)**:
   * `IsSupported S u`: `u` and every transitive upstream dependency of `u` stays intact in `S`.
   * `IsContaminated S u`: some wire in `u`'s upstream dependency cone participates in an active
     clash in `S`.
   * `evalRelWire S u`: `.n` if unsupported (upstream severed), `.b` if supported & contaminated,
     `.t` if supported & uncontaminated.
   * Core theorems:
     - `evalRelWire_sever_upstream`: severing *any* upstream wire disconnects downstream wires
       (automatically blocking "rename `π`" cheats!).
     - `evalRelWire_blast_propagates`: active clashes propagate `.b` forward along dependencies.
     - `evalRelWire_relevant_paraconsistent`: clashes disjoint from `u`'s upstream cone leave
       `u` cleanly `.t` (relevant blast-radius containment).
3. **§3 Endogenous Fan-Out & Relevant Counterfactual Arenas (`RelArena`)**:
   * `downstreamCone` & `fanOut`: measures how deeply a wire is entangled in the interpreter DAG.
   * `unitTargetCont`: weight-free continuation scoring `+1` per intact target wire (no magic
     human weights — wire importance emerges strictly from dependency structure!).
4. **§4 Weight-Free `π = 3.0` DAG Benchmark (`piRelArena`)**:
   * Every target wire has identical unit weight (`+1` for `.t`, `0` for `.n`, `-10` for `.b`).
   * Proves `piRel_unique_optimal_sever_l2`: severing `l2Metric` uniquely maximizes total
     continuation surplus purely from endogenous fan-out, while severing `sharedPiBinding`
     automatically disconnects `trigAtPi` (`evalRelWire = .n`), and unrelated interpreter wires
     stay `.t` even under a clash (`piRel_relevant_paraconsistent`)!
-/

namespace Rati.Counterfactual

open Rati.Math
open Rati.Bargaining

/-! ### §1 Relevant Shared-Cloth Systems & Transitive Dependency Cones -/

/-- A **relevant shared-cloth system** extends `ClothSystem W` with a directed dependency map
`deps u : Finset W` listing the direct upstream premises/bindings that wire `u` relies on. -/
structure RelCloth (W : Type*) [DecidableEq W] extends ClothSystem W where
  /-- Direct upstream dependencies required by wire `u`. -/
  deps : W → Finset W

namespace RelCloth

variable {W : Type*} [DecidableEq W]

/-- Transitive dependency relation: `sys.DependsOn u v` holds when `u` relies on `v` directly or
through a chain of `deps` edges (reflexive and transitive). -/
def DependsOn (sys : RelCloth W) (u v : W) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ sys.deps a) u v

theorem dependsOn_refl (sys : RelCloth W) (u : W) : sys.DependsOn u u :=
  Relation.ReflTransGen.refl

theorem dependsOn_of_mem_deps (sys : RelCloth W) {u v : W} (hv : v ∈ sys.deps u) :
    sys.DependsOn u v :=
  Relation.ReflTransGen.single hv

theorem dependsOn_trans (sys : RelCloth W) {u v w : W}
    (huv : sys.DependsOn u v) (hvw : sys.DependsOn v w) : sys.DependsOn u w :=
  Relation.ReflTransGen.trans huv hvw

/-- One step of upstream dependency expansion: add all direct dependencies of `S`. -/
def depStep (sys : RelCloth W) (S : Finset W) : Finset W :=
  S ∪ S.biUnion sys.deps

theorem subset_depStep (sys : RelCloth W) (S : Finset W) : S ⊆ sys.depStep S :=
  Finset.subset_union_left

/-- `k`-step upstream dependency cone starting from `{u}`. -/
def depConeN (sys : RelCloth W) : ℕ → W → Finset W
  | 0, u => {u}
  | k + 1, u => sys.depStep (sys.depConeN k u)

theorem mem_depConeN_self (sys : RelCloth W) (u : W) : ∀ k, u ∈ sys.depConeN k u
  | 0 => Finset.mem_singleton_self u
  | k + 1 => sys.subset_depStep _ (sys.mem_depConeN_self u k)

theorem depConeN_sub_dependsOn (sys : RelCloth W) (u : W) :
    ∀ (k : ℕ) {v : W}, v ∈ sys.depConeN k u → sys.DependsOn u v
  | 0, v, hv => by
    rw [depConeN, Finset.mem_singleton] at hv
    exact hv ▸ Relation.ReflTransGen.refl
  | k + 1, v, hv => by
    rw [depConeN, depStep, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact sys.depConeN_sub_dependsOn u k hv
    · rw [Finset.mem_biUnion] at hv
      rcases hv with ⟨a, ha, hva⟩
      exact Relation.ReflTransGen.tail (sys.depConeN_sub_dependsOn u k ha) hva

theorem depConeN_fixed_or_card (sys : RelCloth W) (u : W) :
    ∀ k : ℕ, sys.depStep (sys.depConeN k u) = sys.depConeN k u ∨
      k + 1 ≤ (sys.depConeN k u).card
  | 0 => Or.inr (by simp [depConeN])
  | k + 1 => by
    rcases sys.depConeN_fixed_or_card u k with hfix | hcard
    · left
      change sys.depStep (sys.depStep (sys.depConeN k u)) = sys.depStep (sys.depConeN k u)
      rw [hfix]
      exact hfix
    · by_cases heq : sys.depConeN k u = sys.depConeN (k + 1) u
      · left
        rw [← heq]
        exact heq.symm
      · right
        have hssub : sys.depConeN k u ⊂ sys.depConeN (k + 1) u :=
          Finset.ssubset_iff_subset_ne.mpr ⟨sys.subset_depStep _, heq⟩
        have hlt : (sys.depConeN k u).card < (sys.depConeN (k + 1) u).card :=
          Finset.card_lt_card hssub
        omega

/-- Once `depConeN` reaches a fixed point at step `k`, it remains constant for all `k + m`. -/
theorem depConeN_add_eq_of_fixed (sys : RelCloth W) (u : W) {k : ℕ}
    (hfix : sys.depStep (sys.depConeN k u) = sys.depConeN k u) :
    ∀ m : ℕ, sys.depConeN (k + m) u = sys.depConeN k u
  | 0 => rfl
  | m + 1 => by
    change sys.depStep (sys.depConeN (k + m) u) = sys.depConeN k u
    rw [sys.depConeN_add_eq_of_fixed u hfix m, hfix]

/-- Complete upstream dependency cone on a finite wire type `W` (guaranteed fixed point after
`Fintype.card W` steps). -/
def depCone [Fintype W] (sys : RelCloth W) (u : W) : Finset W :=
  sys.depConeN (Fintype.card W) u

/-- Fast fixed-point evaluation: if `depConeN` stabilizes at step `k ≤ Fintype.card W`,
then `depCone u = depConeN k u`. -/
theorem depCone_eq_of_fixed [Fintype W] (sys : RelCloth W) (u : W) {k : ℕ}
    (hk : k ≤ Fintype.card W) (hfix : sys.depStep (sys.depConeN k u) = sys.depConeN k u) :
    sys.depCone u = sys.depConeN k u := by
  unfold depCone
  have hsplit : Fintype.card W = k + (Fintype.card W - k) := by omega
  rw [hsplit]
  exact sys.depConeN_add_eq_of_fixed u hfix (Fintype.card W - k)

theorem depCone_fixed [Fintype W] (sys : RelCloth W) (u : W) :
    sys.depStep (sys.depCone u) = sys.depCone u := by
  rcases sys.depConeN_fixed_or_card u (Fintype.card W) with hfix | hcard
  · exact hfix
  · exfalso
    have hle : (sys.depCone u).card ≤ Fintype.card W := Finset.card_le_univ _
    dsimp [depCone] at hle
    omega

/-- **Exact Characterization of `depCone`**: `v ∈ sys.depCone u ↔ sys.DependsOn u v`. -/
theorem mem_depCone_iff_dependsOn [Fintype W] (sys : RelCloth W) (u v : W) :
    v ∈ sys.depCone u ↔ sys.DependsOn u v := by
  constructor
  · exact sys.depConeN_sub_dependsOn u (Fintype.card W)
  · intro hdep
    induction hdep with
    | refl => exact sys.mem_depConeN_self u (Fintype.card W)
    | tail _ hstep ih =>
      rw [← sys.depCone_fixed u]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, ih, hstep⟩)

instance decidableDependsOn [Fintype W] (sys : RelCloth W) (u v : W) :
    Decidable (sys.DependsOn u v) :=
  decidable_of_iff (v ∈ sys.depCone u) (sys.mem_depCone_iff_dependsOn u v)

/-! ### §2 Relevant Support, Blast-Radius Contamination & Four-Valued Evaluation -/

/-- Wire `u` is **supported** in active set `S` iff `u` and every transitive upstream dependency
of `u` remains intact in `S`. -/
def IsSupported (sys : RelCloth W) (S : Finset W) (u : W) : Prop :=
  ∀ v : W, sys.DependsOn u v → v ∈ S

/-- Wire `u` is **contaminated** in `S` iff some wire `v` in `u`'s upstream dependency cone
participates in an active clash in `S`. -/
def IsContaminated (sys : RelCloth W) (S : Finset W) (u : W) : Prop :=
  ∃ v : W, sys.DependsOn u v ∧ sys.toClothSystem.InClash S v

theorem isSupported_iff_depCone_subset [Fintype W] (sys : RelCloth W) (S : Finset W) (u : W) :
    sys.IsSupported S u ↔ sys.depCone u ⊆ S := by
  constructor
  · intro hsup v hv
    exact hsup v ((sys.mem_depCone_iff_dependsOn u v).mp hv)
  · intro hsub v hdep
    exact hsub ((sys.mem_depCone_iff_dependsOn u v).mpr hdep)

theorem isContaminated_iff_exists_depCone [Fintype W] (sys : RelCloth W) (S : Finset W) (u : W) :
    sys.IsContaminated S u ↔ ∃ v ∈ sys.depCone u, sys.toClothSystem.InClash S v := by
  constructor
  · rintro ⟨v, hdep, hcl⟩
    exact ⟨v, (sys.mem_depCone_iff_dependsOn u v).mpr hdep, hcl⟩
  · rintro ⟨v, hv, hcl⟩
    exact ⟨v, (sys.mem_depCone_iff_dependsOn u v).mp hv, hcl⟩

instance decidableIsSupported [Fintype W] (sys : RelCloth W) (S : Finset W) (u : W) :
    Decidable (sys.IsSupported S u) :=
  decidable_of_iff (sys.depCone u ⊆ S) (sys.isSupported_iff_depCone_subset S u).symm

instance decidableIsContaminated [Fintype W] (sys : RelCloth W) (S : Finset W) (u : W) :
    Decidable (sys.IsContaminated S u) :=
  decidable_of_iff (∃ v ∈ sys.depCone u, sys.toClothSystem.InClash S v)
    (sys.isContaminated_iff_exists_depCone S u).symm

/-- **Relevant Paraconsistent Wire Evaluation**:
* Unsupported (self or any upstream dependency severed) `↦ .n` (disconnected),
* Supported & upstream cone intersects an active clash `↦ .b` (relevant blast radius),
* Supported & upstream cone clash-free `↦ .t` (coherent true path). -/
def evalRelWire [Fintype W] (sys : RelCloth W) (S : Finset W) (u : W) : Four :=
  if sys.IsSupported S u then
    if sys.IsContaminated S u then .b else .t
  else .n

/-- **Upstream Sever Disconnects Downstream**:
Severing *any* upstream dependency `v` of `u` forces `u` to `.n` (disconnecting any downstream
theorem or query that genuinely relies on `v` — preventing silent "rename" cheats). -/
theorem evalRelWire_sever_upstream [Fintype W] (sys : RelCloth W) (S : Finset W) {u v : W}
    (hdep : sys.DependsOn u v) :
    sys.evalRelWire (ClothSystem.sever v S) u = .n := by
  have hnot : ¬ sys.IsSupported (ClothSystem.sever v S) u := by
    intro hsup
    exact (Finset.mem_erase.mp (hsup v hdep)).1 rfl
  simp [evalRelWire, hnot]

/-- **Relevant Blast-Radius Propagation**:
If `u` is supported and relies on a wire `v` in an active clash, `.b` propagates forward to `u`. -/
theorem evalRelWire_blast_propagates [Fintype W] (sys : RelCloth W) (S : Finset W) {u v : W}
    (hsup : sys.IsSupported S u) (hdep : sys.DependsOn u v)
    (hcl : sys.toClothSystem.InClash S v) :
    sys.evalRelWire S u = .b := by
  have hcont : sys.IsContaminated S u := ⟨v, hdep, hcl⟩
  simp [evalRelWire, hsup, hcont]

/-- **Relevant Paraconsistency (Non-Explosion Outside Blast Radius)**:
If `u` is supported and no active clash touches `u`'s upstream dependency cone, `u` evaluates to
`.t` **even when clashes are exploding elsewhere in `S`**! -/
theorem evalRelWire_relevant_paraconsistent [Fintype W] (sys : RelCloth W) (S : Finset W) {u : W}
    (hsup : sys.IsSupported S u)
    (hdisj : ∀ C ∈ sys.clashes, C ⊆ S → ∀ v ∈ C, ¬ sys.DependsOn u v) :
    sys.evalRelWire S u = .t := by
  have hnot : ¬ sys.IsContaminated S u := by
    rintro ⟨v, hdep, ⟨C, hC, hCS, hvC⟩⟩
    exact hdisj C hC hCS v hvC hdep
  simp [evalRelWire, hsup, hnot]

/-- On a coherent configuration `S`, every supported wire evaluates to `.t`. -/
theorem evalRelWire_eq_t_of_coherent [Fintype W] (sys : RelCloth W) {S : Finset W} {u : W}
    (hcoh : sys.IsCoherent S) (hsup : sys.IsSupported S u) :
    sys.evalRelWire S u = .t :=
  sys.evalRelWire_relevant_paraconsistent S hsup fun C hC hCS _ _ => (hcoh C hC hCS).elim

/-- On a coherent configuration `S`, no wire evaluates to `.b`. -/
theorem evalRelWire_ne_b_of_coherent [Fintype W] (sys : RelCloth W) {S : Finset W}
    (hcoh : sys.IsCoherent S) (u : W) :
    sys.evalRelWire S u ≠ .b := by
  by_cases hsup : sys.IsSupported S u
  · rw [sys.evalRelWire_eq_t_of_coherent hcoh hsup]; decide
  · simp [evalRelWire, hsup]

/-! ### §3 Endogenous Fan-Out & Relevant Counterfactual Arenas -/

/-- All wires in `W` that transitively depend on wire `v` (the downstream cone of influence). -/
def downstreamCone [Fintype W] (sys : RelCloth W) (v : W) : Finset W :=
  Finset.univ.filter (fun u => sys.DependsOn u v)

/-- **Endogenous Fan-Out**: number of wires in the system that transitively depend on `v`. -/
def fanOut [Fintype W] (sys : RelCloth W) (v : W) : ℕ :=
  (sys.downstreamCone v).card

theorem mem_downstreamCone_iff [Fintype W] (sys : RelCloth W) (u v : W) :
    u ∈ sys.downstreamCone v ↔ sys.DependsOn u v := by
  simp [downstreamCone]

/-- A **relevant counterfactual arena**: same structure as `CounterfactualArena`, except wires are
evaluated using `RelCloth.evalRelWire` (propagating both upstream severing and relevant `.b`
blast radius!). Compiles directly to `NPlayerGame n R` for use with any `BargainingRule`. -/
structure RelArena.{uW, uR, uA} (n : ℕ) (W : Type uW)
    [DecidableEq W] [Fintype W] (R : Type uR) where
  sys : RelCloth W
  A : Fin n → Type uA
  [finA : ∀ i, Fintype (A i)]
  [nonemptyA : ∀ i, Nonempty (A i)]
  activeWires : (∀ i, A i) → Finset W
  cont : (W → Four) → Fin n → R

attribute [instance] RelArena.finA RelArena.nonemptyA

namespace RelArena

variable {n : ℕ} {W : Type*} [DecidableEq W] [Fintype W] {R : Type*}

/-- Relevant paraconsistent wire valuation induced by action profile `x`. -/
def evalProfile (Γ : RelArena n W R) (x : ∀ i, Γ.A i) : W → Four :=
  Γ.sys.evalRelWire (Γ.activeWires x)

/-- Whether profile `x` is clash-free. -/
def IsCoherentProfile (Γ : RelArena n W R) (x : ∀ i, Γ.A i) : Prop :=
  Γ.sys.IsCoherent (Γ.activeWires x)

/-- Compile a `RelArena` directly to an `NPlayerGame n R`. -/
def toGame (Γ : RelArena n W R) : NPlayerGame n R where
  A := Γ.A
  U x := Γ.cont (Γ.evalProfile x)

/-- Total continuation surplus across all `n` agents. -/
def totalSurplus [AddCommMonoid R] (Γ : RelArena n W R) (x : ∀ i, Γ.A i) : R :=
  ∑ i : Fin n, Γ.toGame.U x i

end RelArena

/-- **Weight-Free Unit Target Continuation**:
Every target wire in `targets` has identical unit weight (`+1` for `.t`, `0` for `.n`/`.f`,
`-rupturePen` for `.b`). Any difference in importance between upstream wires emerges **purely**
from their endogenous dependency fan-out into `targets`! -/
def unitTargetCont {W : Type*} [DecidableEq W] {R : Type*} [AddCommGroup R] [One R]
    (targets : Finset W) (rupturePen : R) (v : W → Four) : R :=
  ∑ u ∈ targets,
    match v u with
    | .t => 1
    | .f => 0
    | .n => 0
    | .b => -rupturePen

end RelCloth

/-! ### §4 Weight-Free `π = 3.0` DAG Benchmark (Zero Magic Weights!) -/

namespace RelevantExamples

open RelCloth

/-- A dependency DAG for *"What if `π = 3.0` from a trigonometric perspective?"*:
* **Base/leaf wires:** `piEq3`, `sharedPiBinding`, `trigPeriodic`, `l2Metric`, `arithCore`.
* **Derived query/interpreter wires (all scored with identical unit weight `+1`!):**
  - `trigAtPi` (`sin(π) = 0` at `π = 3.0`): depends on `piEq3`, `sharedPiBinding`, `trigPeriodic`.
  - `arcAtPi` (arc-length trig identity at `π = 3.0`): depends on `piEq3`, `sharedPiBinding`,
    `trigPeriodic`.
  - `euclidCircle` (`C/D = π` in `L₂`): depends on `l2Metric`.
  - `interpStep`, `interpAdd`, `interpCmp`, `interpMem`: four core interpreter operations all
    depending on `arithCore` (giving `arithCore` endogenous fan-out `5` vs. `l2Metric`'s `2`!). -/
inductive PiRelWire : Type
  | piEq3
  | sharedPiBinding
  | trigPeriodic
  | l2Metric
  | arithCore
  | trigAtPi
  | arcAtPi
  | euclidCircle
  | interpStep
  | interpAdd
  | interpCmp
  | interpMem
deriving DecidableEq, Repr

instance : Fintype PiRelWire where
  elems := {.piEq3, .sharedPiBinding, .trigPeriodic, .l2Metric, .arithCore,
    .trigAtPi, .arcAtPi, .euclidCircle, .interpStep, .interpAdd, .interpCmp, .interpMem}
  complete w := by cases w <;> simp

/-- Direct upstream dependencies of each wire in the `π = 3.0` DAG. -/
def piRelDeps : PiRelWire → Finset PiRelWire
  | .trigAtPi => {.piEq3, .sharedPiBinding, .trigPeriodic}
  | .arcAtPi => {.piEq3, .sharedPiBinding, .trigPeriodic}
  | .euclidCircle => {.l2Metric}
  | .interpStep => {.arithCore}
  | .interpAdd => {.arithCore}
  | .interpCmp => {.arithCore}
  | .interpMem => {.arithCore}
  | _ => ∅

/-- The single minimal clash: keeping `piEq3`, `sharedPiBinding`, `l2Metric`, and `arithCore`
simultaneously intact. -/
def piRelClash : Finset PiRelWire :=
  {.piEq3, .sharedPiBinding, .l2Metric, .arithCore}

/-- The relevant shared-cloth DAG for `π = 3.0`. -/
def piRelCloth : RelCloth PiRelWire where
  clashes := {piRelClash}
  nonempty_clashes := by
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨.piEq3, by simp [piRelClash]⟩
  deps := piRelDeps

/-- Because `piRelDeps` has depth 1, `depCone` stabilizes at step 1 for every wire `u`. -/
private theorem piRel_depCone_eq_step1 (u : PiRelWire) :
    piRelCloth.depCone u = piRelCloth.depConeN 1 u := by
  apply piRelCloth.depCone_eq_of_fixed u (k := 1)
  · decide
  · cases u <;> simp [RelCloth.depStep, RelCloth.depConeN, piRelCloth, piRelDeps]

private theorem piRel_depCone_explicit (u : PiRelWire) :
    piRelCloth.depCone u =
      match u with
      | .trigAtPi => {.trigAtPi, .piEq3, .sharedPiBinding, .trigPeriodic}
      | .arcAtPi => {.arcAtPi, .piEq3, .sharedPiBinding, .trigPeriodic}
      | .euclidCircle => {.euclidCircle, .l2Metric}
      | .interpStep => {.interpStep, .arithCore}
      | .interpAdd => {.interpAdd, .arithCore}
      | .interpCmp => {.interpCmp, .arithCore}
      | .interpMem => {.interpMem, .arithCore}
      | w => {w} := by
  rw [piRel_depCone_eq_step1]
  cases u <;> ext v <;> simp [RelCloth.depConeN, RelCloth.depStep, piRelCloth, piRelDeps] <;> tauto

/-- Endogenous fan-out: `arithCore` has strictly higher fan-out (`5`) than `l2Metric` (`2`),
purely from graph topology (zero hand-coded weights!). -/
theorem piRel_fanOut_arith_gt_l2 :
    piRelCloth.fanOut .l2Metric < piRelCloth.fanOut .arithCore := by
  have hcone_l2 : piRelCloth.downstreamCone .l2Metric = {.l2Metric, .euclidCircle} := by
    ext u
    rw [piRelCloth.mem_downstreamCone_iff, ← piRelCloth.mem_depCone_iff_dependsOn,
      piRel_depCone_explicit]
    cases u <;> simp
  have hcone_arith : piRelCloth.downstreamCone .arithCore =
      {.arithCore, .interpStep, .interpAdd, .interpCmp, .interpMem} := by
    ext u
    rw [piRelCloth.mem_downstreamCone_iff, ← piRelCloth.mem_depCone_iff_dependsOn,
      piRel_depCone_explicit]
    cases u <;> simp
  unfold RelCloth.fanOut
  rw [hcone_l2, hcone_arith]
  decide

/-- **Automatic Anti-Cheat via Directed Dependencies**:
Severing `sharedPiBinding` ("renaming `π` away from trig") automatically disconnects `trigAtPi`
(`evalRelWire = .n`), even if `trigAtPi`, `piEq3`, and `trigPeriodic` all stay in the active set! -/
theorem piRel_sever_binding_kills_trigAtPi (S : Finset PiRelWire) :
    piRelCloth.evalRelWire (ClothSystem.sever .sharedPiBinding S) .trigAtPi = .n :=
  piRelCloth.evalRelWire_sever_upstream S
    (piRelCloth.dependsOn_of_mem_deps (by simp [piRelCloth, piRelDeps]))

/-- **Relevant Blast-Radius Contamination**:
When all 12 wires remain intact (triggering `piRelClash`), `.b` propagates forward from
`arithCore` into `interpStep` and from `sharedPiBinding` into `trigAtPi` — yet `trigPeriodic`
(which does NOT depend on `piRelClash`) stays cleanly `.t`! -/
theorem piRel_blast_and_paraconsistency :
    piRelCloth.evalRelWire Finset.univ .interpStep = .b ∧
    piRelCloth.evalRelWire Finset.univ .trigAtPi = .b ∧
    piRelCloth.evalRelWire Finset.univ .trigPeriodic = .t := by
  refine ⟨?_, ?_, ?_⟩
  · apply piRelCloth.evalRelWire_blast_propagates Finset.univ (v := .arithCore)
    · intro v _; exact Finset.mem_univ v
    · exact piRelCloth.dependsOn_of_mem_deps (by simp [piRelCloth, piRelDeps])
    · exact ⟨piRelClash, Finset.mem_singleton_self _, Finset.subset_univ _, by simp [piRelClash]⟩
  · apply piRelCloth.evalRelWire_blast_propagates Finset.univ (v := .sharedPiBinding)
    · intro v _; exact Finset.mem_univ v
    · exact piRelCloth.dependsOn_of_mem_deps (by simp [piRelCloth, piRelDeps])
    · exact ⟨piRelClash, Finset.mem_singleton_self _, Finset.subset_univ _, by simp [piRelClash]⟩
  · apply piRelCloth.evalRelWire_relevant_paraconsistent Finset.univ
    · intro v _; exact Finset.mem_univ v
    · intro C hC _ v hv hdep
      rw [Finset.mem_singleton.mp hC] at hv
      cases hdep using Relation.ReflTransGen.head_induction_on with
      | refl => simp [piRelClash] at hv
      | head hstep _ => simp [piRelCloth, piRelDeps] at hstep

/-- Player 0's actions (Counterfactual Query over `{piEq3, sharedPiBinding}`). -/
inductive PiRelAct0 : Type
  | keepBoth
  | severBinding
  | severPiEq3
deriving DecidableEq, Repr

instance : Fintype PiRelAct0 where
  elems := {.keepBoth, .severBinding, .severPiEq3}
  complete a := by cases a <;> simp

instance : Nonempty PiRelAct0 := ⟨.keepBoth⟩

/-- Player 1's actions (Interpreter `M` over `{l2Metric, arithCore}`). -/
inductive PiRelAct1 : Type
  | keepBoth
  | severL2
  | severArith
deriving DecidableEq, Repr

instance : Fintype PiRelAct1 where
  elems := {.keepBoth, .severL2, .severArith}
  complete a := by cases a <;> simp

instance : Nonempty PiRelAct1 := ⟨.keepBoth⟩

def PiRelAct : Fin 2 → Type
  | ⟨0, _⟩ => PiRelAct0
  | ⟨1, _⟩ => PiRelAct1

instance : ∀ i : Fin 2, Fintype (PiRelAct i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype PiRelAct0)
  | ⟨1, _⟩ => inferInstanceAs (Fintype PiRelAct1)

instance : ∀ i : Fin 2, Nonempty (PiRelAct i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty PiRelAct0)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty PiRelAct1)

/-- Active wire set induced by `(a₀, a₁)` (all derived wires stay in the active set; their
liveness is determined purely by `IsSupported`!). -/
def piRelActiveWires (a₀ : PiRelAct0) (a₁ : PiRelAct1) : Finset PiRelWire :=
  let s0 := match a₀ with
    | .keepBoth => Finset.univ
    | .severBinding => ClothSystem.sever .sharedPiBinding Finset.univ
    | .severPiEq3 => ClothSystem.sever .piEq3 Finset.univ
  match a₁ with
  | .keepBoth => s0
  | .severL2 => ClothSystem.sever .l2Metric s0
  | .severArith => ClothSystem.sever .arithCore s0

/-- Player 0's target queries: `{piEq3, trigAtPi, arcAtPi}` (all unit weight `+1`!). -/
def piRelTargets0 : Finset PiRelWire := {.piEq3, .trigAtPi, .arcAtPi}

/-- Player 1's target queries: `{euclidCircle, interpStep, interpAdd, interpCmp, interpMem}`
(all unit weight `+1`!). -/
def piRelTargets1 : Finset PiRelWire :=
  {.euclidCircle, .interpStep, .interpAdd, .interpCmp, .interpMem}

/-- **Weight-Free Relevant Counterfactual Arena for `π = 3.0`**:
Zero hand-tuned wire weights — every target wire in `piRelTargets0` and `piRelTargets1` has
identical unit weight `+1` (with uniform rupture penalty `10`). -/
def piRelArena : RelArena 2 PiRelWire ℚ where
  sys := piRelCloth
  A := PiRelAct
  activeWires x := piRelActiveWires (x 0) (x 1)
  cont v
    | ⟨0, _⟩ => unitTargetCont piRelTargets0 10 v
    | ⟨1, _⟩ => unitTargetCont piRelTargets1 10 v

def piRelProfile (a₀ : PiRelAct0) (a₁ : PiRelAct1) : ∀ i : Fin 2, piRelArena.A i
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

private theorem piRel_totalSurplus_explicit (a₀ : PiRelAct0) (a₁ : PiRelAct1) :
    piRelArena.totalSurplus (piRelProfile a₀ a₁) =
      match a₀, a₁ with
      | .keepBoth, .keepBoth => -80
      | .keepBoth, .severL2 => 7
      | .keepBoth, .severArith => 4
      | .severBinding, .keepBoth => 6
      | .severBinding, .severL2 => 5
      | .severBinding, .severArith => 2
      | .severPiEq3, .keepBoth => 5
      | .severPiEq3, .severL2 => 4
      | .severPiEq3, .severArith => 1 := by
  have hsum :
      piRelArena.totalSurplus (piRelProfile a₀ a₁) =
        unitTargetCont piRelTargets0 10 (piRelCloth.evalRelWire (piRelActiveWires a₀ a₁)) +
        unitTargetCont piRelTargets1 10 (piRelCloth.evalRelWire (piRelActiveWires a₀ a₁)) := by
    simp [RelArena.totalSurplus, RelArena.toGame, RelArena.evalProfile,
      piRelArena, piRelProfile, Fin.sum_univ_two]
  rw [hsum]
  simp only [unitTargetCont, piRelTargets0, piRelTargets1]
  simp only [Finset.sum_insert (by decide : PiRelWire.piEq3 ∉ ({.trigAtPi, .arcAtPi} : Finset _)),
    Finset.sum_insert (by decide : PiRelWire.trigAtPi ∉ ({.arcAtPi} : Finset _)),
    Finset.sum_insert (by decide : PiRelWire.euclidCircle ∉
      ({.interpStep, .interpAdd, .interpCmp, .interpMem} : Finset _)),
    Finset.sum_insert (by decide : PiRelWire.interpStep ∉
      ({.interpAdd, .interpCmp, .interpMem} : Finset _)),
    Finset.sum_insert (by decide : PiRelWire.interpAdd ∉
      ({.interpCmp, .interpMem} : Finset _)),
    Finset.sum_insert (by decide : PiRelWire.interpCmp ∉ ({.interpMem} : Finset _)),
    Finset.sum_singleton]
  simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
    RelCloth.isContaminated_iff_exists_depCone, piRel_depCone_explicit]
  cases a₀ <;> cases a₁ <;>
    simp [ClothSystem.InClash, ClothSystem.sever, piRelCloth, piRelClash, piRelActiveWires,
      Finset.subset_iff] <;>
    norm_num

/-- **Weight-Free Endogenous Selection Theorem**:
With *identical unit weight `+1`* on every target wire, `(keepBoth, severL2)` is coherent and
uniquely maximizes total continuation surplus (`7`), strictly beating:
* rupture `(-80)`,
* the "rename `π`" cheat `(severBinding, keepBoth)` (`6` — automatically losing `trigAtPi` and
  `arcAtPi` via upstream sever propagation!),
* dropping `π = 3.0` (`5`), and
* breaking interpreter arithmetic (`4` — automatically losing all 4 `interp*` targets!). -/
theorem piRel_unique_optimal_sever_l2 :
    piRelArena.IsCoherentProfile (piRelProfile .keepBoth .severL2) ∧
    ∀ a₀ : PiRelAct0, ∀ a₁ : PiRelAct1, (a₀ ≠ .keepBoth ∨ a₁ ≠ .severL2) →
      piRelArena.totalSurplus (piRelProfile a₀ a₁) <
        piRelArena.totalSurplus (piRelProfile .keepBoth .severL2) := by
  constructor
  · intro C hC hsub
    rw [Finset.mem_singleton.mp hC] at hsub
    have hl2 : PiRelWire.l2Metric ∈ piRelArena.activeWires (piRelProfile .keepBoth .severL2) :=
      hsub (by simp [piRelClash])
    simp [piRelArena, piRelProfile, piRelActiveWires, ClothSystem.sever] at hl2
  · intro a₀ a₁ hne
    rw [piRel_totalSurplus_explicit a₀ a₁, piRel_totalSurplus_explicit .keepBoth .severL2]
    cases a₀ <;> cases a₁
    · norm_num
    · exact absurd rfl (hne.resolve_left (by simp))
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

end RelevantExamples

end Rati.Counterfactual
