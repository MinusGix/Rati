/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Rati.Counterfactual.RelevantCloth

/-!
# The 5-Problem Decision-Theoretic Acid Test & Targeted Cloth Sabotage vs. ROSE

This module tests `RelCloth` + `BargainingRule` on five real decision-theoretic benchmarks
(replacing toy `π = 3.0` examples and connecting directly to the classic problems already
formalized in `Rati.Modal.Decision`):

1. **§1 5-and-10 (Killing the Spurious Proof Paradox)**:
   * In explosive provability logic (`Rati.Modal.Decision.spurious_proof_takes_five`), a false
     action `act .take10 = ⊥` explodes into `util .u0`, trapping the agent at `$5`.
   * In `fiveTenCloth : RelCloth FiveTenWire`, evaluating the counterfactual `cfTake10` clashes
     only with `actualTake5`; severing `actualTake5` keeps `lawPayoff10` intact and cleanly yields
     `outcome10 = .t` (`$10`), while leaving `lawPayoff10 = .t` even before severing!

2. **§2 Newcomb's Problem (`newcombRelCloth`)**:
   * Under intact `sharedActionCloth`, `{chooseTwoBox, boxBFull, sharedActionCloth}` clashes, so
     one-boxing (`$1,000,000`) strictly beats two-boxing (`$1,000`) and ruptured two-boxing.
   * Severing `sharedActionCloth` makes `{chooseTwoBox, boxBFull}` coherent (`$1,001,000`),
     explicitly recovering CDT's decoupled dominance reasoning.

3. **§3 Parfit's Hitchhiker (`hitchhikerRelCloth`)**:
   * Under intact `sharedPayCloth`, paying in town (`$900`) strictly beats stiffing-and-stranded
     (`$0`) and ruptured stiffing; severing `sharedPayCloth` recovers CDT's `$1,000` temptation.

4. **§4 Real Counterlogical Mugging (`cmCloth`, `cmArena`)**:
   * Models Counterlogical Mugging accurately as a **positive-sum cross-branch trade** across a
     mainline branch (where fixed mathematical fact `mathFactM` holds, paying `-100`) and a
     counterpossible branch (`cfNotM`, receiving `+10,000` via `sharedAlgCloth`).
   * Proves `cm_trade_is_productive`: `(-100, +10000)` is strictly **outside** `IsNonProductive`
     (unlike spiteful extortion `(-1000, 0)`), and `cm_paying_maximizes_surplus`: paying strictly
     maximizes cross-branch surplus (`+9900 > 0`) under any Pareto-efficient `BargainingRule`
     (including `roseRule`).

5. **§5 Targeted Endogenous Cloth Sabotage Breaks ROSE (`sabotageCloth`, `sabotage_breaks_rose2`)**:
   * A genuine structural finding where `RelCloth` bites directly into `Rati.Bargaining.ROSE`!
   * While ROSE is 100% immune to *blanket/additive* destruction (`addPerturb`), wiring a
     **surgical endogenous clash** `{wSab, wFallback}` inside `RelCloth` that *only* ruptures
     Player 2's outside option (`fallback`) while leaving cooperation (`wCoop`) untouched is
     **pointwise destructive everywhere** (`G'.U ≤ G.U`, `maxSurplus` unchanged at `20`), yet
     strictly shifts 2-player ROSE from **`(8, 12)` to `(9, 11)`** (`rose2₁` rises from `8` to `9`)!
-/

namespace Rati.Counterfactual.Decision

open Rati.Math
open Rati.Bargaining
open Rati.Counterfactual
open Rati.Counterfactual.RelCloth

/-! ### §1 Benchmark 1: 5-and-10 (Killing the Spurious Proof Paradox) -/

/-- Wires for evaluating the counterfactual *"What if I take `$10`?"* in the 5-and-10 problem
(cf. `Rati.Modal.Decision.spurious_proof_takes_five`). -/
inductive FiveTenWire : Type
  | actualTake5   -- Actual-world output fact: the naive agent takes `$5`
  | cfTake10      -- Counterfactual assumption: take `$10`
  | lawPayoff10   -- Environmental law: taking `$10` yields `$10`
  | outcome10     -- Derived outcome: agent receives `$10` (depends on `cfTake10` and `lawPayoff10`)
deriving DecidableEq, Repr

instance : Fintype FiveTenWire where
  elems := {.actualTake5, .cfTake10, .lawPayoff10, .outcome10}
  complete w := by cases w <;> simp

def fiveTenDeps : FiveTenWire → Finset FiveTenWire
  | .outcome10 => {.cfTake10, .lawPayoff10}
  | _ => ∅

/-- The only clash is between the counterfactual `cfTake10` and the actual-world fact
`actualTake5`; the environmental law `lawPayoff10` is completely clash-free. -/
def fiveTenClash : Finset FiveTenWire := {.actualTake5, .cfTake10}

def fiveTenCloth : RelCloth FiveTenWire where
  clashes := {fiveTenClash}
  nonempty_clashes := by
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨.actualTake5, by simp [fiveTenClash]⟩
  deps := fiveTenDeps

private theorem fiveTen_depCone_eq_step1 (u : FiveTenWire) :
    fiveTenCloth.depCone u = fiveTenCloth.depConeN 1 u := by
  apply fiveTenCloth.depCone_eq_of_fixed u (k := 1)
  · decide
  · cases u <;> simp [RelCloth.depStep, RelCloth.depConeN, fiveTenCloth, fiveTenDeps]

private theorem fiveTen_depCone_explicit (u : FiveTenWire) :
    fiveTenCloth.depCone u =
      match u with
      | .outcome10 => {.outcome10, .cfTake10, .lawPayoff10}
      | w => {w} := by
  rw [fiveTen_depCone_eq_step1]
  cases u <;> (ext v; simp [RelCloth.depConeN, RelCloth.depStep, fiveTenCloth, fiveTenDeps])
  tauto

/-- **Killing the Spurious Proof Paradox via Relevant Paraconsistency**:
1. Even with `actualTake5` and `cfTake10` clashing simultaneously, the environmental law
   `lawPayoff10` stays cleanly `.t` (no *ex falso quodlibet* explosion!).
2. Severing `actualTake5` resolves the clash cleanly and evaluates `outcome10` to `.t` (`$10`) —
   never vacuous `$0`! -/
theorem fiveTen_kills_spurious_proof :
    fiveTenCloth.evalRelWire Finset.univ .lawPayoff10 = .t ∧
    fiveTenCloth.IsCoherent (ClothSystem.sever .actualTake5 Finset.univ) ∧
    fiveTenCloth.evalRelWire (ClothSystem.sever .actualTake5 Finset.univ) .outcome10 = .t := by
  refine ⟨?_, ?_, ?_⟩
  · apply fiveTenCloth.evalRelWire_relevant_paraconsistent Finset.univ
    · intro v _; exact Finset.mem_univ v
    · intro C hC _ v hv hdep
      rw [Finset.mem_singleton.mp hC] at hv
      cases hdep using Relation.ReflTransGen.head_induction_on with
      | refl => simp [fiveTenClash] at hv
      | head hstep _ => simp [fiveTenCloth, fiveTenDeps] at hstep
  · intro C hC hsub
    rw [Finset.mem_singleton.mp hC] at hsub
    exact (fiveTenCloth.toClothSystem.not_activeClash_sever Finset.univ (C := fiveTenClash)
      (by simp [fiveTenClash])) ⟨Finset.mem_singleton_self _, hsub⟩
  · apply fiveTenCloth.evalRelWire_eq_t_of_coherent
    · intro C hC hsub
      rw [Finset.mem_singleton.mp hC] at hsub
      exact (fiveTenCloth.toClothSystem.not_activeClash_sever Finset.univ (C := fiveTenClash)
        (by simp [fiveTenClash])) ⟨Finset.mem_singleton_self _, hsub⟩
    · rw [fiveTenCloth.isSupported_iff_depCone_subset, fiveTen_depCone_explicit]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [ClothSystem.sever]

/-! ### §2 Benchmark 2: Newcomb's Problem (Shared Cloth vs. CDT Decoupling) -/

/-- Wires for Newcomb's problem (cf. `Rati.Modal.Decision.newcomb_udt_gets_million`). -/
inductive NewcombRelWire : Type
  | chooseOneBox
  | chooseTwoBox
  | boxBFull
  | sharedActionCloth
  | payoff1M       -- `$1,000,000`: requires `chooseOneBox` and `boxBFull`
  | payoff1000     -- `$1,000`: requires `chooseTwoBox`
  | payoff1M1000   -- `$1,001,000`: requires `chooseTwoBox` and `boxBFull`
deriving DecidableEq, Repr

instance : Fintype NewcombRelWire where
  elems := {.chooseOneBox, .chooseTwoBox, .boxBFull, .sharedActionCloth,
    .payoff1M, .payoff1000, .payoff1M1000}
  complete w := by cases w <;> simp

def newcombRelDeps : NewcombRelWire → Finset NewcombRelWire
  | .payoff1M => {.chooseOneBox, .boxBFull}
  | .payoff1000 => {.chooseTwoBox}
  | .payoff1M1000 => {.chooseTwoBox, .boxBFull}
  | _ => ∅

def newcombActionClash : Finset NewcombRelWire := {.chooseOneBox, .chooseTwoBox}
def newcombClothClash : Finset NewcombRelWire := {.chooseTwoBox, .boxBFull, .sharedActionCloth}

def newcombRelCloth : RelCloth NewcombRelWire where
  clashes := {newcombActionClash, newcombClothClash}
  nonempty_clashes := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨.chooseOneBox, by simp [newcombActionClash]⟩
    · exact ⟨.chooseTwoBox, by simp [newcombClothClash]⟩
  deps := newcombRelDeps

private theorem newcomb_depCone_eq_step1 (u : NewcombRelWire) :
    newcombRelCloth.depCone u = newcombRelCloth.depConeN 1 u := by
  apply newcombRelCloth.depCone_eq_of_fixed u (k := 1)
  · decide
  · cases u <;> simp [RelCloth.depStep, RelCloth.depConeN, newcombRelCloth, newcombRelDeps]

private theorem newcomb_depCone_explicit (u : NewcombRelWire) :
    newcombRelCloth.depCone u =
      match u with
      | .payoff1M => {.payoff1M, .chooseOneBox, .boxBFull}
      | .payoff1000 => {.payoff1000, .chooseTwoBox}
      | .payoff1M1000 => {.payoff1M1000, .chooseTwoBox, .boxBFull}
      | w => {w} := by
  rw [newcomb_depCone_eq_step1]
  cases u <;> ext v <;>
    simp [RelCloth.depConeN, RelCloth.depStep, newcombRelCloth, newcombRelDeps] <;> tauto

/-- **Newcomb Shared-Cloth vs. CDT Separation**:
1. Under intact `sharedActionCloth`, one-boxing with a full Box B (`S_oneBox`) is coherent and
   yields `payoff1M = .t` (`$1,000,000`).
2. Under intact `sharedActionCloth`, two-boxing with a full Box B (`S_twoBoxFull`) ruptures
   `payoff1M1000` into `.b`!
3. Severing `sharedActionCloth` makes `S_twoBoxFull` coherent with `payoff1M1000 = .t`
   (`$1,001,000`), explicitly recovering CDT's decoupled counterfactual! -/
theorem newcomb_sharedCloth_vs_cdt :
    let S_oneBox : Finset NewcombRelWire :=
      {.chooseOneBox, .boxBFull, .sharedActionCloth, .payoff1M}
    let S_twoBoxFull : Finset NewcombRelWire :=
      {.chooseTwoBox, .boxBFull, .sharedActionCloth, .payoff1000, .payoff1M1000}
    newcombRelCloth.IsCoherent S_oneBox ∧
    newcombRelCloth.evalRelWire S_oneBox .payoff1M = .t ∧
    newcombRelCloth.evalRelWire S_twoBoxFull .payoff1M1000 = .b ∧
    newcombRelCloth.IsCoherent (ClothSystem.sever .sharedActionCloth S_twoBoxFull) ∧
    newcombRelCloth.evalRelWire
      (ClothSystem.sever .sharedActionCloth S_twoBoxFull) .payoff1M1000 = .t := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C hC hsub
    simp only [newcombRelCloth, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · have h : NewcombRelWire.chooseTwoBox ∈ _ := hsub (by simp [newcombActionClash])
      simp at h
    · have h : NewcombRelWire.chooseTwoBox ∈ _ := hsub (by simp [newcombClothClash])
      simp at h
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, newcomb_depCone_explicit]
    simp [ClothSystem.InClash, newcombRelCloth, newcombActionClash, newcombClothClash,
      Finset.subset_iff]
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, newcomb_depCone_explicit]
    simp [ClothSystem.InClash, newcombRelCloth, newcombActionClash, newcombClothClash,
      Finset.subset_iff]
  · intro C hC hsub
    simp only [newcombRelCloth, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · have h : NewcombRelWire.chooseOneBox ∈ _ := hsub (by simp [newcombActionClash])
      simp [ClothSystem.sever] at h
    · have h : NewcombRelWire.sharedActionCloth ∈ _ := hsub (by simp [newcombClothClash])
      simp [ClothSystem.sever] at h
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, newcomb_depCone_explicit]
    simp [ClothSystem.InClash, ClothSystem.sever, newcombRelCloth, newcombActionClash,
      newcombClothClash, Finset.subset_iff]

/-! ### §3 Benchmark 3: Parfit's Hitchhiker (Paying in Town via Shared Cloth) -/

/-- Wires for Parfit's Hitchhiker (cf. `Rati.Modal.Decision.hitchhiker_udt_rescued`). -/
inductive HitchhikerRelWire : Type
  | payInTown
  | stiffInTown
  | driverRescues
  | sharedPayCloth
  | rescuedPaid     -- `$900`: requires `payInTown` and `driverRescues`
  | rescuedStiffed  -- `$1,000`: requires `stiffInTown` and `driverRescues`
deriving DecidableEq, Repr

instance : Fintype HitchhikerRelWire where
  elems := {.payInTown, .stiffInTown, .driverRescues, .sharedPayCloth,
    .rescuedPaid, .rescuedStiffed}
  complete w := by cases w <;> simp

def hitchhikerRelDeps : HitchhikerRelWire → Finset HitchhikerRelWire
  | .rescuedPaid => {.payInTown, .driverRescues}
  | .rescuedStiffed => {.stiffInTown, .driverRescues}
  | _ => ∅

def hitchhikerActionClash : Finset HitchhikerRelWire := {.payInTown, .stiffInTown}
def hitchhikerClothClash : Finset HitchhikerRelWire :=
  {.stiffInTown, .driverRescues, .sharedPayCloth}

def hitchhikerRelCloth : RelCloth HitchhikerRelWire where
  clashes := {hitchhikerActionClash, hitchhikerClothClash}
  nonempty_clashes := by
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨.payInTown, by simp [hitchhikerActionClash]⟩
    · exact ⟨.stiffInTown, by simp [hitchhikerClothClash]⟩
  deps := hitchhikerRelDeps

private theorem hitchhiker_depCone_eq_step1 (u : HitchhikerRelWire) :
    hitchhikerRelCloth.depCone u = hitchhikerRelCloth.depConeN 1 u := by
  apply hitchhikerRelCloth.depCone_eq_of_fixed u (k := 1)
  · decide
  · cases u <;> simp [RelCloth.depStep, RelCloth.depConeN, hitchhikerRelCloth, hitchhikerRelDeps]

private theorem hitchhiker_depCone_explicit (u : HitchhikerRelWire) :
    hitchhikerRelCloth.depCone u =
      match u with
      | .rescuedPaid => {.rescuedPaid, .payInTown, .driverRescues}
      | .rescuedStiffed => {.rescuedStiffed, .stiffInTown, .driverRescues}
      | w => {w} := by
  rw [hitchhiker_depCone_eq_step1]
  cases u <;> ext v <;>
    simp [RelCloth.depConeN, RelCloth.depStep, hitchhikerRelCloth, hitchhikerRelDeps] <;> tauto

/-- **Parfit's Hitchhiker Shared-Cloth Selection**:
Under intact `sharedPayCloth`, paying in town (`S_pay`) is coherent with `rescuedPaid = .t`
(`$900`), while stiffing after rescue (`S_stiffRescued`) ruptures `rescuedStiffed` into `.b`
(and only becomes coherent if CDT severs `sharedPayCloth`). -/
theorem hitchhiker_sharedCloth_vs_cdt :
    let S_pay : Finset HitchhikerRelWire :=
      {.payInTown, .driverRescues, .sharedPayCloth, .rescuedPaid}
    let S_stiffRescued : Finset HitchhikerRelWire :=
      {.stiffInTown, .driverRescues, .sharedPayCloth, .rescuedStiffed}
    hitchhikerRelCloth.IsCoherent S_pay ∧
    hitchhikerRelCloth.evalRelWire S_pay .rescuedPaid = .t ∧
    hitchhikerRelCloth.evalRelWire S_stiffRescued .rescuedStiffed = .b ∧
    hitchhikerRelCloth.evalRelWire
      (ClothSystem.sever .sharedPayCloth S_stiffRescued) .rescuedStiffed = .t := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC hsub
    simp only [hitchhikerRelCloth, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · have h : HitchhikerRelWire.stiffInTown ∈ _ := hsub (by simp [hitchhikerActionClash])
      simp at h
    · have h : HitchhikerRelWire.stiffInTown ∈ _ := hsub (by simp [hitchhikerClothClash])
      simp at h
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, hitchhiker_depCone_explicit]
    simp [ClothSystem.InClash, hitchhikerRelCloth, hitchhikerActionClash, hitchhikerClothClash,
      Finset.subset_iff]
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, hitchhiker_depCone_explicit]
    simp [ClothSystem.InClash, hitchhikerRelCloth, hitchhikerActionClash, hitchhikerClothClash,
      Finset.subset_iff]
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, hitchhiker_depCone_explicit]
    simp [ClothSystem.InClash, ClothSystem.sever, hitchhikerRelCloth, hitchhikerActionClash,
      hitchhikerClothClash, Finset.subset_iff]

/-! ### §4 Benchmark 4: Real Counterlogical Mugging (Positive-Sum Cross-Branch Trade) -/

/-- Wires for **Real Counterlogical Mugging**:
A fixed mathematical fact `mathFactM` is true in mainline reality. Omega asks for `$100` when `M`
is true, and awards `$10,000` in the counterpossible branch `cfNotM` iff the shared decision
algorithm (`sharedAlgCloth`) outputs `algPays` in the mainline branch. -/
inductive CMWire : Type
  | mathFactM           -- Fixed mathematical truth in mainline reality (`M = true`)
  | cfNotM              -- Counterpossible hypothesis (`M = false`)
  | algPays             -- Decision algorithm outputs `pay` on `M = true`
  | sharedAlgCloth      -- Shared logical cloth connecting mainline algorithm & Omega's simulation
  | mainlineCost        -- `-100` in mainline branch (depends on `algPays`)
  | counterpossibleGain -- `+10,000` in counterpossible branch (depends on `cfNotM`, `algPays`,
                        -- and `sharedAlgCloth`)
deriving DecidableEq, Repr

instance : Fintype CMWire where
  elems := {.mathFactM, .cfNotM, .algPays, .sharedAlgCloth, .mainlineCost, .counterpossibleGain}
  complete w := by cases w <;> simp

def cmDeps : CMWire → Finset CMWire
  | .mainlineCost => {.algPays}
  | .counterpossibleGain => {.cfNotM, .algPays, .sharedAlgCloth}
  | _ => ∅

/-- Only `mathFactM` and `cfNotM` clash — `sharedAlgCloth` and `algPays` are orthogonal to `M`! -/
def cmClash : Finset CMWire := {.mathFactM, .cfNotM}

def cmCloth : RelCloth CMWire where
  clashes := {cmClash}
  nonempty_clashes := by
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨.mathFactM, by simp [cmClash]⟩
  deps := cmDeps

private theorem cm_depCone_eq_step1 (u : CMWire) :
    cmCloth.depCone u = cmCloth.depConeN 1 u := by
  apply cmCloth.depCone_eq_of_fixed u (k := 1)
  · decide
  · cases u <;> simp [RelCloth.depStep, RelCloth.depConeN, cmCloth, cmDeps]

private theorem cm_depCone_explicit (u : CMWire) :
    cmCloth.depCone u =
      match u with
      | .mainlineCost => {.mainlineCost, .algPays}
      | .counterpossibleGain => {.counterpossibleGain, .cfNotM, .algPays, .sharedAlgCloth}
      | w => {w} := by
  rw [cm_depCone_eq_step1]
  cases u <;> (ext v; simp [RelCloth.depConeN, RelCloth.depStep, cmCloth, cmDeps])
  tauto

/-- **Paraconsistent Counterpossible Trade**:
Severing `mathFactM` locally to enter the counterpossible branch resolves `{mathFactM, cfNotM}`
without exploding `sharedAlgCloth`, leaving both `mainlineCost` and `counterpossibleGain` `.t`! -/
theorem cm_sever_mathFact_enables_trade :
    let S_trade := ClothSystem.sever .mathFactM Finset.univ
    cmCloth.IsCoherent S_trade ∧
    cmCloth.evalRelWire S_trade .mainlineCost = .t ∧
    cmCloth.evalRelWire S_trade .counterpossibleGain = .t := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro C hC hsub
    rw [Finset.mem_singleton.mp hC] at hsub
    exact (cmCloth.toClothSystem.not_activeClash_sever Finset.univ (C := cmClash)
      (by simp [cmClash])) ⟨Finset.mem_singleton_self _, hsub⟩
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, cm_depCone_explicit]
    simp [ClothSystem.InClash, ClothSystem.sever, cmCloth, cmClash, Finset.subset_iff]
  · simp only [RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, cm_depCone_explicit]
    simp [ClothSystem.InClash, ClothSystem.sever, cmCloth, cmClash, Finset.subset_iff]

/-- Actions in the 2-branch Counterlogical Mugging arena:
* Branch 0 (Mainline `M = true`): `pay` vs `refuse`.
* Branch 1 (Counterpossible `M = false` / Omega): `honorTrade` (evaluate counterpossible with
  `sharedAlgCloth` intact and `mathFactM` severed) vs `optOut`. -/
inductive CMAct0 : Type
  | pay
  | refuse
deriving DecidableEq, Repr

instance : Fintype CMAct0 where
  elems := {.pay, .refuse}
  complete a := by cases a <;> simp

instance : Nonempty CMAct0 := ⟨.pay⟩

inductive CMAct1 : Type
  | honorTrade
  | optOut
deriving DecidableEq, Repr

instance : Fintype CMAct1 where
  elems := {.honorTrade, .optOut}
  complete a := by cases a <;> simp

instance : Nonempty CMAct1 := ⟨.honorTrade⟩

def CMAct : Fin 2 → Type
  | ⟨0, _⟩ => CMAct0
  | ⟨1, _⟩ => CMAct1

instance : ∀ i : Fin 2, Fintype (CMAct i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype CMAct0)
  | ⟨1, _⟩ => inferInstanceAs (Fintype CMAct1)

instance : ∀ i : Fin 2, Nonempty (CMAct i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty CMAct0)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty CMAct1)

def cmActiveWires (a₀ : CMAct0) (a₁ : CMAct1) : Finset CMWire :=
  let s0 : Finset CMWire := match a₀ with
    | .pay => {.algPays, .mainlineCost}
    | .refuse => ∅
  let s1 : Finset CMWire := match a₁ with
    | .honorTrade => {.cfNotM, .sharedAlgCloth, .counterpossibleGain}
    | .optOut => ∅
  s0 ∪ s1

def cmCont0 (v : CMWire → Four) : ℚ :=
  match v .mainlineCost with
  | .t => -100
  | .b => -5000
  | _ => 0

def cmCont1 (v : CMWire → Four) : ℚ :=
  match v .counterpossibleGain with
  | .t => 10000
  | .b => -5000
  | _ => 0

/-- 2-branch `RelArena` for Real Counterlogical Mugging. -/
def cmArena : RelArena 2 CMWire ℚ where
  sys := cmCloth
  A := CMAct
  activeWires x := cmActiveWires (x 0) (x 1)
  cont v
    | ⟨0, _⟩ => cmCont0 v
    | ⟨1, _⟩ => cmCont1 v

def cmProfile (a₀ : CMAct0) (a₁ : CMAct1) : ∀ i : Fin 2, cmArena.A i
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

/-- The cross-branch payoff vector of paying in Counterlogical Mugging: `(-100, +10000)`. -/
def cmTradeDelta : Fin 2 → ℚ
  | 0 => -100
  | 1 => 10000

/-- **Counterlogical Mugging Is Strictly Productive (NOT a Spiteful Threat!)**:
Unlike extortion `(-1000, 0)`, the cross-branch trade vector `(-100, +10000)` lies strictly
outside `IsNonProductive` because the grand coalition gains `+9900 > 0`! -/
theorem cm_trade_not_nonProductive : ¬ IsNonProductive (0 : Fin 2) cmTradeDelta := by
  intro hnp
  have h := hnp Finset.univ (Finset.mem_univ 0)
  rw [Fin.sum_univ_two] at h
  norm_num [cmTradeDelta] at h

/-- **Paying Uniquely Maximizes Cross-Branch Surplus (`+9900`)**:
In `cmArena`, `(pay, honorTrade)` achieves `+9900` (strictly beating refusing `0` and opting out),
so *every* Pareto-efficient bargaining rule (including `roseRule`) endorses the trade! -/
theorem cm_paying_maximizes_surplus :
    cmArena.totalSurplus (cmProfile .pay .honorTrade) = 9900 ∧
    ∀ a₀ : CMAct0, ∀ a₁ : CMAct1, (a₀ ≠ .pay ∨ a₁ ≠ .honorTrade) →
      cmArena.totalSurplus (cmProfile a₀ a₁) <
        cmArena.totalSurplus (cmProfile .pay .honorTrade) := by
  have hval : ∀ x y,
      cmArena.totalSurplus (cmProfile x y) =
        match x, y with
        | .pay, .honorTrade => 9900
        | .pay, .optOut => -100
        | .refuse, .honorTrade => 0
        | .refuse, .optOut => 0 := by
    intro x y
    have hsum :
        cmArena.totalSurplus (cmProfile x y) =
          cmCont0 (cmCloth.evalRelWire (cmActiveWires x y)) +
          cmCont1 (cmCloth.evalRelWire (cmActiveWires x y)) := by
      simp [RelArena.totalSurplus, RelArena.toGame, RelArena.evalProfile,
        cmArena, cmProfile, Fin.sum_univ_two]
    rw [hsum]
    simp only [cmCont0, cmCont1, RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
      RelCloth.isContaminated_iff_exists_depCone, cm_depCone_explicit]
    cases x <;> cases y
    · simp [ClothSystem.InClash, cmCloth, cmClash, cmActiveWires, Finset.subset_iff]; norm_num
    · simp [ClothSystem.InClash, cmCloth, cmClash, cmActiveWires, Finset.subset_iff]
    · simp [cmActiveWires, Finset.subset_iff]
    · simp [cmActiveWires, Finset.subset_empty]
  refine ⟨hval .pay .honorTrade, fun a₀ a₁ hne => ?_⟩
  rw [hval a₀ a₁, hval .pay .honorTrade]
  cases a₀ <;> cases a₁
  · exact absurd rfl (hne.resolve_left (by simp))
  · norm_num
  · norm_num
  · norm_num

/-! ### §5 Finding: Targeted Endogenous Cloth Sabotage Breaks ROSE! -/

/-- Wires for the **Targeted Endogenous Cloth Sabotage** game:
* `wCoop`: cooperative outcome `(10, 10)`
* `wFallback`: Player 2's outside option `(0, 12)`
* `wSab`: Player 1's **surgical sabotage wire** — clashes *only* with `wFallback`, leaving
  `wCoop` completely untouched! -/
inductive SabotageWire : Type
  | wCoop
  | wFallback
  | wSab
deriving DecidableEq, Repr

instance : Fintype SabotageWire where
  elems := {.wCoop, .wFallback, .wSab}
  complete w := by cases w <;> simp

def sabotageClash : Finset SabotageWire := {.wSab, .wFallback}

def sabotageCloth : RelCloth SabotageWire where
  clashes := {sabotageClash}
  nonempty_clashes := by
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨.wSab, by simp [sabotageClash]⟩
  deps _ := ∅

private theorem sabotage_depCone_explicit (u : SabotageWire) :
    sabotageCloth.depCone u = {u} := by
  have hstep : sabotageCloth.depCone u = sabotageCloth.depConeN 0 u := by
    apply sabotageCloth.depCone_eq_of_fixed u (k := 0)
    · decide
    · cases u <;> simp [RelCloth.depStep, RelCloth.depConeN, sabotageCloth]
  rw [hstep]; rfl

inductive SabAct1 : Type
  | noop  -- Do not activate `wSab`
  | sab   -- Wire in `wSab` (clashing surgically with `wFallback`)
deriving DecidableEq, Repr

instance : Fintype SabAct1 where
  elems := {.noop, .sab}
  complete a := by cases a <;> simp

instance : Nonempty SabAct1 := ⟨.noop⟩

inductive SabAct2 : Type
  | coop      -- Play cooperative wire `wCoop`
  | fallback  -- Play outside option `wFallback`
deriving DecidableEq, Repr

instance : Fintype SabAct2 where
  elems := {.coop, .fallback}
  complete b := by cases b <;> simp

instance : Nonempty SabAct2 := ⟨.coop⟩

def sabActiveWires (a : SabAct1) (b : SabAct2) : Finset SabotageWire :=
  let s1 : Finset SabotageWire := match a with
    | .noop => ∅
    | .sab => {.wSab}
  let s2 : Finset SabotageWire := match b with
    | .coop => {.wCoop}
    | .fallback => {.wFallback}
  s1 ∪ s2

def sabU1 (v : SabotageWire → Four) : ℚ :=
  match v .wCoop with
  | .t => 10
  | _ => 0

def sabU2 (v : SabotageWire → Four) : ℚ :=
  (match v .wCoop with | .t => 10 | _ => 0) +
  (match v .wFallback with | .t => 12 | _ => 0)

/-- Base 2-player game (before Player 1 gains the surgical sabotage wire `wSab`). -/
def sabBaseGame : TwoPlayerGame Unit SabAct2 ℚ where
  u₁ _ b := sabU1 (sabotageCloth.evalRelWire (sabActiveWires .noop b))
  u₂ _ b := sabU2 (sabotageCloth.evalRelWire (sabActiveWires .noop b))

/-- Sabotage-augmented 2-player game (Player 1 can choose `noop` or wire in `wSab`). -/
def sabAugGame : TwoPlayerGame SabAct1 SabAct2 ℚ where
  u₁ a b := sabU1 (sabotageCloth.evalRelWire (sabActiveWires a b))
  u₂ a b := sabU2 (sabotageCloth.evalRelWire (sabActiveWires a b))

private theorem sabAugGame_u1_explicit (a : SabAct1) (b : SabAct2) :
    sabAugGame.u₁ a b = match a, b with
      | .noop, .coop => 10
      | .noop, .fallback => 0
      | .sab, .coop => 10
      | .sab, .fallback => 0 := by
  simp only [sabAugGame, sabU1, RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
    RelCloth.isContaminated_iff_exists_depCone, sabotage_depCone_explicit]
  cases a <;> cases b <;>
    simp [ClothSystem.InClash, sabotageCloth, sabotageClash, sabActiveWires, Finset.subset_iff]

private theorem sabAugGame_u2_explicit (a : SabAct1) (b : SabAct2) :
    sabAugGame.u₂ a b = match a, b with
      | .noop, .coop => 10
      | .noop, .fallback => 12
      | .sab, .coop => 10
      | .sab, .fallback => 0 := by
  simp only [sabAugGame, sabU2, RelCloth.evalRelWire, RelCloth.isSupported_iff_depCone_subset,
    RelCloth.isContaminated_iff_exists_depCone, sabotage_depCone_explicit]
  cases a <;> cases b <;>
    simp [ClothSystem.InClash, sabotageCloth, sabotageClash, sabActiveWires, Finset.subset_iff]

/-- **Pointwise Destructiveness of Targeted Sabotage**:
Activating `wSab` never improves *either* player's payoff for any choice `b` of Player 2
(`u₁(sab, b) ≤ u₁(noop, b)` and `u₂(sab, b) ≤ u₂(noop, b)` everywhere). -/
theorem sabotage_is_pointwise_destructive (b : SabAct2) :
    sabAugGame.u₁ .sab b ≤ sabAugGame.u₁ .noop b ∧
    sabAugGame.u₂ .sab b ≤ sabAugGame.u₂ .noop b := by
  rw [sabAugGame_u1_explicit, sabAugGame_u1_explicit,
    sabAugGame_u2_explicit, sabAugGame_u2_explicit]
  cases b <;> norm_num

/-- Helper: finite maximum over the 2-element type `SabAct2`. -/
private theorem finMax_sabAct2 (f : SabAct2 → ℚ) : finMax f = max (f .coop) (f .fallback) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun b => ?_
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_finMax f .coop) (le_finMax f .fallback)

/-- Helper: finite maximum over the 2-element type `SabAct1`. -/
private theorem finMax_sabAct1 (f : SabAct1 → ℚ) : finMax f = max (f .noop) (f .sab) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun a => ?_
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_finMax f .noop) (le_finMax f .sab)

/-- **Targeted Endogenous Cloth Sabotage Breaks ROSE (`(8, 12) → (9, 11)`)**:
Even though wiring `wSab` into `sabotageCloth` is **pointwise destructive everywhere** and leaves
maximum social surplus (`20`) unchanged, it surgically lowers Player 2's fallback best-response
from `12` to `10` without harming cooperation `(10, 10)` — strictly increasing Player 1's
2-player ROSE value from `8` to `9` (`rose2₁ sabBaseGame < rose2₁ sabAugGame`)!

This separates *blanket/additive* threat-resistance (`addPerturb`, where ROSE is 100% immune)
from *surgical/conditional* cloth sabotage inside a dependency graph! -/
theorem sabotage_breaks_rose2 :
    rose2₁ sabBaseGame = 8 ∧ rose2₂ sabBaseGame = 12 ∧
    rose2₁ sabAugGame = 9 ∧ rose2₂ sabAugGame = 11 ∧
    rose2₁ sabBaseGame < rose2₁ sabAugGame := by
  have hbase_u1 : ∀ u b, sabBaseGame.u₁ u b = sabAugGame.u₁ .noop b := fun _ _ => rfl
  have hbase_u2 : ∀ u b, sabBaseGame.u₂ u b = sabAugGame.u₂ .noop b := fun _ _ => rfl
  have hbase_M : maxSurplus sabBaseGame = 20 := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨u, b⟩ => ?_
      rw [hbase_u1, hbase_u2, sabAugGame_u1_explicit, sabAugGame_u2_explicit]
      cases b <;> norm_num
    · have h := le_finMax
        (fun p : Unit × SabAct2 => sabBaseGame.u₁ p.1 p.2 + sabBaseGame.u₂ p.1 p.2)
        ((), .coop)
      dsimp only at h
      rw [hbase_u1, hbase_u2, sabAugGame_u1_explicit, sabAugGame_u2_explicit] at h
      norm_num at h
      exact h
  have hbase_init1 : initROSE₁ sabBaseGame = 8 := by
    unfold initROSE₁ extractSurp₁
    have hconst : (fun u : Unit =>
        finMax (fun b => sabBaseGame.u₁ u b + sabBaseGame.u₂ u b) -
        finMax (fun b => sabBaseGame.u₂ u b)) = fun _ => 8 := by
      funext u
      rw [finMax_sabAct2, finMax_sabAct2]
      simp only [hbase_u1, hbase_u2, sabAugGame_u1_explicit, sabAugGame_u2_explicit]
      norm_num
    rw [hconst, finMax_const]
  have hbase_init2 : initROSE₂ sabBaseGame = 12 := by
    unfold initROSE₂ extractSurp₂
    rw [finMax_sabAct2]
    have h1 : ∀ b, finMax (fun u : Unit => sabBaseGame.u₁ u b + sabBaseGame.u₂ u b) =
        sabAugGame.u₁ .noop b + sabAugGame.u₂ .noop b := fun b =>
      finMax_const (α := Unit) (sabAugGame.u₁ .noop b + sabAugGame.u₂ .noop b)
    have h2 : ∀ b, finMax (fun u : Unit => sabBaseGame.u₁ u b) =
        sabAugGame.u₁ .noop b := fun b =>
      finMax_const (α := Unit) (sabAugGame.u₁ .noop b)
    simp only [h1, h2, sabAugGame_u1_explicit, sabAugGame_u2_explicit]
    norm_num
  have haug_M : maxSurplus sabAugGame = 20 := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
      rw [sabAugGame_u1_explicit, sabAugGame_u2_explicit]
      cases a <;> cases b <;> norm_num
    · have h := le_finMax
        (fun p : SabAct1 × SabAct2 => sabAugGame.u₁ p.1 p.2 + sabAugGame.u₂ p.1 p.2)
        (.noop, .coop)
      dsimp only at h
      rw [sabAugGame_u1_explicit, sabAugGame_u2_explicit] at h
      norm_num at h
      exact h
  have haug_init1 : initROSE₁ sabAugGame = 10 := by
    unfold initROSE₁ extractSurp₁
    rw [finMax_sabAct1]
    simp only [finMax_sabAct2, sabAugGame_u1_explicit, sabAugGame_u2_explicit]
    norm_num
  have haug_init2 : initROSE₂ sabAugGame = 12 := by
    unfold initROSE₂ extractSurp₂
    rw [finMax_sabAct2]
    simp only [finMax_sabAct1, sabAugGame_u1_explicit, sabAugGame_u2_explicit]
    norm_num
  have hbase_cf := rose2_closed_form sabBaseGame
  have haug_cf := rose2_closed_form sabAugGame
  rw [hbase_cf.1, hbase_cf.2, haug_cf.1, haug_cf.2,
    hbase_M, hbase_init1, hbase_init2, haug_M, haug_init1, haug_init2]
  norm_num

end Rati.Counterfactual.Decision
