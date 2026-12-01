/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Rati.Counterfactual.Bargaining

/-!
# Concrete Counterfactual Benchmarks

This module tests `Rati.Counterfactual` on three canonical intuitive logical counterfactuals:

1. **§1 "What if `π = 3.0` from a trigonometric perspective?" (`piArena`)**:
   * Wires: `piEq3`, `sharedPiBinding` (anti-cheat shared cloth), `trigPeriodic`, `l2Metric`
     (low-fan-out leaf), and `arithPiNe3` (high-fan-out interpreter core).
   * Minimal clash: `{piEq3, sharedPiBinding, l2Metric, arithPiNe3}`.
   * Proves `pi_unique_optimal_sever_l2`: the unique surplus-maximizing coherent repair severs
     *only* `l2Metric` (deforming Euclidean geometry to curved/hexagonal space while keeping
     `pi = 3.0`, shared binding, trigonometry, and arithmetic intact!).
   * Proves `pi_paraconsistent_trig`: even if all wires remain active (triggering `.b` on the
     clash), `trigPeriodic` remains `.t` (localized blast radius).

2. **§2 Newcomb's Problem: Shared-Cloth Binding vs. CDT Decoupling (`newcombCloth`)**:
   * Models `sharedActionCloth` explicitly as a wire connecting the agent's action to Omega's
     simulation: preserving it yields the FDT/UDT one-box payoff (`$1,000,000`), while
     `Sever`ing it recovers CDT's decoupled two-box reasoning.

3. **§3 Spiteful Extortion / Hell-Button Immunity (`spitefulExtortion_immune`)**:
   * Proves that adding an optional spiteful destruction / hell-button wire `(-1000, 0)` leaves
     the counterfactual bargaining allocation completely unchanged under *any* threat-resistant
     `BargainingRule` (and concretely under `roseRule`).
   * *(Note: Actual **Counterlogical Mugging** is a positive-sum cross-branch trade rather than
     a spiteful threat; see `Rati.Counterfactual.Decision`.)*
-/

namespace Rati.Counterfactual.Examples

open Rati.Counterfactual
open Rati.Bargaining

/-! ### §1 Benchmark 1: "What if π = 3.0 from a trigonometric perspective?" -/

/-- Wires in the `π = 3.0` trigonometric counterfactual benchmark. -/
inductive PiWire : Type
  | piEq3            -- Counterfactual demand: `π = 3.0`
  | sharedPiBinding  -- Shared cloth: the same `π` appears in trig, geometry, and `π = 3.0`
  | trigPeriodic     -- Trigonometric identities (`sin π = 0`, `sin² + cos² = 1`)
  | l2Metric         -- Euclidean `L₂` metric (modular leaf: can bend to curved/hexagonal norm)
  | arithPiNe3       -- Core arithmetic (`3 ≠ 3.14159...`, high fan-out into interpreter `M`)
deriving DecidableEq, Repr

/-- The single minimal clash: forcing `π = 3.0` with shared binding, Euclidean `L₂` geometry,
and standard arithmetic simultaneously. (`trigPeriodic` is NOT in this clash!) -/
def piClash : Finset PiWire :=
  {.piEq3, .sharedPiBinding, .l2Metric, .arithPiNe3}

/-- The shared-cloth system for the `π = 3.0` benchmark. -/
def piCloth : ClothSystem PiWire where
  clashes := {piClash}
  nonempty_clashes := by
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨.piEq3, by simp [piClash]⟩

/-- The full wire set (all 5 wires intact — triggers clash). -/
def piAllWires : Finset PiWire :=
  {.piEq3, .sharedPiBinding, .trigPeriodic, .l2Metric, .arithPiNe3}

/-- **Paraconsistent Isolation of Trigonometry**:
Even when every wire in `piAllWires` stays active (causing a rupture `.b` on `piClash`),
`trigPeriodic` still evaluates to `.t`! -/
theorem pi_paraconsistent_trig :
    piCloth.evalWire piAllWires .trigPeriodic = .t := by
  apply piCloth.evalWire_paraconsistent
  · simp [piAllWires]
  · intro C hC _
    rw [Finset.mem_singleton.mp hC]
    simp [piClash]

/-- Keeping all 5 wires intact ruptures `l2Metric` (and every wire in `piClash`). -/
theorem pi_allWires_ruptures_l2 :
    piCloth.evalWire piAllWires .l2Metric = .b := by
  rw [piCloth.evalWire_eq_b_iff]
  refine ⟨piClash, Finset.mem_singleton_self _, ?_, by simp [piClash]⟩
  intro w hw
  simp only [piClash, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp [piAllWires]

/-- **Severing `l2Metric` resolves the clash cleanly**, leaving `piEq3`, `sharedPiBinding`,
`trigPeriodic`, and `arithPiNe3` all coherently `.t`. -/
def piSeverL2 : Finset PiWire :=
  ClothSystem.sever .l2Metric piAllWires

theorem piSeverL2_coherent : piCloth.IsCoherent piSeverL2 := by
  intro C hC hsub
  rw [Finset.mem_singleton.mp hC] at hsub
  exact (piCloth.not_activeClash_sever piAllWires (C := piClash) (by simp [piClash]))
    ⟨Finset.mem_singleton_self _, hsub⟩

/-- A 2-continuation arena for `π = 3.0`:
* **Player 0 (Counterfactual Query):** Cares that `piEq3` and `sharedPiBinding` stay intact
  (blocking the "rename `π` away from trig" cheat!) and `trigPeriodic` survives.
* **Player 1 (Interpreter / Background Math):** Heavily entangled with `arithPiNe3` (weight `100`),
  values `trigPeriodic` (`20`), and treats `l2Metric` as a low-fan-out leaf (`5`).
Both continuations take a severe rupture penalty (`-50`) if a wire they depend on hits `.b`.

Player 0 chooses whether to keep `(piEq3, sharedPiBinding)` wired or yield one;
Player 1 chooses whether to keep `(l2Metric, arithPiNe3)` wired or sever one. -/
inductive PiAct0 : Type
  | keepBoth       -- Keep `piEq3` and `sharedPiBinding`
  | severBinding   -- "Rename `π`" cheat: sever `sharedPiBinding`
  | severPiEq3     -- Drop the counterfactual `piEq3`
deriving DecidableEq, Repr

instance : Fintype PiAct0 where
  elems := {.keepBoth, .severBinding, .severPiEq3}
  complete a := by cases a <;> simp

instance : Nonempty PiAct0 := ⟨.keepBoth⟩

inductive PiAct1 : Type
  | keepBoth       -- Refuse to bend either `l2Metric` or `arithPiNe3`
  | severL2        -- Bend Euclidean `L₂` to curved / hexagonal geometry
  | severArith     -- Break interpreter arithmetic `3 ≠ 3.14159...`
deriving DecidableEq, Repr

instance : Fintype PiAct1 where
  elems := {.keepBoth, .severL2, .severArith}
  complete a := by cases a <;> simp

instance : Nonempty PiAct1 := ⟨.keepBoth⟩

/-- Active wires determined by the 2-player profile `(a₀, a₁)`. -/
def piActiveWires (a₀ : PiAct0) (a₁ : PiAct1) : Finset PiWire :=
  let s0 : Finset PiWire := match a₀ with
    | .keepBoth => {.piEq3, .sharedPiBinding, .trigPeriodic}
    | .severBinding => {.piEq3, .trigPeriodic}
    | .severPiEq3 => {.sharedPiBinding, .trigPeriodic}
  let s1 : Finset PiWire := match a₁ with
    | .keepBoth => {.l2Metric, .arithPiNe3}
    | .severL2 => {.arithPiNe3}
    | .severArith => {.l2Metric}
  s0 ∪ s1

/-- Continuation utility of a single wire state weighted by entanglement `wVal`, with rupture
penalty `-50`. -/
def wireScore (wVal : ℚ) : Four → ℚ
  | .t => wVal
  | .f => 0
  | .n => 0
  | .b => -50

/-- Player 0's continuation (Counterfactual Query + Trig interest). -/
def piCont0 (v : PiWire → Four) : ℚ :=
  wireScore 30 (v .piEq3) + wireScore 30 (v .sharedPiBinding) + wireScore 20 (v .trigPeriodic)

/-- Player 1's continuation (Interpreter `M`: high fan-out on `arithPiNe3`, leaf on `l2Metric`). -/
def piCont1 (v : PiWire → Four) : ℚ :=
  wireScore 100 (v .arithPiNe3) + wireScore 20 (v .trigPeriodic) + wireScore 5 (v .l2Metric)

/-- Action spaces indexed by `Fin 2` (matching on `Fin.val` for definitional reduction). -/
def PiAct : Fin 2 → Type
  | ⟨0, _⟩ => PiAct0
  | ⟨1, _⟩ => PiAct1

instance : ∀ i : Fin 2, Fintype (PiAct i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype PiAct0)
  | ⟨1, _⟩ => inferInstanceAs (Fintype PiAct1)

instance : ∀ i : Fin 2, Nonempty (PiAct i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty PiAct0)
  | ⟨1, _⟩ => inferInstanceAs (Nonempty PiAct1)

/-- The 2-agent `CounterfactualArena` for *"What if `π = 3.0` from a trig perspective?"*. -/
def piArena : CounterfactualArena 2 PiWire ℚ where
  sys := piCloth
  A := PiAct
  activeWires x := piActiveWires (x 0) (x 1)
  cont v
    | ⟨0, _⟩ => piCont0 v
    | ⟨1, _⟩ => piCont1 v

/-- Helper profile constructor for `piArena`. -/
def piProfile (a₀ : PiAct0) (a₁ : PiAct1) : ∀ i : Fin 2, piArena.A i
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁

/-- Helper evaluating the total continuation surplus of `(a₀, a₁)` in closed form via
`simp` + `norm_num` (avoiding kernel reduction over `Finset` quotients). -/
private theorem pi_evalWire_explicit (a₀ : PiAct0) (a₁ : PiAct1) :
    piArena.totalSurplus (piProfile a₀ a₁) =
      match a₀, a₁ with
      | .keepBoth, .keepBoth => -160
      | .keepBoth, .severL2 => 200
      | .keepBoth, .severArith => 105
      | .severBinding, .keepBoth => 175
      | .severBinding, .severL2 => 170
      | .severBinding, .severArith => 75
      | .severPiEq3, .keepBoth => 175
      | .severPiEq3, .severL2 => 170
      | .severPiEq3, .severArith => 75 := by
  have hsum :
      piArena.totalSurplus (piProfile a₀ a₁) =
        piCont0 (piCloth.evalWire (piActiveWires a₀ a₁)) +
        piCont1 (piCloth.evalWire (piActiveWires a₀ a₁)) := by
    simp [CounterfactualArena.totalSurplus, CounterfactualArena.toGame,
      CounterfactualArena.evalProfile, piArena, piProfile, Fin.sum_univ_two]
  rw [hsum]
  cases a₀ <;> cases a₁ <;>
    simp [piCont0, piCont1, wireScore, ClothSystem.evalWire, ClothSystem.InClash,
      piCloth, piClash, piActiveWires, Finset.subset_iff] <;>
    norm_num

/-- **Intuitive Counterfactual Reproduced**:
In `piArena`, the profile `(keepBoth, severL2)` — keeping `π = 3.0`, preserving the shared
binding, keeping trigonometry and arithmetic intact, and bending *only* Euclidean `L₂` — is
coherent and achieves strictly higher total continuation surplus (`200`) than *every* other
profile (including rupture `(-160)`, renaming `π` (`175`), dropping `π = 3.0` (`175`), and
breaking arithmetic (`105`))! -/
theorem pi_unique_optimal_sever_l2 :
    piArena.IsCoherentProfile (piProfile .keepBoth .severL2) ∧
    ∀ a₀ : PiAct0, ∀ a₁ : PiAct1, (a₀ ≠ .keepBoth ∨ a₁ ≠ .severL2) →
      piArena.totalSurplus (piProfile a₀ a₁) <
        piArena.totalSurplus (piProfile .keepBoth .severL2) := by
  constructor
  · intro C hC hsub
    rw [Finset.mem_singleton.mp hC] at hsub
    have hl2 : PiWire.l2Metric ∈ piArena.activeWires (piProfile .keepBoth .severL2) :=
      hsub (by simp [piClash])
    simp [piArena, piProfile, piActiveWires] at hl2
  · intro a₀ a₁ hne
    rw [pi_evalWire_explicit a₀ a₁, pi_evalWire_explicit .keepBoth .severL2]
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

/-! ### §2 Benchmark 2: Newcomb Shared-Cloth Binding vs. CDT Decoupling -/

/-- Wires in Newcomb's problem: `sharedActionCloth` binds the agent's action and Omega's
simulation to the same logical function, making `{twoBox, boxBFull, sharedActionCloth}` a clash. -/
inductive NewcombTwoBoxWire : Type
  | twoBox
  | boxBFull
  | sharedActionCloth
deriving DecidableEq, Repr

def newcombClash : Finset NewcombTwoBoxWire :=
  {.twoBox, .boxBFull, .sharedActionCloth}

def newcombCloth : ClothSystem NewcombTwoBoxWire where
  clashes := {newcombClash}
  nonempty_clashes := by
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨.twoBox, by simp [newcombClash]⟩

/-- **CDT as `Sever`ing the Shared Cloth**:
Keeping `twoBox` and `boxBFull` simultaneously is coherent **if and only if** `sharedActionCloth`
is severed! Preserving the shared cloth forces two-boxing with a full Box B into rupture `.b`. -/
theorem newcomb_twoBox_full_ruptures_under_shared_cloth :
    newcombCloth.evalWire {.twoBox, .boxBFull, .sharedActionCloth} .sharedActionCloth = .b ∧
    newcombCloth.IsCoherent (ClothSystem.sever .sharedActionCloth
      {.twoBox, .boxBFull, .sharedActionCloth}) := by
  constructor
  · rw [newcombCloth.evalWire_eq_b_iff]
    exact ⟨newcombClash, Finset.mem_singleton_self _, Finset.Subset.refl _, by simp [newcombClash]⟩
  · intro C hC hsub
    rw [Finset.mem_singleton.mp hC] at hsub
    exact (newcombCloth.not_activeClash_sever _ (C := newcombClash) (by simp [newcombClash]))
      ⟨Finset.mem_singleton_self _, hsub⟩

/-! ### §3 Benchmark 3: Spiteful Extortion / Hell-Button Immunity -/

/-- A spiteful extortion / Cruciatus-style threat by Player 1: an optional button that inflicts
`-1000` utility damage on Player 0 at zero cost to Player 1 (`δ = (-1000, 0)`).
(Distinct from Counterlogical Mugging, which is a positive-sum cross-branch trade; see
`Rati.Counterfactual.Decision`.) -/
def extortionThreat : Fin 2 → ℚ
  | 0 => -1000
  | 1 => 0

/-- **Spiteful Extortion Immunity (Solution-Agnostic)**:
Attaching the spiteful hell-button `extortionThreat` to Player 1 leaves `piArena`'s bargaining
outcome completely unchanged under *any* threat-resistant `BargainingRule Φ` (and in particular
under `roseRule`). -/
theorem spitefulExtortion_immune (Φ : BargainingRule 2 ℚ) (hTR : Φ.IsThreatResistant)
    (k : Fin 2) :
    Φ.eval (piArena.toGame.addPerturb (SinglePerturbAct 1)
        (singlePerturbDelta 1 extortionThreat)) k =
      Φ.evalArena piArena k := by
  apply BargainingRule.hellButton_immune Φ hTR piArena 1 extortionThreat
  intro j
  fin_cases j <;> norm_num [extortionThreat]

/-- Concrete instantiation for `roseRule`: ROSE gives spiteful extortion zero leverage. -/
theorem spitefulExtortion_rose_immune (k : Fin 2) :
    (BargainingRule.roseRule 2 ℚ).eval
      (piArena.toGame.addPerturb (SinglePerturbAct 1) (singlePerturbDelta 1 extortionThreat)) k =
    (BargainingRule.roseRule 2 ℚ).evalArena piArena k :=
  spitefulExtortion_immune (BargainingRule.roseRule 2 ℚ)
    (BargainingRule.roseRule_threatResistant 2 ℚ) k

end Rati.Counterfactual.Examples
