/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.Cloth
import Rati.Bargaining.NonProductive

/-!
# Counterfactual Bargaining Arenas (Solution-Agnostic)

This module connects `ClothSystem W` to `n` external continuations / embedded agents and defines a
**solution-agnostic** bargaining interface (`BargainingRule`) so logical counterfactuals can be
studied independently of any single bargaining value (with `Rati.Bargaining.roseVal` plugged in as
one concrete threat-resistant instance).

## Main definitions & results

1. **`CounterfactualArena n W R`**: Combines a `ClothSystem W`, finite action spaces `A i`
   determining which wires remain active vs. severed (`activeWires`), and external continuation
   utilities `cont : (W → Four) → Fin n → R`. Compiles directly to `Rati.Bargaining.NPlayerGame`.
2. **`BargainingRule n R`**: Abstract bargaining solution with modular axioms:
   * `IsParetoEfficient`: total allocated payoff equals `maxTotalSurplus`.
   * `IsThreatResistant`: invariant under adding any `IsNonProductive` single-player side-action
     (spiteful destruction / hell-button immunity).
   * `roseRule`: Concrete instantiation via `Rati.Bargaining.roseVal`.
3. **General Counterfactual Theorems (solution-agnostic)**:
   * `coherent_of_maxSurplus_fruitful`: Whenever some coherent repair strictly outperforms every
     ruptured profile in total continuation surplus, any surplus-maximizing profile is coherent.
   * `rupture_of_valueImpasse`: Whenever every coherent profile is strictly worse than some
     ruptured profile, total-surplus maximization honestly selects rupture ("forced by values").
   * `hellButton_immune`: Under any threat-resistant rule `Φ`, adding a spiteful/non-productive
     hell-button action to player `i₀` leaves every player's counterfactual bargaining value
     strictly unchanged.
-/

namespace Rati.Counterfactual

open Rati.Math
open Rati.Bargaining

/-! ### §1 Counterfactual Arenas & Compilation to `NPlayerGame` -/

/-- An `n`-agent **counterfactual bargaining arena** over a shared-cloth system `W`:
each agent `i : Fin n` chooses an action in `A i`; the joint profile determines the active
wire set `activeWires x : Finset W`, which is evaluated paraconsistently into `W → Four` and
fed to the `n` external continuations `cont`. -/
structure CounterfactualArena.{uW, uR, uA} (n : ℕ) (W : Type uW) [DecidableEq W] (R : Type uR) where
  sys : ClothSystem W
  A : Fin n → Type uA
  [finA : ∀ i, Fintype (A i)]
  [nonemptyA : ∀ i, Nonempty (A i)]
  activeWires : (∀ i, A i) → Finset W
  cont : (W → Four) → Fin n → R

attribute [instance] CounterfactualArena.finA CounterfactualArena.nonemptyA

namespace CounterfactualArena

variable {n : ℕ} {W : Type*} [DecidableEq W] {R : Type*}

/-- Paraconsistent wire valuation induced by action profile `x`. -/
def evalProfile (Γ : CounterfactualArena n W R) (x : ∀ i, Γ.A i) : W → Four :=
  Γ.sys.evalWire (Γ.activeWires x)

/-- Whether action profile `x` stays on a coherent ("true") path. -/
def IsCoherentProfile (Γ : CounterfactualArena n W R) (x : ∀ i, Γ.A i) : Prop :=
  Γ.sys.IsCoherent (Γ.activeWires x)

/-- Compile a `CounterfactualArena` directly to an `NPlayerGame n R`. -/
def toGame (Γ : CounterfactualArena n W R) : NPlayerGame n R where
  A := Γ.A
  U x := Γ.cont (Γ.evalProfile x)

/-- Total continuation surplus of profile `x` across all `n` agents. -/
def totalSurplus [AddCommMonoid R] (Γ : CounterfactualArena n W R) (x : ∀ i, Γ.A i) : R :=
  ∑ i : Fin n, Γ.toGame.U x i

/-- Maximum achievable total continuation surplus across all action profiles. -/
def maxTotalSurplus [AddCommMonoid R] [LinearOrder R] (Γ : CounterfactualArena n W R) : R :=
  finMax (fun x : ∀ i, Γ.A i => Γ.totalSurplus x)

/-- **Fruitful Counterfactual ⇒ Coherent Selection**:
If there exists a coherent profile whose total continuation surplus strictly beats every ruptured
(non-coherent) profile, then any profile achieving `maxTotalSurplus` MUST be coherent. -/
theorem coherent_of_maxSurplus_fruitful [AddCommMonoid R] [LinearOrder R]
    (Γ : CounterfactualArena n W R)
    (hfruitful : ∃ x₀ : ∀ i, Γ.A i, Γ.IsCoherentProfile x₀ ∧
      ∀ y : ∀ i, Γ.A i, ¬ Γ.IsCoherentProfile y → Γ.totalSurplus y < Γ.totalSurplus x₀)
    {x : ∀ i, Γ.A i} (hmax : Γ.totalSurplus x = Γ.maxTotalSurplus) :
    Γ.IsCoherentProfile x := by
  by_contra hnot
  rcases hfruitful with ⟨x₀, _, hbeat⟩
  have hlt : Γ.totalSurplus x < Γ.totalSurplus x₀ := hbeat x hnot
  have hle : Γ.totalSurplus x₀ ≤ Γ.maxTotalSurplus := le_finMax Γ.totalSurplus x₀
  rw [← hmax] at hle
  exact not_lt_of_ge hle hlt

/-- **Value-Forced Impasse ⇒ Honest Rupture**:
Conversely, if every coherent profile yields strictly less total surplus than some ruptured profile
(blowing up the local world is genuinely forced by the agents' values), then any profile achieving
`maxTotalSurplus` MUST be ruptured (`¬ IsCoherentProfile`). -/
theorem rupture_of_valueImpasse [AddCommMonoid R] [LinearOrder R]
    (Γ : CounterfactualArena n W R)
    (himpasse : ∃ y₀ : ∀ i, Γ.A i, ¬ Γ.IsCoherentProfile y₀ ∧
      ∀ x : ∀ i, Γ.A i, Γ.IsCoherentProfile x → Γ.totalSurplus x < Γ.totalSurplus y₀)
    {x : ∀ i, Γ.A i} (hmax : Γ.totalSurplus x = Γ.maxTotalSurplus) :
    ¬ Γ.IsCoherentProfile x := by
  intro hcoh
  rcases himpasse with ⟨y₀, _, hbeat⟩
  have hlt : Γ.totalSurplus x < Γ.totalSurplus y₀ := hbeat x hcoh
  have hle : Γ.totalSurplus y₀ ≤ Γ.maxTotalSurplus := le_finMax Γ.totalSurplus y₀
  rw [← hmax] at hle
  exact not_lt_of_ge hle hlt

end CounterfactualArena

/-! ### §2 Solution-Agnostic Bargaining Rules & Threat-Resistance -/

/-- A solution-agnostic `n`-player bargaining rule assigning payoff allocations to games. -/
structure BargainingRule.{uR, uA} (n : ℕ) (R : Type uR) where
  eval : NPlayerGame.{uR, uA} n R → Fin n → R

namespace BargainingRule

section Axioms

/-- **Pareto Efficiency**: total allocated payoff equals maximum joint surplus. -/
def IsParetoEfficient.{uR, uA} {n : ℕ} {R : Type uR}
    [AddCommMonoid R] [LinearOrder R] (Φ : BargainingRule.{uR, uA} n R) : Prop :=
  ∀ G : NPlayerGame.{uR, uA} n R,
    ∑ i : Fin n, Φ.eval G i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i)

/-- **Threat-Resistance (Non-Productive Immunity)**:
Adding an optional single-player side-action `{noop ↦ 0, act ↦ δ}` whose perturbation vector `δ` is
non-productive (`∀ S ∋ i₀, ∑_{j ∈ S} δ j ≤ 0` — covering pure hell-button destruction and pure
side-payments) leaves `Φ` completely unchanged. -/
def IsThreatResistant.{uR, uA} {n : ℕ} {R : Type uR}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (Φ : BargainingRule.{uR, uA} n R) : Prop :=
  ∀ (G : NPlayerGame.{uR, uA} n R) (i₀ : Fin n) (δ : Fin n → R),
    IsNonProductive i₀ δ →
    ∀ k : Fin n,
      Φ.eval (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k = Φ.eval G k

/-- Evaluate a `CounterfactualArena` using an arbitrary `BargainingRule Φ`. -/
def evalArena.{uW, uR, uA} {n : ℕ} {W : Type uW} [DecidableEq W] {R : Type uR}
    (Φ : BargainingRule.{uR, uA} n R) (Γ : CounterfactualArena.{uW, uR, uA} n W R) : Fin n → R :=
  Φ.eval Γ.toGame

/-- **Spiteful Hell-Button Immunity (Solution-Agnostic)**:
If player `i₀` gains an optional destruction/hell-button action `δ` that hurts every player
(`∀ j, δ j ≤ 0`), then under *any* threat-resistant bargaining rule `Φ`, player `i₀` gains zero
bargaining leverage and every player's counterfactual value is unchanged. -/
theorem hellButton_immune.{uW, uR, uA} {n : ℕ} {W : Type uW} [DecidableEq W] {R : Type uR}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (Φ : BargainingRule.{uR, uA} n R) (hTR : Φ.IsThreatResistant)
    (Γ : CounterfactualArena.{uW, uR, uA} n W R) (i₀ : Fin n) (δ : Fin n → R)
    (hdest : ∀ j : Fin n, δ j ≤ 0) (k : Fin n) :
    Φ.eval (Γ.toGame.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k =
      Φ.evalArena Γ k := by
  apply hTR Γ.toGame i₀ δ
  intro S _
  exact Finset.sum_nonpos fun j _ => hdest j

end Axioms

/-! ### §3 Concrete Instantiation: Recursive `N`-Player ROSE -/

/-- The recursive `N`-player ROSE value packaged as a `BargainingRule`. -/
def roseRule.{uR, uA} (n : ℕ) (R : Type uR) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    BargainingRule.{uR, uA} n R where
  eval G := roseVal G

theorem roseRule_pareto.{uR, uA} {n : ℕ} (hn : 0 < n) (R : Type uR)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (roseRule.{uR, uA} n R).IsParetoEfficient :=
  fun G => roseVal_pareto G hn

theorem roseRule_threatResistant.{uR, uA} (n : ℕ) (R : Type uR)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (roseRule.{uR, uA} n R).IsThreatResistant :=
  fun G i₀ δ hnp k => (roseVal_singlePerturb_invariant_iff.{uR, uA} i₀ δ).mpr hnp G k

end BargainingRule

end Rati.Counterfactual
