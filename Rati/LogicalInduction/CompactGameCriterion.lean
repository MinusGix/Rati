/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCompile
import Rati.LogicalInduction.CompactGameSelect
import Rati.LogicalInduction.CompactPanelEvidence

/-!
# The closed-grid game theorem

The price menu may couple infinitely many claims. Each coordinate
is eventually restricted to finitely many quotes, and permitted
rows are closed under finite agreement, from a common date on.

Either there is a market selection rule for every countable family
of causal traders, or one continuous expression strategy defeats
every permitted market, with a common deadline for each gain target.
The game decides which. No rate of contraction, payoff bounds,
persistence, surviving world or reference prices are assumed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}


def Causal (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  ∀ f : Family Φ, (∀ k, IsCausal (f k)) → ∃ P, Panel.Fits D P ∧ Protects W eval f P

def Selects (C V : Type*) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ e : (C → V) → Family Φ, (∀ u k, IsCausal (e u k)) → Barrier.Visible e →
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Panel.Fits D (P u)) ∧ ∀ u, Protects W eval (e u) (P u)

theorem Selects.causal [Nonempty (C → V)] (ok : Selects C V W eval D) :
    Causal W eval D := by
  intro f legal
  obtain ⟨u⟩ := ‹Nonempty (C → V)›
  obtain ⟨P, _, fit, safe⟩ := ok (fun _ => f) (fun _ => legal) (fun _ _ _ => Reads.const _)
  exact ⟨P u, fit u, safe u⟩

theorem Causal.joint (ok : Causal W eval D) : Panel.Joint W eval D :=
  fun e => ok (fun k => (e k).toTrader) fun k => (e k).isCausal

theorem Viable.causal (ok : Viable W eval D) : Causal W eval D :=
  Selects.causal (C := ℕ) (V := Bool) (fun _ => ok.choose)

theorem criterion [Nonempty (C → V)] (grid : ∀ᶠ n in Filter.atTop, Panel.Grid (D n)) :
    (Panel.Individual W eval D ↔ Viable W eval D) ∧
    (Panel.Joint W eval D ↔ Viable W eval D) ∧
    (Panel.Selects C V W eval D ↔ Viable W eval D) ∧
    (Causal W eval D ↔ Viable W eval D) ∧
    (Selects C V W eval D ↔ Viable W eval D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Panel.Forces W eval D z) ↔ ¬ Viable W eval D) := by
  have need (ok : Panel.Individual W eval D) : Viable W eval D := by
    by_contra bad
    obtain ⟨_, low, high⟩ := attack grid bad
    exact ok.reject low high
  have one : Viable W eval D → Panel.Individual W eval D :=
    fun h => h.causal.joint.individual
  exact ⟨⟨need, one⟩, ⟨fun h => need h.individual, fun h => h.causal.joint⟩,
    ⟨fun h => need h.joint.individual, Viable.select⟩,
    ⟨fun h => need h.joint.individual, Viable.causal⟩,
    ⟨fun h => need h.causal.joint.individual, fun ok _ => ok.choose⟩,
    ⟨fun ⟨_, low, high⟩ ok => (one ok).reject low high, attack grid⟩⟩

theorem causal_iff (grid : ∀ᶠ n in Filter.atTop, Panel.Grid (D n)) :
    Causal W eval D ↔ Viable W eval D :=
  (criterion (C := ℕ) (V := Bool) grid).2.2.2.1

theorem joint_iff (grid : ∀ᶠ n in Filter.atTop, Panel.Grid (D n)) :
    Panel.Joint W eval D ↔ Viable W eval D :=
  (criterion (C := ℕ) (V := Bool) grid).2.1

/-- Under contraction the game reduces to checking evidence and
finite panels directly, and a single universal market suffices. -/
theorem priceable_iff (grid : ∀ᶠ n in Filter.atTop, Panel.Grid (D n))
    (contracts : Universal.Contracts W eval) :
    Viable W eval D ↔ Panel.Priceable W eval D :=
  (joint_iff grid).symm.trans
    ((Panel.grid_criterion (C := ℕ) (V := Bool) contracts grid).2.1.trans
      (Panel.evidence_iff contracts grid))

theorem independent [Nonempty (C → V)] {M : ℕ → Φ → Set ℚ}
    (finite : ∀ᶠ n in Filter.atTop, ∀ j, (M n j).Finite) :
    Risk.Classifies C V W eval M (Viable W eval (Panel.product M)) := by
  obtain ⟨one, joint, select, _, _, high⟩ := criterion (C := C) (V := V)
    (W := W) (eval := eval) (D := Panel.product M) (finite.mono fun _ => Panel.product_grid)
  exact ⟨one, joint, select, high⟩

end Game

end Rati.LogicalInduction.Compact
