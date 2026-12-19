/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Tactic.Linarith

/-!
# Lifetime regret after actions change the future

Charge the alternative's payoff minus the controller's, following each
trajectory separately. A bound at every finite horizon is equivalent to
a local potential inequality. See `docs/LIFETIME_REGRET.md`.
-/

@[expose] public section

namespace Rati.Bridge.LifetimeRegret

variable {S E R M Q A : Type}

/-- One deterministic update and an additive, possibly signed, charge. -/
structure Process (S E R : Type) where
  step : S → E → S
  charge : S → E → R

namespace Process

variable (P : Process S E R) [AddCommGroup R]

section Ordered

variable [LinearOrder R] [IsOrderedAddMonoid R]

/-- Total charge on one finite prefix. The empty prefix is always available. -/
def total (s : S) : List E → R
  | [] => 0
  | e :: es => P.charge s e + total (P.step s e) es

def Bounded (s : S) (B : R) : Prop := ∀ es, P.total s es ≤ B

/-- An invariant can omit unreachable configurations. The potential is
a proof witness on true states, never an extra register for the agent. -/
def Certificate (s : S) (B : R) : Prop :=
  ∃ (keep : S → Prop) (V : S → R), keep s ∧ V s ≤ B ∧
    ∀ u, keep u → 0 ≤ V u ∧ ∀ e, keep (P.step u e) ∧ P.charge u e + V (P.step u e) ≤ V u

theorem Certificate.bounded {s : S} {B : R} (cert : P.Certificate s B) : P.Bounded s B := by
  obtain ⟨keep, V, start, budget, step⟩ := cert
  have sound (u : S) (hu : keep u) (es : List E) : P.total u es ≤ V u := by
    induction es generalizing u with
    | nil => exact (step u hu).1
    | cons e es ih =>
      obtain ⟨next, pay⟩ := (step u hu).2 e
      exact (add_le_add_right (ih _ next) (P.charge u e)).trans pay
  exact fun es => (sound s start es).trans budget

end Ordered

/-- Conditional completeness is used only to turn the worst future
charge into a potential. No discount factor or finite world is needed. -/
theorem bounded_iff [ConditionallyCompleteLinearOrder R] [IsOrderedAddMonoid R]
    (s : S) (B : R) : P.Bounded s B ↔ P.Certificate s B := by
  constructor
  · intro bound
    let costs (u : S) := Set.range (P.total u)
    let keep (u : S) := BddAbove (costs u)
    have ne (u : S) : (costs u).Nonempty := ⟨0, [], rfl⟩
    refine ⟨keep, fun u => sSup (costs u), ⟨B, ?_⟩, csSup_le (ne s) ?_, ?_⟩
    · rintro _ ⟨es, rfl⟩
      exact bound es
    · rintro _ ⟨es, rfl⟩
      exact bound es
    intro u hu
    refine ⟨le_csSup hu ⟨[], rfl⟩, fun e => ?_⟩
    have upper : ∀ b ∈ costs (P.step u e), b ≤ sSup (costs u) - P.charge u e := by
      rintro _ ⟨es, rfl⟩
      rw [le_sub_iff_add_le, add_comm]
      exact le_csSup hu ⟨e :: es, rfl⟩
    refine ⟨⟨_, upper⟩, ?_⟩
    rw [add_comm, ← le_sub_iff_add_le]
    exact csSup_le (ne _) upper
  · exact Certificate.bounded P

end Process

/-- The update can recompute the current action from memory and the offer.
There is no external clock, reward signal or access to the true state. -/
structure Controller (M Q A : Type) where
  start : M
  act : M → Q → A
  update : M → Q → M

/-- Both the payoff and the next state may depend on the action. -/
structure World (S Q A R : Type) where
  pay : S → Q → A → R
  move : S → Q → A → S

/-- Coordinates are the controller's world, the alternative's world,
and the register. Events supply an offer and the alternative's action.
Only the offer is visible to the controller. -/
def World.compare [Sub R] (W : World S Q A R) (C : Controller M Q A) :
    Process (S × S × M) (Q × A) R where
  step
    | (i, j, m), (q, b) => (W.move i q (C.act m q), W.move j q b, C.update m q)
  charge
    | (i, j, m), (q, b) => W.pay j q b - W.pay i q (C.act m q)

end Rati.Bridge.LifetimeRegret
