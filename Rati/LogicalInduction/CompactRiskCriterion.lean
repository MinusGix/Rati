/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskRestore
import Rati.LogicalInduction.CompactRiskUnbounded

/-!
# Menu classification for dependent claims

The tests are on the evidence and the available prices alone.
The set of claims may be uncountable. Worlds may disappear at any
time. One is the upper bound and eventual value of each claim. No
common lower bound, minimum shortfall, or limit world is required.

The same three conditions characterize protection of a single
funded expression sequence, any countable family of adaptive
policies, and uniform selection by finite observations per row.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open Uniform (Selects Supplies)

variable {C V : Type*}

def Individual (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  ∀ q : ExprStrategy Φ ℚ, Backed W eval q →
    ∃ P : Market Φ ℚ, Fits D P ∧ ¬ ExploitsStream W eval P (q.toTrader P)

def Joint (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  ∀ e : ℕ → Policy Φ, ∃ P : Market Φ ℚ, Fits D P ∧
    Protects W eval (fun k => (e k).toTrader) P

theorem joint [Nonempty (C → V)] (can : Selects C V W eval D) : Joint W eval D := by
  intro e
  obtain ⟨u⟩ := ‹Nonempty (C → V)›
  obtain ⟨P, _, fit, safe⟩ := can (fun _ => e) (fun _ _ _ => Reads.const _)
  exact ⟨P u, fit u, safe u⟩

theorem Joint.individual (can : Joint W eval D) : Individual W eval D := by
  intro q _
  obtain ⟨P, fit, safe⟩ := can (fun _ => Policy.ofStrategy q)
  exact ⟨P, fit, protects_iff.mp safe 0⟩

theorem joint_iff (h : Ceiling W eval) : Joint W eval D ↔ Admissible W eval D := by
  refine ⟨fun can => ?_, fun ok => joint (C := ℕ) (V := Bool) (ok.select h)⟩
  by_contra bad
  obtain ⟨q, fund, force⟩ := obstruction h.toLimits bad
  obtain ⟨P, fit, safe⟩ := can.individual q fund
  exact safe (force.wins fund fit)

theorem individual_iff (h : Ceiling W eval) : Individual W eval D ↔ Admissible W eval D := by
  refine ⟨fun can => ?_, fun ok => ((joint_iff h).mpr ok).individual⟩
  by_contra bad
  obtain ⟨q, fund, force⟩ := obstruction h.toLimits bad
  obtain ⟨P, fit, safe⟩ := can q fund
  exact safe (force.wins fund fit)

theorem selects_iff (h : Ceiling W eval) [Nonempty (C → V)] :
    Selects C V W eval D ↔ Admissible W eval D :=
  ⟨fun can => (joint_iff h).mp (joint can), Admissible.select h⟩

theorem forces_iff (h : Ceiling W eval) :
    (∃ q, Backed W eval q ∧ Forces W eval D q) ↔ ¬ Admissible W eval D := by
  refine ⟨?_, obstruction h.toLimits⟩
  rintro ⟨q, fund, force⟩ ok
  obtain ⟨P, fit, safe⟩ := (individual_iff h).mpr ok q fund
  exact safe (force.wins fund fit)

/-- A single tail with a single bound suffices. No convergence
or asymptotic quantifiers over strategies occur in the test. -/
theorem criterion (h : Ceiling W eval) :
    Joint W eval D ↔ (∀ n j, (D n j).Nonempty) ∧ Precise W eval D ∧
      ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ m B, RelativeCap W eval D c m B :=
  joint_iff h

theorem alternatives (h : Ceiling W eval) :
    Selects C V W eval D ∨ ∃ q, Backed W eval q ∧ Forces W eval D q := by
  by_cases ok : Admissible W eval D
  · exact .inl (ok.select h)
  exact .inr (obstruction h.toLimits ok)

end Risk

end Rati.LogicalInduction.Compact
