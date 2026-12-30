/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelAttack
import Rati.LogicalInduction.CompactPanelSelect

/-!
# The two-sided price test

Take any reference path safe against all trading schedules. No
particular payoff value, common surviving world or chosen direction
of approach is required. Under block contraction, joint protection
against countably many adaptive policies is equivalent to passing
finite portfolio tests with bounded total tolerance.

The set of allowed quotes can couple infinitely many claims at
each date. A special case recovers the independent-menu API.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

variable {q' : ExprStrategy Φ ℚ}

theorem Selects.joint [Nonempty (C → V)] (h : Selects C V W eval D) : Joint W eval D := by
  intro p
  obtain ⟨u⟩ := ‹Nonempty (C → V)›
  obtain ⟨P, _, fit, safe⟩ := h (fun _ => p) (fun _ _ _ => Reads.const _)
  exact ⟨P u, fit u, safe u⟩

theorem Joint.individual (h : Joint W eval D) : Individual W eval D := by
  intro q _
  obtain ⟨P, fit, safe⟩ := h fun _ => Policy.ofStrategy q
  exact ⟨P, fit, protects_iff.mp safe 0⟩

theorem Individual.reject (h : Individual W eval D) (low : Risk.Backed W eval q')
    (high : Forces W eval D q') : False := by
  obtain ⟨P, fit, ok⟩ := h q' low
  refine ok ⟨⟨1, low P⟩, fun B => ?_⟩
  obtain ⟨_, force⟩ := high B
  obtain ⟨n, _, gain⟩ := force P fit
  exact ⟨n, gain⟩

/-- A test of prescribed quotes can be challenged one funded strategy
at a time. This direction does not need bounded claims. -/
theorem Individual.budget (live : ∀ n, (W.atDay n).Nonempty)
    (fund : DailyFunding W eval Q) (ok : Individual W eval D) :
    Budget W eval Q D := by
  by_contra bad
  obtain ⟨q, low, high⟩ := attack fund bad
  exact ok.reject low (high.forces live)

/-- Boundedness is required only from one date on. There is no
common bound across the claim language. -/
theorem criterion [Nonempty (C → V)] (bounded : ∃ t, Bounded (W.atDay t) eval)
    (live : ∀ n, (W.atDay n).Nonempty) (contracts : Contracts W eval)
    (safe : IsLogicalInductorStream W eval Set.univ Q) :
    (Individual W eval D ↔ Budget W eval Q D) ∧
    (Joint W eval D ↔ Budget W eval Q D) ∧
    (Selects C V W eval D ↔ Budget W eval Q D) ∧
    ((∃ q, Risk.Backed W eval q ∧ Wins W eval D q) ↔ ¬ Budget W eval Q D) ∧
    ((∃ q, Risk.Backed W eval q ∧ Forces W eval D q) ↔ ¬ Budget W eval Q D) := by
  have fund := contracts.funding safe
  have choose : Budget W eval Q D → Selects C V W eval D := Budget.select bounded safe
  have one : Budget W eval Q D → Individual W eval D := fun ok => (choose ok).joint.individual
  have need : Individual W eval D → Budget W eval Q D := Individual.budget live fund
  exact ⟨⟨need, one⟩, ⟨fun h => need h.individual, fun ok => (choose ok).joint⟩,
    ⟨fun h => need h.joint.individual, choose⟩,
    ⟨fun ⟨_, low, high⟩ ok => (one ok).reject low (high.forces live), attack fund⟩,
    ⟨fun ⟨_, low, high⟩ ok => (one ok).reject low high, fun bad => by
      obtain ⟨q, low, high⟩ := attack fund bad
      exact ⟨q, low, high.forces live⟩⟩⟩

theorem joint_iff (bounded : ∃ t, Bounded (W.atDay t) eval)
    (live : ∀ n, (W.atDay n).Nonempty) (contracts : Contracts W eval)
    (safe : IsLogicalInductorStream W eval Set.univ Q) :
    Joint W eval D ↔ Budget W eval Q D :=
  (criterion (C := ℕ) (V := Bool) bounded live contracts safe).2.1

theorem budget_congr (bounded : ∃ t, Bounded (W.atDay t) eval)
    (live : ∀ n, (W.atDay n).Nonempty) (contracts : Contracts W eval)
    (ps : IsLogicalInductorStream W eval Set.univ P)
    (qs : IsLogicalInductorStream W eval Set.univ Q) :
    Budget W eval P D ↔ Budget W eval Q D :=
  (joint_iff bounded live contracts ps).symm.trans (joint_iff bounded live contracts qs)

def product (M : ℕ → Φ → Set ℚ) (n : ℕ) := {p : Φ → ℚ | ∀ j, p j ∈ M n j}

theorem independent [Nonempty (C → V)] (bounded : ∃ t, Bounded (W.atDay t) eval)
    (live : ∀ n, (W.atDay n).Nonempty) (contracts : Contracts W eval)
    (safe : IsLogicalInductorStream W eval Set.univ Q) (M : ℕ → Φ → Set ℚ) :
    Risk.Classifies C V W eval M (Budget W eval Q (product M)) := by
  obtain ⟨one, all, choose, _, obstruction⟩ := criterion (C := C) (V := V) (D := product M)
    bounded live contracts safe
  exact ⟨one, all, choose, obstruction⟩

end Panel

end Rati.LogicalInduction.Compact
