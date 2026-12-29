/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementBinary
import Rati.LogicalInduction.CompactAnnouncementEndpointClosure

/-!
# Protection against adaptive expression policies on arbitrary menus

Use any claim type and stream of rational payoffs. The last group
of checks shows the exact role of spare cash on a single interval.
-/

namespace LogicalAnnouncementsExamples

open Rati.LogicalInduction

open Compact Compact.Announcement

variable {Φ World : Type*} (W : WorldStream World) (v : World → Φ → ℚ)
  (D : ℕ → Set (Φ → ℚ))

example : Panel.Joint W v D ↔ Separate W v D := binary_iff

example (C V : Type*) [Nonempty (C → V)] :
    Panel.Selects C V W v D ↔ Separate W v D := selects_iff.trans separate_iff.symm

example : Panel.Joint W v D ↔ (∀ i, (D i).Nonempty) ∧
    (∀ i, Universal.FiniteUpside (W.atDay i) v Set.univ) ∧
    ∃ n c, 0 < c ∧ ∀ k, ¬ Within W v D k n (c, 0) :=
  joint_iff.trans viable_iff_finite

example : (∃ z, Program z ∧ Game.Funded W v z ∧ Forces W v D z) ↔
    ¬ Panel.Joint W v D := deadline_iff

example : Panel.Joint W v D ↔ ∀ E, Envelope D E → Panel.Joint W v E := envelopes_iff

example : Panel.Joint W v (closure D) ↔ Panel.Joint W v D := joint_closure_iff

open Endpoint

#guard ([0, 1, 3, 9].map lower) == [0, 1/12, 1/6, 1/4]

example (n) (c : ℚ) : Wins worlds pay menus n (c, 0) ↔ 1 / 4 ≤ c := wins_iff n

example (n) (c : ℚ) :
    (∃ k, Within worlds pay menus k n (c, 0)) ↔ 1 / 4 < c := within_iff n

example (n) : Wins worlds pay menus n (1 / 4, 0) ∧
    ¬ Wins worlds pay (closure menus) n (1 / 4, 0) := ⟨critical n, defend_critical n⟩

example : Panel.Joint worlds pay menus := viable.joint

end LogicalAnnouncementsExamples
