/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactTicketsFinite

/-!
# Projecting a single language of tickets

All finite restrictions have even a fixed universal market, but no
positive stake works uniformly. Allowing the entire cube separates
quantity continuity from the weaker control of expenditure.
-/

namespace LogicalTicketsExamples

open Rati.LogicalInduction

open Compact Announcement Tickets
open Announcement.Sublanguage (pay menus)

example (S : Set ℕ) (fin : S.Finite) :
    Panel.Joint worlds (pay S payout) (menus S posted) := finite_joint fin

example : ¬ Panel.Joint worlds payout posted := no_posted

example (n k) (c : ℚ) (pos : 0 < c) :
    (¬ Wins worlds (pay (↑(Finset.range k)) payout) (menus (↑(Finset.range k)) posted)
      n (c, 0)) ↔ c ≤ (1/2 : ℚ)^k := prefix_iff k n pos

example (n) (c : ℚ) (pos : 0 < c) :
    (¬ Wins worlds payout (fun _ => box ℕ) n (c, 0)) ↔ c < 1 :=
  free_threshold n pos

example : Panel.Joint worlds payout (fun _ => box ℕ) ∧
    ∃ z, Game.Legal (Game.Reports.plain ℕ).view z ∧ Game.Funded worlds payout z ∧
      Game.Defeats worlds payout (fun _ => box ℕ) z := free_price

end LogicalTicketsExamples
