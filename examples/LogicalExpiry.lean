/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExpiryReports

/-!
# Every deadline can be postponed

All payoffs and prices lie between zero and one. One allowed
coordinate takes infinitely many prices. All finite horizons
admit the same stake, but the infinite game admits none. Even
a report with a constant answer on the menu can expose the gap.
-/

namespace LogicalExpiryExamples

open Rati.LogicalInduction

open Compact Compact.Game Compact.Game.Expiry

#guard ([0, 1, 2, 3].map fun j => price j 0) == [5/8, 11/18, 3/5, 13/22]
#guard ([0, 1, 2, 3].map fun j => price j 2) == [1/2, 5/8, 1/2, 1/2]

example : complete menu = menu := complete_menu

example (n) : Set.Infinite ((fun q => q 0) '' menu n) := infinite_marker n

example (n k) : ¬ Within worlds pay menu k n (1 / 4, 0) := Expiry.finite n k

example (n) (c : ℚ) (pos : 0 < c) : Wins worlds pay menu n (c, 0) := lost n pos

example (n) : ∃ P, Panel.Fits menu P ∧ ∀ z, Funded worlds pay z →
    ∀ t ≤ n, ∀ w ∈ worlds.atDay t, worldProfit P pay (z P) w t ≤ 3 := no_deadline n

example (C V : Type*) : Panel.Selects C V worlds pay menu := adaptive C V

example {I X : Type*} (R : Reports ℕ I X) :
    R.Joint worlds pay menu ↔
      ∀ F : Finset I, ∀ m, ∃ j ≥ m, ∀ i ∈ F, R.ask i (price j) = R.ask i mid := test

example : (∀ n p, p ∈ menu n → above.ask () p = true) ∧
    ∃ z, Legal above.view z ∧ Funded worlds pay z ∧ Defeats worlds pay menu z :=
  ⟨fun _ _ fit => identical fit, one_bit⟩

example : ∃ z, Legal .exact z ∧ Funded worlds pay z ∧ Defeats worlds pay menu z := local_loss

end LogicalExpiryExamples
