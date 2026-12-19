/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlShiftBlocks

/-!
# More memory can merge and then separate controllable components

The same physical register and ordinary dynamics, with the controller
budget varied. The equivalence with the conflict partition follows from
a theorem over all table sizes with at least as many symbols as requests.
-/

namespace Rati.Physics.ShiftExample

open EditAction.Shift ControlFactors

/-- The number of different component labels in the entire table. -/
def count (n m d : ℕ) :=
  (Finset.univ.image (label d : Fin m × Fin n → Piece (Fin m) n)).card

-- Four columns and four requests. Here d ranges from 0 to 12, so the
-- local controller has between five and seventeen states.
#guard (List.range 13).map (count 4 4) == [4, 4, 3, 2, 1, 1, 1, 1, 1, 5, 9, 13, 16]

-- With only two requests, each added state can free one more column.
#guard (List.range 5).map (count 4 2) == [4, 5, 6, 7, 8]

abbrev Cell := Fin 4 × Fin 4

theorem when_together (d : ℕ) :
    ((1, 1) : Cell) ∈ block (family 4 d (Fin 4)) (0, 0) ↔ 2 ≤ d ∧ d ≤ 8 := by
  rw [block_iff_label (by decide)]
  simp only [label, Fintype.card_fin, free, Fin.val_zero, Fin.val_one]
  split_ifs <;> simp
  all_goals omega

/-- Four mutually different constant laws use all seventeen states. -/
def constants (q _ : Fin 4) := q

#guard cost constants == 17

theorem cost_constants (k : ℕ) :
    (edits 4).Installed step Prod.snd constants (Fin k) ↔ 17 ≤ k := by
  rw [installed_iff_cost, Fintype.card_fin, show cost constants = 17 by decide]

end Rati.Physics.ShiftExample
