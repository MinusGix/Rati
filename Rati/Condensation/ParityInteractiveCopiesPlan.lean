/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesMessages

/-!
# Distinct descriptions of optimal transcript partitions
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

instance : Fintype Mode where
  elems := {.full,.stop,.both,.rare,.heavy,.bit,.split}
  complete m := by cases m <;> simp

/-- Marked bit, whether the readers exchange places, reply rule. -/
abbrev Plan := Bool × Bool × Mode

namespace Plan

def say (r : Bool) (a : Plan) (w : World Bool Bool) :=
  record (a.1,r) a.2.2 (Binary.turn a.2.1 w)

/-- Count the two simultaneous marks just once. -/
def canonical (a : Plan) := a.2.2 ≠ .both ∨ a.2.1 = false

instance (a : Plan) : Decidable (canonical a) := by unfold canonical; infer_instance

theorem normalize (r b : Bool) (w z) :
    say r (b,true,.both) w = say r (b,true,.both) z ↔
    say r (b,false,.both) w = say r (b,false,.both) z := by
  simp [say,record,Binary.turn,Dialogue.talk,reply,probe,and_comm]

/-- These are comparisons of partitions of sixteen worlds,
independent of the noise and the underlying probabilities. -/
theorem no_duplicates :
    ∀ (r : Bool) (a b : Plan), canonical a → canonical b →
      (∀ w z, say r a w = say r a z ↔ say r b w = say r b z) → a = b := by
  decide +kernel

end Plan

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
