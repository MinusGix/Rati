/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskValue
import Rati.Condensation.ParityDialogueFullBounds

/-!
# Bounds at the one-mask switch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

def xLo : ℚ := 0.22235568224340014
def xHi : ℚ := 0.22235568224340017
def tLo : ℚ := 0.30591156297513399
def tHi : ℚ := 0.30591156297513402

theorem switch_bounds :
    width switchNoise ∈ Ioo (xLo : ℝ) xHi ∧ value switchNoise ∈ Ioo (tLo : ℝ) tHi := by
  rw [before le_rfl,full le_rfl]
  apply Dialogue.full_bounds bracket <;> decide +kernel

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
