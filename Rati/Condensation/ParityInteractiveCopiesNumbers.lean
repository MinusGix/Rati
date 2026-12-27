/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesValue
import Rati.Condensation.ParityDialogueFullBounds

/-!
# Bounds at the binary-copy switch
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

def xLo : ℚ := 0.20609714562003768
def xHi : ℚ := 0.20609714562003770
def tLo : ℚ := 0.28978376505517327
def tHi : ℚ := 0.28978376505517330

theorem switch_bounds :
    rate switchNoise ∈ Ioo (xLo : ℝ) xHi ∧ value switchNoise ∈ Ioo (tLo : ℝ) tHi := by
  rw [before le_rfl,early le_rfl]
  apply Dialogue.full_bounds bracket <;> decide +kernel

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
