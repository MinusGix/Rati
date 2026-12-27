/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ViewScale

/-!
# The logarithmic size of a local inspection
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {r n : ℕ}

/-- Natural-log scale for r positions among n. -/
def inspectionSize (n r : ℕ) := (r : ℝ) * (1 + log ((n : ℝ) / r))

theorem inspectionSize_eq (l : 0 < n) :
    inspectionSize n r = n * modulus (r / (n : ℝ)) := by
  have a := Nat.cast_pos (α := ℝ) |>.mpr l
  rw [inspectionSize,modulus,mul_sub,← mul_assoc,mul_div_cancel₀ _ a.ne',
    ← inv_div,log_inv]
  ring

theorem le_inspectionSize (p : 1 ≤ r) (l : r ≤ n) : (r : ℝ) ≤ inspectionSize n r := by
  have a : 0 < (r : ℝ) := Nat.cast_pos.mpr p
  have u := log_nonneg ((one_le_div a).mpr (Nat.cast_le.mpr l))
  exact le_mul_of_one_le_right a.le (le_add_of_nonneg_right u)

end Rati.Condensation.Law.Marginal
