/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.QuadraticDraw

/-!
# Six inputs supply one copy at the square root of one half
-/

namespace Rati.Condensation.Law.Quadratic
open Rati.Learning Function Marginal

def six (w : Fin 6 → Bool) : Bool :=
  let a := w 0 && w 1
  let l := w 3 && xor (w 2) a
  if w 4 = w 5 then xor (w 4) l else w 3 || !a

theorem check_six : check 2 1 six = true := by decide +kernel

variable {σ : Law Bool} {d n : ℕ}

/-- The odds of the positive square root of one half. -/
theorem square_six (p : σ.p true ^ 2 = 1 / 2) :
    IsolatedDraw σ σ 1 six := by
  have e : σ.p true + σ.p false = 1 := by simpa [Fintype.sum_bool] using σ.p.sum_eq_one
  apply check_sound (z := 1 + 2 * σ.p true) _ _ check_six
  · rw [show σ.p false = 1 - σ.p true by linarith only [e]]
    nlinarith only [p]
  push_cast
  nlinarith only [p]

end Rati.Condensation.Law.Quadratic
