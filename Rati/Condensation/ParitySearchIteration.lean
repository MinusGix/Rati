/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchError

/-!
# A two-sign algorithm for the optimal marks

The starting interval and the precision schedule are independent of
the supplied noise. Five simultaneous steps gain a little more than
two binary places.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open Refinement

def update (b : ℕ) (p : ℚ) (z : Square) :=
  let v := rhs b ⟨p,z.x,z.y⟩
  z.move (testFirst v) (testOther v)

def run (p : ℚ) : ℕ → Square
  | 0 => start
  | k+1 => update (12+k) p (run p k)

/-- Work in pairs of bits. The initial radius absorbs an odd bit. -/
def rounds (bits : ℕ) := 5 * (bits / 2)

variable {n : Noise} {p : ℚ}

theorem run_covers (sample : n.p = p) (k : ℕ) : Covers n (12+k) (run p k) := by
  induction k with
  | zero => exact start_covers n
  | succ k ih =>
    have h := tests_error (12+k) sample ih.x.inside ih.y.inside
    exact ih.move h.1 h.2

theorem radius (p : ℚ) (k : ℕ) : (run p k).e = (3/4)^k / 12 := by
  induction k with
  | zero => simp [run,start]
  | succ k ih =>
    change shrink (run p k).e = _
    rw [shrink,ih,pow_succ]
    ring

/-- Both interval widths are at most a third of the requested unit. -/
theorem width (p : ℚ) (bits : ℕ) :
    2 * ((run p (rounds bits)).e : ℝ) ≤ unitError bits / 3 := by
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3/4)^5)
    (by norm_num : ((3:ℝ)/4)^5 ≤ 1/2^2) (bits/2)
  rw [one_div_pow, ← pow_mul (2 : ℝ)] at a
  have b := unitError_anti (show bits ≤ 2 * (bits/2) + 1 by omega)
  rw [unitError, pow_succ,div_mul_eq_div_div] at b
  rw [radius,rounds]
  push_cast
  rw [pow_mul]
  linarith only [a,b]

end Rati.Condensation.NoisyParity.Masks.Priority.Search
