/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonInput

/-!
# The remainder in the three-way entropy equation

On the probability simplex the three logarithms combine into two log
ratios. Only the slope for the second announcement multiplies a
nonlinear change of mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

open Box

def Point.three (y : Point ℝ) :=
  negMulLog (y.q/2) + negMulLog y.mass + negMulLog y.quiet

def messageBits (b : ℕ) (x : Point ℚ) :=
  atomBits b (x.q/2) + atomBits b x.mass + atomBits b x.quiet

namespace Nearby

variable {b : ℕ} {ε : ℝ} {x : Point ℚ} {y : Point ℝ}

private theorem atom {x : ℚ} {y d m k : ℝ} (h : Variation ε x d y m k)
    (hx : (1 : ℝ) / 100 ≤ x) (hy : y ∈ Icc (0 : ℝ) 1) (hb : unitError b ≤ ε ^ 2) :
    |(atomBits b x : ℝ) + slopeBits b x * (y-x) - negMulLog y| ≤ (100*m^2 + 1)*ε^2 := by
  refine (atom_tangent b hx hy.1).trans ?_
  linarith only [h.square,mul_le_mul_of_nonneg_right hy.2 (unitError_pos b).le,hb]

variable (h : Nearby b ε x y)
include h

private theorem log_ratios :
    |(messageBits b x : ℝ) + firstSlope b x * ((delta x y).q/2) +
      otherSlope b x * (y.mass-x.mass) - y.three| ≤ 653 * ε^2 := by
  have f := h.fromBox.first
  have m := h.fromBox.mass
  have z := h.fromBox.quiet
  rw [x.real_mass] at m
  rw [x.real_quiet] at z
  have a := atom h.first (by push_cast; exact (widen (d := 1) f).1)
    (widen h.toBox.first) h.accuracy
  have c := atom h.mass (by linarith only [m.1]) (widen h.toBox.mass) h.accuracy
  have e := atom h.quiet (by linarith only [z.1]) (widen h.toBox.quiet) h.accuracy
  have k := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add a c)) e)
  simp only [messageBits, Point.three, firstSlope, otherSlope, slopeBits, Point.quiet,
    delta, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] at k ⊢
  convert k using 1
  · congr 1; ring
  ring

theorem message :
    |(messageBits b x : ℝ) + firstSlope b x * ((delta x y).q/2) +
      otherSlope b x * massDelta x y - y.three| ≤ 658 * ε^2 := by
  have s := h.coeff.other
  have z : |(otherSlope b x : ℝ)| ≤ 3 := by
    rw [abs_of_nonneg (by linarith only [s.1] : (0 : ℝ) ≤ otherSlope b x)]
    exact s.2
  have t := mul_le_mul z h.mass.error (abs_nonneg _) (by norm_num)
  have k := h.log_ratios
  rw [← abs_mul] at t
  rw [abs_le] at k t ⊢
  constructor <;> linarith only [k.1,k.2,t.1,t.2,sq_nonneg ε]

end Nearby

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
