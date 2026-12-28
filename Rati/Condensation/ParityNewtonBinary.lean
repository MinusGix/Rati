/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonInput

/-!
# Remainders for the binary entropy terms

The same two products occur for each mark. An extra linear weight
multiplies one contribution to the second cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

open Box
namespace Nearby

variable {b : ℕ} {ε : ℝ} {x : Point ℚ} {y : Point ℝ}

private theorem bound {a u v : ℝ} (h : a ∈ Icc u v) (hu : 0 ≤ u := by norm_num)
    (hv : v ≤ 5 := by norm_num) : |a| ≤ 5 := by
  rw [abs_of_nonneg (hu.trans h.1)]
  exact h.2.trans hv

variable (h : Nearby b ε x y)
include h

theorem base :
    |(binaryBits b x.p : ℝ) + binarySlope b x.p * (delta x y).p - binEntropy y.p|
      ≤ 201 * ε^2 := by
  have t := h.p.binary (widen h.fromBox.p) (widen h.toBox.p) (bound h.coeff.base) h.accuracy
  convert t using 1
  norm_num

variable {u : ℚ} {d v : ℝ}

theorem marked (t : Variation ε u d v 1 0)
    (hu : (u : ℝ) ∈ Icc (0.12 : ℝ) 0.15) (hv : v ∈ Icc (0.12 : ℝ) 0.15)
    (s : (binarySlope b (x.p * u) : ℝ) ∈ Icc (3 : ℝ) 4.5) :
    |(binaryBits b (x.p * u) : ℝ) + binarySlope b (x.p * u) * (u*(delta x y).p + x.p*d)
      - binEntropy (y.p*v)| ≤ 806 * ε^2 := by
  have m := h.p.mul t (widen h.fromBox.p) (widen hu) (widen hv)
  rw [← Rat.cast_mul] at m
  have z := m.binary (by push_cast; exact widen (h.fromBox.rare hu))
    (widen (h.toBox.rare hv)) (bound s) h.accuracy
  convert z using 1
  norm_num

theorem unmarked (t : Variation ε u d v 1 0)
    (hu : (u : ℝ) ∈ Icc (0.12 : ℝ) 0.15) (hv : v ∈ Icc (0.12 : ℝ) 0.15)
    (s : (binarySlope b ((1 - x.p) * u) : ℝ) ∈ Icc (1.5 : ℝ) 3) :
    |(binaryBits b ((1 - x.p) * u) : ℝ) + binarySlope b ((1 - x.p) * u) *
       (u * -(delta x y).p + (1-x.p)*d) - binEntropy ((1-y.p)*v)| ≤ 806 * ε^2 := by
  have m := h.p.flip.mul t (widen (Box.flip h.fromBox.p)) (widen hu) (widen hv)
  rw [show 1-(x.p:ℝ) = ((1-x.p:ℚ):ℝ) by push_cast; rfl, ← Rat.cast_mul] at m
  have z := m.binary (by push_cast; exact widen (h.fromBox.common hu))
    (widen (h.toBox.common hv)) (bound s) h.accuracy
  push_cast at z
  convert z using 1
  norm_num

theorem second_weight :
    let a : ℝ := binaryBits b ((1-x.p)*x.r)
    let s : ℝ := binarySlope b ((1-x.p)*x.r)
    let d := x.r * -(delta x y).p + (1-x.p)*(delta x y).r
    |(1-x.q)*a + ((1-x.q)*s*d - (delta x y).q*a) - (1-y.q)*binEntropy ((1-y.p)*y.r)|
      ≤ 816 * ε^2 := by
  have t := h.unmarked h.r h.fromBox.r_mark h.toBox.r_mark h.coeff.otherOff
  have m := h.p.flip.mul h.r (widen (Box.flip h.fromBox.p))
    (widen h.fromBox.r) (widen h.toBox.r)
  have e : 1 - (delta x y).q - x.q = 1 - y.q := by unfold delta; dsimp; ring
  have w := m.weighted (z := x.q) (w := (delta x y).q) h.near.2.1
    (by rw [e]; exact widen (Box.flip h.toBox.q)) (bound h.coeff.otherOff) t
  rw [e] at w
  convert w using 1
  norm_num

end Nearby

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
