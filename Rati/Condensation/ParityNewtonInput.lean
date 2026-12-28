/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonMatrix
import Rati.Condensation.ParityNewtonVariation

/-!
# Variation of the three announcement masses

The second announcement depends on both earlier probabilities.
Its linear part includes the change in the chance of reaching it.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

open Box

/-- A trial near a target, evaluated at sufficiently many bits. -/
structure Nearby (b : ℕ) (ε : ℝ) (x : Point ℚ) (y : Point ℝ) : Prop where
  fromBox : Box x.real
  toBox : Box y
  near : Close y x.real ε
  accuracy : unitError b ≤ ε ^ 2
  fine : unitError b ≤ 0.01

def delta (x : Point ℚ) (y : Point ℝ) : Point ℝ :=
  ⟨y.p-x.p, y.q-x.q, y.r-x.r⟩

def massDelta (x : Point ℚ) (y : Point ℝ) :=
  let v := delta x y
  (x.r * -(x.q * -v.p + (1-x.p)*v.q) + (1-(1-x.p)*x.q)*v.r) / 2

namespace Nearby

variable {b : ℕ} {ε : ℝ} {x : Point ℚ} {y : Point ℝ} (h : Nearby b ε x y)
include h

theorem coeff : Slopes b x := slopes h.fine h.fromBox

theorem p : Variation ε x.p (delta x y).p y.p 1 0 := .basic h.near.1

theorem q : Variation ε x.q (delta x y).q y.q 1 0 := .basic h.near.2.1

theorem r : Variation ε x.r (delta x y).r y.r 1 0 := .basic h.near.2.2

theorem first : Variation ε ((x.q/2 : ℚ) : ℝ) ((delta x y).q/2) (y.q/2) (1/2) 0 := by
  push_cast
  simpa only [zero_div] using h.q.half

theorem mass : Variation ε x.mass (massDelta x y) y.mass (3/2) (3/2) := by
  have k := h.p.flip.mul h.q (widen (Box.flip h.fromBox.p))
    (widen h.fromBox.q) (widen h.toBox.q)
  have e := k.flip.mul h.r (widen (Box.flip (h.fromBox.common h.fromBox.q_mark)))
    (widen h.fromBox.r) (widen h.toBox.r)
  rw [Point.mass, Point.mass, massDelta]
  push_cast
  convert e.half using 1 <;> norm_num

theorem quiet : Variation ε x.quiet (-((delta x y).q/2) - massDelta x y) y.quiet 2 (3/2) := by
  rw [Point.quiet, Point.quiet, Rat.cast_sub, Rat.cast_sub, Rat.cast_one]
  convert h.first.flip.sub h.mass using 1 <;> norm_num

end Nearby

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
