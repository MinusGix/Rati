/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonSlopes

/-!
# Invertibility for every trial in the box

The slope signs of the rounded entropy expressions suffice to control
the matrix. No estimate depends on the exact digits of the solution.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

open Box

/-- Bounds for all eight numbers used to assemble the derivative. -/
structure Slopes (b : ℕ) (x : Point ℚ) : Prop where
  base : (binarySlope b x.p : ℝ) ∈ Icc (1.5 : ℝ) 2
  firstOn : (binarySlope b (x.p*x.q) : ℝ) ∈ Icc (3 : ℝ) 4.5
  firstOff : (binarySlope b ((1-x.p)*x.q) : ℝ) ∈ Icc (1.5 : ℝ) 3
  otherOn : (binarySlope b (x.p*x.r) : ℝ) ∈ Icc (3 : ℝ) 4.5
  otherOff : (binarySlope b ((1-x.p)*x.r) : ℝ) ∈ Icc (1.5 : ℝ) 3
  charge : (binaryBits b ((1-x.p)*x.r) : ℝ) ∈ Icc (0 : ℝ) 5
  first : (firstSlope b x : ℝ) ∈ Icc (2 : ℝ) 3
  other : (otherSlope b x : ℝ) ∈ Icc (2 : ℝ) 3

variable {b : ℕ} {x : Point ℚ}

theorem slopes (hb : unitError b ≤ 0.01) (h : Box x.real) : Slopes b x := by
  have t : (x.quiet : ℝ) ∈ Icc (0.85 : ℝ) 0.9 := x.real_quiet ▸ h.quiet
  refine ⟨base_slope hb h.p, rare_slope hb ?_, common_slope hb ?_, rare_slope hb ?_,
    common_slope hb ?_, common_entropy hb ?_, ?_, ?_⟩
  · push_cast; exact h.rare h.q_mark
  · push_cast; exact h.common h.q_mark
  · push_cast; exact h.rare h.r_mark
  · push_cast; exact h.common h.r_mark
  · push_cast; exact h.common h.r_mark
  · rw [firstSlope,Rat.cast_sub]
    exact msg_slope hb t (by push_cast; exact h.first)
  rw [otherSlope,Rat.cast_sub]
  exact msg_slope hb t (x.real_mass ▸ h.mass)

theorem Slopes.good (s : Slopes b x) (h : Box x.real) : (jacobian b x).real.Good := by
  simp only [jacobian, Rows.Good, Rows.real, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_one]
  exact ⟨widen (sub s.base (mul h.q (sub s.firstOn s.firstOff))),
    widen (add (mul h.p s.firstOn) (mul (flip h.p) s.firstOff)),
    widen (sub s.base (mul h.r (sub s.otherOn (mul (flip h.q) s.otherOff)))),
    s.charge,
    widen (add (mul h.p s.otherOn) (mul (mul (flip h.q) (flip h.p)) s.otherOff)),
    widen (add s.base (mul (mul s.other h.r) h.q)),
    widen (sub s.first (mul (mul s.other h.r) (flip h.p))),
    widen (mul s.other (flip (mul (flip h.p) h.q)))⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
