/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonMessage
import Rati.Condensation.ParityNewtonBinary

/-!
# A quadratic residual for all three equations

Measure each residual in twice the entropy units of the priority
problem. The unknown correction to an exact solution almost solves
the rational linear system.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Real Set Rati.Condensation.Bracket

/-- The two conditional costs and the total-entropy equation. -/
structure Balanced (y : Point ℝ) : Prop where
  side : binEntropy y.p = binEntropy (y.p * y.q) + binEntropy ((1 - y.p) * y.q)
  left : binEntropy y.p = binEntropy (y.p * y.r) + (1 - y.q) * binEntropy ((1 - y.p) * y.r)
  total : 2 * log 2 = 2 * y.three + binEntropy y.p

namespace Nearby

variable {b : ℕ} {ε : ℝ} {x : Point ℚ} {y : Point ℝ} (h : Nearby b ε x y) (e : Balanced y)
include h e

private theorem first_row :
    |(rhs b x).real.p - ((jacobian b x).real.act (delta x y)).p| ≤ 2000 * ε^2 := by
  have a := h.base
  have p := h.marked h.q h.fromBox.q_mark h.toBox.q_mark h.coeff.firstOn
  have q := h.unmarked h.q h.fromBox.q_mark h.toBox.q_mark h.coeff.firstOff
  simp only [rhs, jacobian, Point.real, Rows.real, Rows.act, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_one, Rat.cast_add]
  rw [abs_le] at a p q ⊢
  constructor <;> linarith only [a.1,a.2,p.1,p.2,q.1,q.2,e.side,sq_nonneg ε]

private theorem second_row :
    |(rhs b x).real.q - ((jacobian b x).real.act (delta x y)).q| ≤ 2000 * ε^2 := by
  have a := h.base
  have p := h.marked h.r h.fromBox.r_mark h.toBox.r_mark h.coeff.otherOn
  have q := h.second_weight
  dsimp only at q
  simp only [rhs, jacobian, Point.real, Rows.real, Rows.act, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_one, Rat.cast_add]
  rw [abs_le] at a p q ⊢
  constructor <;> linarith only [a.1,a.2,p.1,p.2,q.1,q.2,e.left,sq_nonneg ε]

private theorem total_row :
    |(rhs b x).real.r - ((jacobian b x).real.act (delta x y)).r| ≤ 2000 * ε^2 := by
  have a := h.base
  have p := h.message
  have q := (logBits_error b (show (0 : ℚ) < 2 by norm_num)).trans h.accuracy
  rw [Rat.cast_ofNat] at q
  simp only [rhs, jacobian, Point.real, Rows.real, Rows.act, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_one, Rat.cast_add, Rat.cast_ofNat]
  simp only [messageBits, massDelta, Rat.cast_add] at p
  rw [abs_le] at a p q ⊢
  constructor <;> linarith only [a.1,a.2,p.1,p.2,q.1,q.2,e.total,sq_nonneg ε]

theorem residual :
    Close (rhs b x).real ((jacobian b x).real.act (delta x y)) (2000*ε^2) :=
  ⟨h.first_row e, h.second_row e, h.total_row e⟩

end Nearby

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
