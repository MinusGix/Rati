/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUnitResidual
import Rati.Condensation.ParityFlagSlope

/-!
# Exact supporting prices for two flags

Choose a singleton price to make each of the two successive moves to
the pin stationary at its starting point. Separate concavity turns
these two equalities into a joint comparison, regardless of which
side of the pinned flag each trial flag lies on.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {x y α β : ℝ}

structure Stationary (n : Noise) (x y α β : ℝ) : Prop where
  right : α * (sideSlope n y - pinMass n * markSlope n y) = marginalGain n (pinMass n) y
  left : β * sideSlope n x = marginalGain n y x + α * markCost n y

theorem stationary_exists (h : High n) (hx : Near n x) (hy : Near n y) :
    ∃ α β, Stationary n x y α β := by
  let a := marginalGain n (pinMass n) y / (sideSlope n y - pinMass n * markSlope n y)
  exact ⟨a,(marginalGain n y x + a * markCost n y) / sideSlope n x,
    div_mul_cancel₀ _ (by linarith only [hy.right_slope h]),
    div_mul_cancel₀ _ (by linarith only [(hx.slope h).1])⟩

private theorem zero_outward {f : ℝ → ℝ} {c : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (zero : f x = 0) : Outward f c x := by
  rcases le_total x c with e|e
  · exact Or.inl ⟨x,hx,le_rfl,e,zero.le⟩
  exact Or.inr ⟨x,hx,le_rfl,e,zero.ge⟩

private theorem coefficients (n : Noise) (y : ℝ) :
    sideSlope n y = n.p * binSlope (n.p*(2*y)) + (1-n.p) * binSlope ((1-n.p)*(2*y)) ∧
    markSlope n y = 2*(1-n.p)*binSlope ((1-n.p)*(2*y)) := by
  rw [sideSlope,markSlope,show (1-corr n)*y = n.p*(2*y) by unfold corr; ring,
    show (1+corr n)*y = (1-n.p)*(2*y) by unfold corr; ring]
  unfold corr
  constructor <;> ring

namespace Stationary
variable (p : Stationary n x y α β) (h : High n) (hx : Near n x) (hy : Near n y)
include p h hy

theorem right_zero : slopeR n α (firstMark n (pinScore n)) (2*y) = 0 := by
  have a := p.right
  rw [marginal_eq n ((Near.of_pin n).quarter h) (hy.quarter h),
    (coefficients n y).1,(coefficients n y).2] at a
  rw [pinMass_eq]
  unfold slopeR at *
  linarith only [a]

include hx

theorem left_zero : slopeQ n α β (2*x) (2*y) = 0 := by
  have a := p.left
  rw [marginal_eq n (hy.quarter h) (hx.quarter h),
    ← slopeQ_swap (hx.mark h) (hy.mark h),(coefficients n x).1,markCost_eq] at a
  unfold slopeQ at *
  linarith only [a]

theorem comparison (pa : 0 ≤ α) (pb : 0 ≤ β) :
    0 ≤ joint n.p (2*x) (2*y) - pinScore n +
      α * (Priority.left n.p (2*x) (2*y) - pinScore n) +
      β * (side n.p (2*x) - pinScore n) :=
  h.pin.weighted_lower pa pb (hx.mark h) (hy.mark h)
    (zero_outward (hx.mark h) (p.left_zero h hx hy))
    (zero_outward (hy.mark h) (p.right_zero h hy))

end Stationary

end Rati.Condensation.NoisyParity.Masks.Weak
