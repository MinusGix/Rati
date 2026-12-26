/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagAnchor
import Rati.Condensation.ParityFlagRefined

/-!
# The cell prices telescope to the three priority costs

Use the binary row payment itself to set the price of the opposite
marked report. The split term vanishes exactly at the priority
assignment. The silent tangent cancels the common linear term.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority

variable {p r x y K τ U : ℝ} {A B : Side} {n : Noise}

/-- A full row earns exactly its quoted lower bound and the two quiet
tests touch the payment curve at the marked width. -/
structure Touch (p K x r : ℝ) (A : Side) : Prop where
  price : A.lower = p * A.off + (1 - p) * A.on
  off : 2 * p * x * (K + log (2 * p) + A.off) = payment r (2 * p * x)
  on : 2 * (1 - p) * x * (K + log (2 * (1 - p)) + A.on) = payment r (2 * (1 - p) * x)

private theorem cancel_log {g v : ℝ}
    (h : g * x * (K + log g + v) = payment r (g * x)) :
    g * x * v = (1 + r) * binEntropy (g * x) - g * negMulLog x - g * x * K := by
  have e := binEntropy_eq_negMulLog_add_negMulLog_one_sub (g*x)
  rw [negMulLog_mul g x,show negMulLog g = -g * log g by rfl] at e
  unfold payment at h
  linarith only [h,e]

theorem Touch.average (h : Touch p K x r A) :
    x * A.lower = (1 + r) * side p (2 * x) - negMulLog x - x * K := by
  rw [h.price,side,show p*(2*x) = 2*p*x by ring,show (1-p)*(2*x) = 2*(1-p)*x by ring]
  linarith only [cancel_log h.off,cancel_log h.on]

private theorem collision (ax : Touch p K x B.rate A) (ay : Touch p K y A.rate B)
    (fee : x * τ = B.rate * binEntropy (2 * (1 - p) * x))
    (price : 2 * (1 - p) * (K + log (2 * (1 - p)) + A.on + B.on) = U + τ) :
    x * y * U = y * negMulLog (1 - 2 * (1 - p) * x) +
      x * (1 + A.rate) * binEntropy (2 * (1 - p) * y) -
      2 * (1 - p) * x * negMulLog y - 2 * (1 - p) * x * y * K := by
  have a := ax.on
  unfold payment at a
  linarith only [congrArg (y * ·) a,congrArg (x * ·) (cancel_log ay.on),
    congrArg (y * ·) fee,congrArg (x * y * ·) price]

/-- Probability of silence for two aligned local flags. -/
def silence (p x y : ℝ) := 1 - x - y + 2 * (1 - p) * x * y

private theorem split_message :
    entropy p (2 * x) (2 * y) =
      negMulLog x + (1 - 2 * (1 - p) * x) * negMulLog y +
        y * negMulLog (1 - 2 * (1 - p) * x) + negMulLog (silence p x y) := by
  rw [Priority.entropy,show 2*x/2=x by ring,
    show second p (2*x) (2*y) = (1-2*(1-p)*x)*y by unfold second; ring,
    show 1-x-(1-2*(1-p)*x)*y = silence p x y by unfold silence; ring,
    negMulLog_mul]
  ring

private theorem split_follow :
    Priority.left p (2*x) (2*y) = side p (2*y) - x * binEntropy (2 * (1-p) * y) := by
  rw [Priority.left,side,show (1-p)*(2*y) = 2*(1-p)*y by ring]
  ring

/-- Exact identity before any estimates on the prices. -/
theorem telescope (ax : Touch n.p K x B.rate A) (ay : Touch n.p K y A.rate B)
    (fee : x * τ = B.rate * binEntropy (2 * (1 - n.p) * x))
    (price : 2 * (1 - n.p) * (K + log (2 * (1 - n.p)) + A.on + B.on) = U + τ)
    (tangent : K = 1 + log (silence n.p x y)) :
    information n + (K - silence n.p x y) + x * A.lower + y * B.lower - x * y * U =
      weighted n A.rate B.rate (2 * x) (2 * y) := by
  have u : negMulLog (silence n.p x y) = silence n.p x y * (1 - K) := by
    rw [negMulLog,tangent]
    ring
  rw [ax.average,ay.average,collision ax ay fee price,weighted,Priority.joint,
    split_message,split_follow,u,information,silence]
  ring

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
