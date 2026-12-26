/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRecognition

/-!
# Recover the hidden bits from uniformly perturbed ratios
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- An arbitrary real estimate of the likelihood ratio table. Row
and column indices can come from different worlds. -/
abbrev Ratios (E : Type) := E → E → ℝ

def inferBits (a : Ratios E) (r w : E) : Bool × Bool :=
  (decide (1 < a w r),decide (decide (1 < a r w) = decide (1 < a r r)))

def inferNoise (a : Ratios E) (r : E) := (1 - |a r r - 1|) / 2

namespace Experiment
variable (e : Experiment n μ x b)
include e

theorem margin (w v : E) : |μ.likelihood (x false) (x true) w v - 1| = 1 - 2 * n.p := by
  rw [e.ratio,cell]
  split
  · rw [abs_of_pos (by linarith only [n.small])]; ring
  rw [abs_of_neg (by linarith only [n.small])]
  ring

/-- Estimating p requires only one cell. No small-error hypothesis. -/
theorem noise_error (a : Ratios E) (r : E) :
    |inferNoise a r - n.p| ≤ |a r r - μ.likelihood (x false) (x true) r r| / 2 := by
  have t := abs_abs_sub_abs_le_abs_sub (a r r - 1) (μ.likelihood (x false) (x true) r r - 1)
  rw [e.margin,sub_sub_sub_cancel_right] at t
  unfold inferNoise
  rw [abs_le] at t ⊢
  constructor <;> linarith only [t.1,t.2]

theorem sign_of_close {w v : E} {y : ℝ}
    (h : |y - μ.likelihood (x false) (x true) w v| < 1 - 2 * n.p) :
    decide (1 < y) = above μ x w v := by
  apply decide_eq_decide.mpr
  rw [abs_lt,e.ratio,cell] at h
  rw [e.ratio,cell]
  split <;> split at h <;> first | contradiction | constructor <;> intro t <;> linarith [n.small]

/-- Only the reference row and column have to clear the margin. -/
theorem robust (a : Ratios E) (r : E)
    (h : ∀ w v, w = r ∨ v = r →
      |a w v - μ.likelihood (x false) (x true) w v| < 1 - 2 * n.p) (w : E) :
    inferBits a r w = orientBy (b r).2 (b w) := by
  rw [← e.recovered r w,inferBits,e.sign_of_close (h w r (Or.inr rfl)),
    e.sign_of_close (h r w (Or.inl rfl)),e.sign_of_close (h r r (Or.inl rfl))]
  rfl

end Experiment

end Rati.Condensation.NoisyParity.Refined
