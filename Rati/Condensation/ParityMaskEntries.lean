/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMasks

/-!
# Noisy parity on a fixed grid of mask weights
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Table
open Set

variable {P Q : Type}

/-- Work in fixed ambient alphabets. Only the positive rows will be
used in the probabilistic interpretation. -/
def entries (p : ℝ) (a : P → ℝ) (b : Q → ℝ) (x : World P Q) : ℝ :=
  ((if x.1.1 = x.2.1 then 1 - p else p) / 2) * a x.1.2 * b x.2.2

theorem continuous_entries :
    Continuous (fun z : ℝ × (P → ℝ) × (Q → ℝ) => entries z.1 z.2.1 z.2.2) := by
  apply continuous_pi
  intro x
  unfold entries
  split <;> fun_prop

end Rati.Condensation.NoisyParity.Masks.Table
