/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReader

/-!
# The two-reader objective depends only on the shared partition

Renaming labels or restricting a shared record to its image preserves
both conditional entropies and the joint cost.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning

variable {E X S T : Type} [Fintype E] (ρ : Law E) (x : Bool → E → X)
    {s : E → S} {t : E → T}

theorem objective_congr (same : ∀ a b, s a = s b ↔ t a = t b) :
    objective ρ x s = objective ρ x t := by
  have c (i : Bool) : ρ.given s (x i) = ρ.given t (x i) :=
    congrArg (· - ρ.H (x i)) (ρ.H_congr (by simp [same]))
  rw [objective,objective,c,c,ρ.H_congr same]

theorem objective_range (s : E → S) :
    objective ρ x s = objective ρ x (Set.rangeFactorization s) :=
  objective_congr ρ x (by simp [Set.rangeFactorization])

end Rati.Condensation.TwoReader
