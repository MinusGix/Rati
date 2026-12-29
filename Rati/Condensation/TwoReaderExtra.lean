/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.TwoReader
import Rati.Condensation.Correspondence
import Rati.Condensation.ConditionalCharge
import Rati.Condensation.WordCover

/-!
# What does a refinement cost?

When the new shared record determines the old one, each of the
three charges rises by at most the increase in shared entropy.
-/

noncomputable section
namespace Rati.Condensation.TwoReader

variable {E X S T : Type} [Fintype E] (μ : Law E) (x : Bool → E → X)

theorem refinement_cost {s : E → S} {t : E → T} (h : Function.FactorsThrough s t) :
    objective μ x t ≤ objective μ x s + (μ.H t - μ.H s) := by
  have he (i : Bool) : μ.given t (x i) ≤ μ.given s (x i) + (μ.H t - μ.H s) := by
    linarith only [μ.given_swap s (x i), μ.given_swap t (x i), μ.given_le (x i) h]
  rw [objective,objective,← max_add_add_right,← max_add_add_right]
  refine max_le_max (max_le_max (he _) (he _)) ?_
  linarith only [he false, he true]

theorem extra_record (s : E → S) (t : E → T) :
    objective μ x (fun w => (s w,t w)) ≤ objective μ x s + μ.H t := by
  refine (refinement_cost μ x (s:=s) (t:=fun w => (s w,t w))
    (fun _ _ h => (Prod.mk.inj h).1)).trans (add_le_add_right ?_ _)
  linarith only [μ.H_pair_le s t]

end Rati.Condensation.TwoReader
