/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderMinimum
import Rati.Condensation.ContinuousMinimum

/-!
# Refining reports at fixed mutual information

The old shared label can be used unchanged, and both conditional
entropies can only fall.
-/

noncomputable section
namespace Rati.Condensation
open Set

namespace TwoReader

variable {E D X Z : Type} [Fintype E] [Fintype D]
  {μ : Law E} {ν : Law D} {π : D → E} {x : Bool → E → X}

theorem info_pull (push : ν.Push μ π) (x : Bool → E → X) :
    info ν (fun i => x i ∘ π) = info μ x := by
  rw [info,info,push.H,push.H,push.joint]

/-- Finer reports give a better or equal minimum as long as their
mutual information does not increase. The coarse and fine systems
may live on different spaces. -/
theorem best_of_refinement {y : Bool → D → Z} (push : ν.Push μ π)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ π) (y i))
    (le : info ν y ≤ info μ x) :
    ν.bestExcess y ≤ μ.bestExcess x := by
  rw [← push.bestExcess x]
  obtain ⟨F,inst,ρ,p,S,s,_,h,_,eq⟩ := minimum ν (fun i => x i ∘ π)
  refine (best_le h (raw_decodes (fun i => y i ∘ p) s)).trans ?_
  have side (i) : ρ.given s (y i ∘ p) ≤ ρ.given s ((x i ∘ π) ∘ p) :=
    ρ.given_le _ fun _ _ e => reads i e
  rw [← eq,raw_worst,raw_worst,objective,objective,info_pull h,info_pull h,info_pull push]
  exact max_le_max (max_le_max (side _) (side _))
    (sub_le_sub (add_le_add (add_le_add le (side _)) (side _)) le_rfl)

end TwoReader

end Rati.Condensation
