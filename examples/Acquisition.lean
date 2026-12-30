/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Acquisition

/-!
# Checks for the hidden-target runs of examples/acquisition.py

The uniform and skewed rows use the same coordinate offers. The latter
put half of demand on the first basis vector and spread half uniformly.
-/

namespace AcquisitionExamples

open Rati.Bridge.Acquisition Rati.Condensation.ConceptTransfer

#guard net 0 abstain = 0
#guard net 0 seven = 0
#guard net 0 full = 7/64
#guard net (1/2) focus = 97/1024
#guard net (1/2) seven = 1/16
#guard net (1/2) full = 7/64

example : Optimal 0 8 abstain ∧ Optimal 0 8 seven ∧ Optimal 0 9 full := by
  exact ⟨(uniform_abstain 8).mpr le_rfl,
    (at_eight (a := 0) le_rfl (by norm_num)).1.mpr (by norm_num),
    (at_nine (a := 0) le_rfl (by norm_num)).1.mpr (by norm_num)⟩

/-- At cap eight, no way of reacting to observed labels beats buying the
anchor and first comparison when half of the demand is concentrated. -/
example (policy : Rule Vector8 → Bit → Plan) (budget : ∀ θ b, (policy θ b).count ≤ 8)
    (θ : Rule Vector8) (b : Bit) :
    score (1/2) (policy θ b) θ b ≤ 97/1024 := by
  have best := (at_eight (a := 1/2) (by norm_num) (by norm_num)).2.1.mpr (by norm_num)
  apply (best.beats_policy policy budget θ b).trans
  rw [← net_eq, net_focus]
  norm_num

example : Optimal (1/2) 9 full :=
  (at_nine (a := 1/2) (by norm_num) (by norm_num)).1.mpr (by norm_num)

end AcquisitionExamples
