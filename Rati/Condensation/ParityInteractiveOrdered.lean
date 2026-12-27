/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveModel
import Rati.Condensation.ParityDialogueTests

/-!
# Ordered tests on prescribed laws in either direction
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority TwoReader

open Local

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
  {n : Noise} {q r : ℝ} {d : ℕ}

/-- Send an ordered mark pair on the original reports, in either direction. -/
theorem send_ordered (k : 2 ≤ d)
    (h : (Weak.HasEvent μ q ∧ Weak.HasEvent ν r) ∨
         (Weak.HasEvent ν q ∧ Weak.HasEvent μ r)) :
    ∃ z ∈ (protocol d).available n μ ν, maxExcess z = Priority.cost n.p q r := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨_,Protocol.monotone (P := Dialogue.protocol)
      (fun e => (exchange e).mono k) (Dialogue.marks n a b),rfl⟩
  obtain ⟨u,l⟩ := a
  obtain ⟨v,h⟩ := b
  let s := priority u v
  have o := Dialogue.priority_ordered l h
  refine ⟨_,(protocol d).sent n μ ν (s ∘ Prod.swap)
    ⟨_,_,(marked o).swap.mono k,fun _ _ => Iff.rfl⟩,?_⟩
  exact (Axis.cost_swap n _ _ s).trans (congrArg maxExcess (o.costs n _ _))

end Rati.Condensation.NoisyParity.Masks.Interactive
