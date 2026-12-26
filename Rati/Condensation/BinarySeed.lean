/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SmallSeed

/-!
# A small independent seed for a binary base

One report probability per bit is redundant. Preserve the remaining
probabilities and total mass, giving a seed with at most one fewer
value than the number of reports.
-/

noncomputable section
namespace Rati.Condensation.Law
variable {I : Type} [Fintype I] {α : Law Bool} {μ : Law I} {π : I → Bool}

theorem Push.binary_seed (push : μ.Push α π) :
    ∃ (U : Type) (_ : Fintype U) (ν : Law U) (read : Bool × U → I),
      (α.prod ν).Push μ read ∧ (∀ w, π (read w) = w.1) ∧ Fintype.card U + 1 ≤ Fintype.card I := by
  obtain ⟨U,inst,ν,read,law,same,limit⟩ := push.small_seed
  refine ⟨U,inst,ν,read,law,same,?_⟩
  rw [Fintype.card_bool] at limit
  omega

end Rati.Condensation.Law
