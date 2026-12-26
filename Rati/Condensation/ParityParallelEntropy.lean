/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelLaws

/-!
# One bit of transcript entropy at the separate-message threshold
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J)
  {q : ℝ} {f : I → A} {g : J → B}

/-- The two singleton costs and the joint cost determine the entropy
of the transcript, regardless of the number of symbols used. -/
theorem Tests.entropy (h : Tests x y f g q q) :
    (Axis.table n x y).H (send f g) =
      log 2 - binEntropy n.p + 2 * side n.p q - joint n.p q q := by
  have e := h.costs n x y
  simp only [tableCosts,markCosts,Prod.mk.injEq] at e
  linarith only [e.1,e.2.1,e.2.2]

theorem Tests.information (h : Tests x y f g q q) (i : Bool) :
    let μ := Axis.table n x y
    let H := μ.H (send f g)
    H - (if i then μ.given (send f g) Prod.snd else μ.given (send f g) Prod.fst) -
      (log 2 - binEntropy n.p) = imbalance n q := by
  have e := h.costs n x y
  simp only [tableCosts,markCosts,Prod.mk.injEq] at e
  dsimp only
  cases i <;> simp only [Bool.false_eq_true,↓reduceIte,h.entropy n x y,e.1,e.2.1,imbalance] <;>
    ring

theorem Tests.pinned (h : Tests x y f g (balanced n) (balanced n)) :
    (Axis.table n x y).H (send f g) = log 2 - binEntropy n.p + balancedCost n := by
  rw [h.entropy n x y,balanced_joint,balancedCost]
  ring

/-- At the changeover the balanced pair of binary marks costs
exactly one bit to describe in entropy. -/
theorem Tests.one_bit (h : Tests x y f g (balanced n) (balanced n)) :
    let H := (Axis.table n x y).H (send f g)
    (H < log 2 ↔ threshold.p < n.p) ∧ (H = log 2 ↔ n = threshold) ∧
      (log 2 < H ↔ n.p < threshold.p) := by
  dsimp only
  rw [h.pinned n x y,← (comparison n).1,← (comparison n).2.1,← (comparison n).2.2]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h1 <;> linarith only [h1]

end Rati.Condensation.NoisyParity.Masks.Parallel
