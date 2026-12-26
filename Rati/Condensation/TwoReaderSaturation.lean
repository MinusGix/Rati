/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReader

/-!
# When does the shared record determine the optimal private slots?

If both singleton bounds bind, any surplus on either reader is
visible immediately. A binding joint bound also suffices, even
when one reader still has slack.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning

variable {E X S : Type} [Fintype E] {μ : Law E} {x : Bool → E → X} {t : ℝ}

/-- Every reader lies in a block attaining the largest excess. -/
def Saturated (μ : Law E) (x : Bool → E → X) (s : E → S) (t : ℝ) :=
  objective μ x s = t ∧
  ((∀ i, μ.given s (x i) = t) ∨ info μ x + μ.given s (x false) + μ.given s (x true) - μ.H s = t)

/-- It suffices to recognize the shared partitions with budget at most
t and prove saturation on those partitions. The empty slot is free. -/
theorem optimal_of_saturation {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (dec : Decodes x a) {P : Prop}
    (recognize : objective μ x (a Finset.univ) ≤ t → P)
    (pay : P → Saturated μ x (a Finset.univ) t) :
    worst μ x a = t ↔ P ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,x i w)) := by
  constructor
  · intro eq
    have form := recognize ((lower μ dec).trans_eq eq)
    have le := eq.le
    rw [worst,max_le_iff,max_le_iff] at le
    refine ⟨form,fun i => (private_cost μ dec i).2.mp ?_⟩
    rcases (pay form).2 with both|joint
    · refine (private_cost μ dec i).1.antisymm ?_
      rw [both]
      cases i
      · exact le.1.1
      exact le.1.2
    rw [info] at joint
    cases i <;> linarith only [le.2,joint,accounting μ a,
      (private_cost μ dec false).1,(private_cost μ dec true).1]
  rintro ⟨form,priv⟩
  have same (i : Bool) := (private_cost μ dec i).2.mpr (priv i)
  rw [← (pay form).1,worst,objective,same,same,info]
  congr 1
  linarith only [accounting μ a]

end Rati.Condensation.TwoReader
