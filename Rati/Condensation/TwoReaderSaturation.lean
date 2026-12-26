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

/-- Equal singleton costs guarantee saturation, including when the
joint cost alone is binding. -/
theorem Saturated.of_equal {s : E → S} (eq : objective μ x s = t)
    (same : μ.given s (x false) = μ.given s (x true)) : Saturated μ x s t := by
  refine ⟨eq,?_⟩
  rw [objective,same,max_self] at eq
  rcases max_choice (μ.given s (x true))
    (info μ x + μ.given s (x true) + μ.given s (x true) - μ.H s) with a|b
  · have h := a.symm.trans eq
    left
    rintro (_|_)
    · exact same.trans h
    exact h
  exact .inr (by rw [same]; exact b.symm.trans eq)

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
    have le := (worst_le_iff μ dec t).mp eq.le
    simp only [sharedCosts] at le
    refine ⟨form,fun i => (surplus_zero μ i).mp ?_⟩
    have h (j) := surplus_nonneg μ x a j
    rcases (pay form).2 with both|joint
    · rw [both,both,sub_self] at le
      cases i
      · exact le.1.antisymm (h _)
      exact le.2.1.antisymm (h _)
    rw [joint,sub_self] at le
    cases i <;> linarith only [le.2.2,h false,h true]
  rintro ⟨form,priv⟩
  rw [worst_eq_maxExcess,no_surplus μ dec priv]
  exact (pay form).1

end Rati.Condensation.TwoReader
