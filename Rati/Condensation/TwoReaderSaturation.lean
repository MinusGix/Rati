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

section

variable {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}
  {v : ℝ × ℝ × ℝ}

/-- Every private slot is charged by a tight constraint. The budgets
need not be equal and the shared record may be randomized. -/
def BudgetTight (c t : ℝ × ℝ × ℝ) :=
  (c.1 = t.1 ∧ c.2.1 = t.2.1) ∨ c.2.2 = t.2.2

theorem saturated_iff {s : E → S} :
    Saturated μ x s t ↔ maxExcess (sharedCosts μ x s) = t ∧
      BudgetTight (sharedCosts μ x s) (t,t,t) := by
  unfold Saturated BudgetTight
  rw [objective_eq_maxExcess]
  simp only [sharedCosts, Bool.forall_bool]

/-- If each binding budget can grow by at most ε, neither slot
can carry more than ε of uncertainty beyond its raw inputs. -/
theorem BudgetTight.surplus_le (dec : Decodes x a)
    (sat : BudgetTight (sharedCosts μ x (a Finset.univ)) v)
    {ε : ℝ} (b : excesses μ x a ≤ (v.1 + ε, v.2.1 + ε, v.2.2 + ε)) (i : Bool) :
    privateSurplus μ x a i ≤ ε := by
  rw [excesses_eq μ dec] at b
  rcases sat with ⟨l,r⟩|j
  · rw [l,r] at b
    cases i
    · exact le_of_add_le_add_left b.1
    exact le_of_add_le_add_left b.2.1
  have k := b.2.2
  dsimp only at k
  rw [j,add_assoc] at k
  have h := le_of_add_le_add_left k
  cases i
  · exact (le_add_of_nonneg_right (surplus_nonneg μ x a true)).trans h
  exact (le_add_of_nonneg_left (surplus_nonneg μ x a false)).trans h

theorem private_forced (dec : Decodes x a) (b : excesses μ x a ≤ v)
    (sat : BudgetTight (sharedCosts μ x (a Finset.univ)) v) (i : Bool) :
    Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,x i w)) :=
  (surplus_zero μ i).mp ((BudgetTight.surplus_le dec sat (ε := 0) (by simpa using b) i).antisymm
    (surplus_nonneg μ x a i))

/-- When joint cost attains the maximum, it stays maximal for
every decodable pair of slots. The exact penalty is their sum. -/
theorem joint_penalty (dec : Decodes x a)
    (low : maxExcess (sharedCosts μ x (a Finset.univ)) ≤ t)
    (j : (sharedCosts μ x (a Finset.univ)).2.2 = t) :
    worst μ x a = t + privateSurplus μ x a false + privateSurplus μ x a true := by
  rw [worst_eq_maxExcess,excesses_eq μ dec,j,maxExcess]
  have h := maxExcess_le.mp low
  apply max_eq_right
  refine max_le ((add_le_add_left h.1 _).trans
    (le_add_of_nonneg_right (surplus_nonneg μ x a true))) ?_
  exact add_le_add_left (h.2.1.trans (le_add_of_nonneg_right (surplus_nonneg μ x a false))) _

end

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
    exact ⟨form,private_forced dec (maxExcess_le.mp eq.le)
      (saturated_iff.mp (pay form)).2⟩
  rintro ⟨form,priv⟩
  rw [worst_eq_maxExcess,no_surplus μ dec priv]
  exact (pay form).1

end Rati.Condensation.TwoReader
