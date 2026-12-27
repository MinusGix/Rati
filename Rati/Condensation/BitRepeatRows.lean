/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitOrderRows
import Rati.Condensation.BitEnds
import Rati.Condensation.BitRepeatValue

/-!
# All repeatable channels on an arbitrary common bit
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ} {Q : ℤ[X]}

theorem bit_repeat_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) :
    FreeOrders (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ∀ e d, RepeatValue Q (σ.p true) (K e d) := by
  simp only [bit_all_orders_iff u read common i z l b,repeat_value_iff i z l]

/-- An arbitrary common bit, arbitrary finite label alphabet, arbitrary
real row probabilities. The test on the right has no word lengths or
inspection orders. It includes deterministic labels and zero entries. -/
theorem bit_channel_orders_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeOrders (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ((¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨
        ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧
          IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) ∧
          ∀ e d, RepeatValue Q (σ.p true) (K e d)) := by
  constructor
  · intro h
    refine ⟨h.direct,?_⟩
    by_cases a : ExactCode μ x K 1 1 0
    · exact Or.inl (a.no_split u read common)
    obtain ⟨Q,i,z,l,b⟩ := h.endpoints u read common a
    exact Or.inr ⟨Q,i,z,l,b,((bit_repeat_iff u read common i z l b).mp h).2⟩
  rintro ⟨v,a|⟨Q,i,z,l,b,c⟩⟩
  · exact fun r => ⟨1,r+1,zero_lt_one,Nat.lt_succ_self _,(full_of_no_split v a).one_full _ _⟩
  exact (bit_repeat_iff u read common i z l b).mpr ⟨v,c⟩

end Rati.Condensation.TwoReader.Experiment
