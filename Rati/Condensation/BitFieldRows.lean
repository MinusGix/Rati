/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitPrimeField
import Rati.Condensation.BitRepeatRows
import Rati.Condensation.BitRationalRows

/-!
# One repeatable field for all channels on a bit
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ} {Q : ℤ[X]}

/-- Repeating a finite channel is equivalent to sampling it once
with every entry belonging to the same source-dependent subfield. -/
theorem bit_repeat_field_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) :
    FreeOrders (ExactCode μ x K) ↔
      (∃ m, ExactCode μ x K (m + 1) 1 0) ∧ ∀ e d, K e d ∈ repeatField (σ.p true) := by
  rw [bit_repeat_iff u read common i z l b,bit_one_iff u read common i z l b]
  simp only [repeat_iff_field i z l,forall_and,and_assoc]

/-- Prime degree and a failed slope test force the *output*
probabilities of every repeatable finite channel to be rational. -/
theorem FreeOrders.prime_rational (a : FreeOrders (ExactCode μ x K))
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q))
    (g : Nat.Prime Q.natDegree) (h : ¬IsCoprime Q (derivative Q)) :
    RationalRows K :=
  fun e d => RepeatValue.rational i z l g h
    (((bit_repeat_iff u read common i z l b).mp a).2 e d)

/-- For such a source the unbounded and positive-fraction tests
agree for all finite targets, including arbitrary real channels. -/
theorem prime_fraction_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q))
    (g : Nat.Prime Q.natDegree) (h : ¬IsCoprime Q (derivative Q)) :
    FreeFraction (ExactCode μ x K) ↔ FreeOrders (ExactCode μ x K) :=
  ⟨FreeFraction.orders,fun a => (rational_bit_fraction_iff
    (a.prime_rational u read common i z l b g h) u read common).mpr a⟩

theorem prime_orders_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q))
    (g : Nat.Prime Q.natDegree) (h : ¬IsCoprime Q (derivative Q)) :
    FreeOrders (ExactCode μ x K) ↔
      directPrice μ x K = 0 ∧ RowPowers (base Q) K := by
  constructor
  · intro a
    exact (rational_bit_one_iff (a.prime_rational u read common i z l b g h)
      u read common i z l b).mp a.one
  rintro ⟨v,m,c⟩
  exact (free_of_rows u read common (uniform_of_den (base_pos i z) i z l b (base_unit l))
    (base_pos i z) v c).orders

end Rati.Condensation.TwoReader.Experiment
