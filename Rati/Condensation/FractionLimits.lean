/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FreeApproximation

/-!
# The entrywise closure of the free channels

For a common source that supplies any nonconstant repeatable bit,
the closure consists of every channel of direct price zero.
Otherwise only deterministic channels of direct price zero occur.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}

/-- Each approximant has its own positive inspection fraction.
The finite source and the output alphabet stay fixed. -/
def FractionLimit (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ L : Channel E D ℝ, FreeFraction (ExactCode μ x L) ∧
    ∀ i d, |L i d - K i d| < ε

theorem FractionLimit.direct (a : FractionLimit μ x K) : directPrice μ x K = 0 := by
  obtain ⟨_,c,_⟩ := a 1 zero_lt_one
  refine direct_rows_iff.mpr ⟨(direct_rows_iff.mp c.orders.direct).1,fun i k d => ⟨?_,?_⟩⟩
  · intro e
    by_contra b
    obtain ⟨L,h,t⟩ := a _ (half_pos (abs_pos.mpr (sub_ne_zero.mpr b)))
    have y := ((direct_rows_iff.mp h.orders.direct).2 i k d).1 e
    have u := abs_lt.mp (t i d)
    have v := abs_lt.mp (t k d)
    rcases le_total (K i d) (K k d) with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)] at u v
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at u v
    linarith
  intro p q
  obtain ⟨L,h,t⟩ := a _ (lt_min p q)
  refine ((direct_rows_iff.mp h.orders.direct).2 i k d).2 ?_ ?_
  · linarith [(abs_lt.mp (t i d)).1,min_le_left (K i d) (K k d)]
  linarith [(abs_lt.mp (t k d)).1,min_le_right (K i d) (K k d)]

theorem fraction_limit_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FractionLimit μ x K ↔ directPrice μ x K = 0 ∧
      ((¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨ (splitValues σ).Nonempty) := by
  refine ⟨fun a => ⟨a.direct,or_iff_not_imp_left.mpr fun b => ?_⟩,?_⟩
  · obtain ⟨i,d,l,r⟩ := not_not.mp b
    obtain ⟨L,h,t⟩ := a _ (lt_min l (sub_pos.mpr r))
    refine ⟨L i d,⟨?_,?_⟩,h.orders.recurring u read common i d⟩
    · linarith [(abs_lt.mp (t i d)).1,min_le_left (K i d) (1-K i d)]
    linarith [(abs_lt.mp (t i d)).2,min_le_right (K i d) (1-K i d)]
  rintro ⟨p,w|a⟩ ε e
  · exact ⟨K,⟨1,zero_lt_one,fun _ _ _ _ => (full_of_no_split p w).one_full _ _⟩,
      fun _ _ => by simpa using e⟩
  obtain ⟨L,h,_,t⟩ := approximate_fraction u read common a p e
  exact ⟨L,h,fun i d => (t i d).2⟩

end Rati.Condensation.TwoReader.Experiment
