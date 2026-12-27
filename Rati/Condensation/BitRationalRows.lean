/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitUniform
import Rati.Condensation.BitEnds
import Rati.Condensation.BitRows

/-!
# Every rational channel on an arbitrary common bit
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {Q R : ℤ[X]} {n r a b d : ℕ} {q : ℝ}

/-- Only the target probabilities are required to be rational. -/
def RationalRows {E D : Type} [Fintype D] (K : Channel E D ℝ) :=
  ∀ e d, ∃ q : ℚ, (q : ℝ) = K e d

omit [Fintype E] in
theorem RationalRows.powers [Finite E] (h : RationalRows K)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) (l : IsUnit (eval 0 Q))
    (v : ∀ e d, Value (σ.p true) (K e d)) : RowPowers (base Q) K := by
  choose t w using h
  have a : ∀ᶠ k : ℕ in Filter.atTop, ∀ e d, (t e d).den ∣ base Q ^ k := by
    refine Filter.eventually_all.mpr fun e => Filter.eventually_all.mpr fun d => ?_
    obtain ⟨m,b⟩ := (value_rat_iff i z l (t e d)).mp (by rw [w]; exact v e d)
    exact (Filter.eventually_ge_atTop m).mono fun _ s => b.trans (pow_dvd_pow _ s)
  obtain ⟨m,b⟩ := a.exists
  refine ⟨m,fun e => (commonDen_iff (K e).nonneg (w e)).mpr ?_⟩
  exact Finset.lcm_dvd fun d _ => b e d

/-- With unit endpoints, even a single free inspection of a rational
channel gives a positive fraction, whether or not the bit copies itself. -/
theorem rational_bit_one_iff (h : RationalRows K) (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    (∃ m : ℕ, ExactCode μ x K (m + 1) 1 0) ↔
      directPrice μ x K = 0 ∧ RowPowers (base Q) K := by
  constructor
  · intro a
    obtain ⟨v,t⟩ := (bit_one_iff u read common i z l r).mp a
    exact ⟨v,h.powers i z l fun e d => (t e d).value⟩
  rintro ⟨v,m,b⟩
  have a := uniform_of_den (base_pos i z) i z l r (base_unit l)
  exact (free_of_rows u read common a (base_pos i z) v b).orders.one

/-- A complete test for all rational rows on an arbitrary shared bit.
If the endpoints fail, only a free full letter can recur. -/
theorem rational_bit_orders_iff (h : RationalRows K) (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    FreeOrders (ExactCode μ x K) ↔ ExactCode μ x K 1 1 0 ∨
      (directPrice μ x K = 0 ∧ ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧
        IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) ∧ RowPowers (base Q) K) := by
  constructor
  · intro a
    by_cases w : ExactCode μ x K 1 1 0
    · exact Or.inl w
    obtain ⟨Q,i,z,l,r⟩ := a.endpoints u read common w
    exact Or.inr ⟨a.direct,Q,i,z,l,r,
      ((rational_bit_one_iff h u read common i z l r).mp a.one).2⟩
  rintro (a | ⟨v,Q,i,z,l,r,m,b⟩)
  · exact fun r => ⟨1,r+1,zero_lt_one,Nat.lt_succ_self _,a.one_full _ _⟩
  have g := uniform_of_den (base_pos i z) i z l r (base_unit l)
  exact (free_of_rows u read common g (base_pos i z) v b).orders

theorem rational_bit_fraction_iff (h : RationalRows K) (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ FreeOrders (ExactCode μ x K) := by
  refine ⟨FreeFraction.orders,fun a => ?_⟩
  rcases (rational_bit_orders_iff h u read common).mp a with
    w | ⟨v,Q,i,z,l,r,m,b⟩
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => w.one_full _ _⟩
  have g := uniform_of_den (base_pos i z) i z l r (base_unit l)
  exact free_of_rows u read common g (base_pos i z) v b

end Rati.Condensation.TwoReader.Experiment
