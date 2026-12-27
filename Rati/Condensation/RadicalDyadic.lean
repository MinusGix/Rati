/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalRows

/-!
# The exact dyadic alternative for odd degrees
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {Q R : ℤ[X]} {n r a b d : ℕ} {q : ℝ}

omit [Fintype E] in
/-- The finitely many individual dyadic denominators can be
replaced by one power of two for the entire channel. -/
theorem dyadic_rows [Finite E] (K : Channel E D ℝ) :
    (∀ e y, Value (1 / 2) (K e y)) ↔ RowPowers 2 K := by
  constructor
  · intro h
    have a : ∀ᶠ k : ℕ in Filter.atTop, ∀ e y, ∃ n : ℕ, (n : ℝ) = (↑(2 ^ k : ℕ)) * K e y := by
      refine Filter.eventually_all.mpr fun e => Filter.eventually_all.mpr fun y => ?_
      obtain ⟨m,n,v⟩ := (half_value ((K e).nonneg y)).mp (h e y)
      refine (Filter.eventually_ge_atTop m).mono fun k l => ?_
      obtain ⟨c,b⟩ := (pow_dvd_pow 2 l : (2 : ℕ)^m ∣ 2^k)
      refine ⟨c*n,?_⟩
      rw [b,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,v]
      ring
    exact a.exists
  rintro ⟨m,t⟩ e y
  obtain ⟨n,v⟩ := t e y
  exact (half_value ((K e).nonneg y)).mpr ⟨m,n,by simpa using v⟩

theorem odd_half_orders_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (o : Odd b) (h : σ.p true ^ b = 1 / 2) :
    FreeOrders (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧ RowPowers 2 K := by
  rw [half_rows_iff (a := 0) u read common o (by simpa using h),h,dyadic_rows]

/-- For odd radicals of one half, exactly the dyadic labels are
repeatable. Every repeatable experiment even works at a fixed fraction. -/
theorem odd_half_fraction_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (o : Odd b) (h : σ.p true ^ b = 1 / 2) :
    FreeFraction (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧ RowPowers 2 K := by
  refine ⟨fun a => (odd_half_orders_iff u read common o h).mp a.orders,?_⟩
  rintro ⟨v,m,p⟩
  exact free_of_rows u read common (half_draw o.pos h) (by decide) v p

end Rati.Condensation.TwoReader.Experiment
