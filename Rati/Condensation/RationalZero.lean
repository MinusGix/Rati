/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChannelRows
import Rati.Condensation.WeightTest
import Rati.Condensation.BiasedZero

/-!
# Complete zero-cost criterion for rational common parts

Unbounded inspection orders are equivalent to a positive
fraction. In addition to decision equivalence there is exactly
one arithmetic test on the channel rows.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {N : ℕ} {W : J → ℕ}

/-- Each transition probability has denominator dividing a
power of the given base. The exponent is common to all rows. -/
def RowPowers (M : ℕ) (K : Channel E D ℝ) :=
  ∃ m : ℕ, ∀ e, HasDenominator (M ^ m) (K e)

private theorem test_one {m : ℕ}
    (a : ExactCode μ x K (m + 1) 1 0) (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (s : HasDenominator N σ.p) :
    directPrice μ x K = 0 ∧ ∀ e, HasDenominator (N ^ m) (K e) := by
  have v := exact_on_id.mpr a
  exact ⟨v.shared_zero le_rfl (Nat.succ_pos _) read common (fun _ _ _ e => e) le_rfl,
    v.row_counts u read common (fun _ _ _ e => e) le_rfl s⟩

theorem FreeOrders.one {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ}
    (h : FreeOrders (ExactCode μ x K)) :
    ∃ m : ℕ, ExactCode μ x K (m + 1) 1 0 := by
  obtain ⟨n,r,l,p,v⟩ := h 0
  cases n with
  | zero => omega
  | succ n => exact ⟨n,v.mono le_rfl p⟩

/-- When all primes have at least two surviving weights,
a single free inspection suffices. -/
theorem two_weights_one_iff (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (s : ∀ y, (W y : ℝ) = N * σ.p y) (l : 0 < N) (a : TwoWeights W) :
    FreeFraction (ExactCode μ x K) ↔ ∃ m : ℕ, ExactCode μ x K (m + 1) 1 0 := by
  refine ⟨fun h => h.orders.one,?_⟩
  rintro ⟨m,k⟩
  have v := test_one k u read common (fun i => ⟨W i,s i⟩ : HasDenominator N σ.p)
  exact free_of_rows u read common (draws_uniform s l a) l v.1 v.2

section
variable [DecidableEq J]

theorem FreeOrders.rational (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (s : ∀ y, (W y : ℝ) = N * σ.p y) (c : Allocation.Primitive W)
    (h : FreeOrders (ExactCode μ x K)) :
    directPrice μ x K = 0 ∧ RowPowers (rowBase N W) K := by
  have p : HasDenominator N σ.p := fun i => ⟨W i,s i⟩
  unfold rowBase
  split
  · obtain ⟨m,b⟩ := h.one
    obtain ⟨v,d⟩ := test_one b u read common p
    exact ⟨v,m,d⟩
  rename_i no
  obtain ⟨b,a,i,o,v⟩ := exceptional_weight c (mt pairGcd_iff.mpr no)
  have y := (bounded_orders_iff u read common s (i.coprime_iff_not_dvd.mpr o) v i.one_lt).mp h
  obtain ⟨e,d⟩ := test_one (m := 0) y u read common p
  exact ⟨e,0,by simpa using d⟩

theorem rational_fraction_iff (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (s : ∀ y, (W y : ℝ) = N * σ.p y) (l : 0 < N) (c : Allocation.Primitive W) :
    FreeFraction (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧ RowPowers (rowBase N W) K := by
  refine ⟨fun h => h.orders.rational u read common s c,?_⟩
  rintro ⟨e,m,p⟩
  exact free_of_rows u read common (draw_base s l) (rowBase_pos _ l) e p

omit [DecidableEq J] in
theorem rational_orders_iff (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (s : ∀ y, (W y : ℝ) = N * σ.p y) (l : 0 < N) (c : Allocation.Primitive W) :
    FreeOrders (ExactCode μ x K) ↔ FreeFraction (ExactCode μ x K) :=
  by
    classical
    exact ⟨fun h => (rational_fraction_iff u read common s l c).mpr
      (h.rational u read common s c),FreeFraction.orders⟩

end

end Rati.Condensation.TwoReader.Experiment
