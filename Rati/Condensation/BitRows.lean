/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitValues
import Rati.Condensation.BitCopy
import Rati.Condensation.RepeatOrders
import Rati.Condensation.RowSampling

/-!
# Deciding all channels for a copyable bit
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {Q R : ℤ[X]} {n r : ℕ} {q : ℝ}

omit [Fintype E] in
theorem positive_rows [Finite E] (σ : Law Bool)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    (a : ∀ e d, PositiveValue Q (σ.p true) (K e d)) :
    ∃ m : ℕ, ∀ e, ∃ f : (Fin m → Bool) → D, (σ.iid m).mass f = (K e : D → ℝ) :=
  (Filter.eventually_all.mpr fun e => draw_values i z l r (K e).sum_eq_one (a e)).exists

/-- For a source with unit endpoints, sampling every row is a test
on its individual entries, even for large label alphabets. -/
theorem bit_one_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    (∃ m : ℕ, ExactCode μ x K (m + 1) 1 0) ↔
      directPrice μ x K = 0 ∧ ∀ e d, PositiveValue Q (σ.p true) (K e d) := by
  rw [one_iff_rows u read common]
  refine and_congr_right fun _ => ⟨?_,positive_rows σ i z l r⟩
  rintro ⟨_,h⟩ e d
  obtain ⟨f,b⟩ := h e
  rw [← congrFun b d]
  exact mass_positive σ Q f d

/-- With the derivative test as well, the same condition is
necessary and sufficient for arbitrarily high orders. -/
theorem passing_orders_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) (a : Passes Q) :
    FreeOrders (ExactCode μ x K) ↔
      directPrice μ x K = 0 ∧ ∀ e d, PositiveValue Q (σ.p true) (K e d) :=
  (repeat_iff_one u read common (copy_orders_iff.mp ((bit_irreducible_iff i z).mpr a))).trans
    (bit_one_iff u read common i z a.left a.right)

theorem orders_via_bit (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (v : directPrice μ x K = 0)
    {τ : Law Bool} {f : (Fin n → Bool) → Bool} (g : (σ.iid n).Push τ f)
    (i : Irreducible Q) (z : aeval (τ.p true) Q = 0) (a : Passes Q)
    (h : ∀ e d, PositiveValue Q (τ.p true) (K e d)) : FreeOrders (ExactCode μ x K) := by
  obtain ⟨m,b⟩ := positive_rows τ i z a.left a.right h
  exact orders_of_sampling u read common v g
    (copy_orders_iff.mp ((bit_irreducible_iff i z).mpr a)) b

end Rati.Condensation.TwoReader.Experiment
