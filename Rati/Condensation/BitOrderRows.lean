/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitOrderDraw
import Rati.Condensation.RowOrder

/-!
# A single test for every finite inspection order on a common bit
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly Filter
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ} {Q : ℤ[X]} {r : ℕ}

/-- The finite-order test on a common bit with unit endpoints. A row
entry must have an integer representative whose derivative is divisible
by the rth power of the minimal relation. The same test applies to
every entry, even if labels and probabilities vary with the state. -/
theorem bit_order_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) :
    (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n (r + 1) 0) ↔
      directPrice μ x K = 0 ∧ ∀ e d, OrderValue Q (σ.p true) r (K e d) := by
  rw [order_iff_rows u read common]
  refine and_congr_right fun _ => ⟨?_,fun h => ?_⟩
  · rintro ⟨m,g⟩ e
    obtain ⟨_,a⟩ := g e
    exact row_order_value i z a
  exact (eventually_all.mpr fun e => order_draw_eventually i z l b (K e).sum_eq_one (h e)).exists

theorem bit_order_tag_iff {κ : Law D}
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) :
    (∃ n : ℕ, 0 < n ∧ Supplies σ κ n (r + 1)) ↔
      ∀ d, OrderValue Q (σ.p true) r (κ.p d) :=
  supply_order_iff.trans (order_draw_iff i z l b κ.p.sum_eq_one)

theorem bit_all_orders_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) :
    FreeOrders (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ∀ e d r, OrderValue Q (σ.p true) r (K e d) := by
  constructor
  · intro h
    have a (r : ℕ) := (bit_order_iff (K := K) (r := r) u read common i z l b).mp
      ((free_order_eventually_iff (Nat.succ_pos _)).mp
        (free_orders_eventually_iff.mp h (r+1)))
    exact ⟨(a 0).1,fun e d r => (a r).2 e d⟩
  rintro ⟨v,h⟩ r
  obtain ⟨n,y,c⟩ := (bit_order_iff (r := r) u read common i z l b).mpr
    ⟨v,fun e d => h e d r⟩
  exact ⟨n,r + 1,y,Nat.lt_succ_self _,c⟩

end Rati.Condensation.TwoReader.Experiment
