/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DrawCompose
import Rati.Condensation.SupplyOrder
import Rati.Condensation.FreeOrders

/-!
# From one free pair to arbitrarily many simultaneous copies
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E D : Type} [Fintype E] [Fintype D]
    {μ : Law E} {κ : Law D} {n m k r : ℕ}

open Filter


theorem Supplies.mono (h : Supplies μ κ n r) (b : k ≤ r) : Supplies μ κ n k := by
  obtain ⟨f, h⟩ := h
  exact ⟨f, fun _ _ i e => h i (e.trans b)⟩

/-- One isolated copy suffices to supply any fixed block
of new copies, through every order that is a power of two. -/
theorem power_supply {g : (Fin m → E) → E} (h : IsolatedDraw μ μ 1 g) (k d : ℕ)
    (l : (2 * (k * m ^ d + 1)) ^ 2 ≤ n) : Supplies μ (μ.iid k) n (2 ^ d) := by
  obtain ⟨f, b⟩ := h.iterate d
  obtain ⟨q, u⟩ := b.join (IsolatedDraw.zero (μ.iid k).push_id)
    (t := 2 ^ d - 1) (by simp)
  have a := supplies_of_draw u l
  rwa [Nat.sub_add_cancel (by positivity : 0 < 2 ^ d)] at a

theorem copy_supply {g : (Fin m → E) → E} (h : IsolatedDraw μ μ 1 g) (d : ℕ)
    (l : (2 * (m ^ d + 1)) ^ 2 ≤ n) : Supplies μ μ n (2 ^ d) := by
  obtain ⟨f, b⟩ := h.iterate d
  have a := supplies_of_draw b l
  rwa [Nat.sub_add_cancel (by positivity : 0 < 2 ^ d)] at a

/-- For any finite law, one simultaneous pair of copies
is equivalent to arbitrarily high free inspection orders. -/
theorem copy_orders_iff :
    FreeOrders (ExactCode μ (fun _ => id) (withTag μ id μ)) ↔
      ∃ n : ℕ, 0 < n ∧ Supplies μ μ n 2 := by
  constructor
  · intro h
    obtain ⟨n, r, l, k, w⟩ := h 1
    exact ⟨n, l, (tag_iff.mp w).mono k⟩
  intro h R
  obtain ⟨m, f, a⟩ := (supply_order_iff (r := 1)).mp h
  exact ⟨_, _, by positivity, Nat.lt_two_pow_self, tag_iff.mpr (copy_supply a R le_rfl)⟩

end Rati.Condensation.TwoReader.Experiment
