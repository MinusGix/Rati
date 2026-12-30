/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationExact
import Rati.Bridge.RestrictedContextObservationFinite
import Rati.Bridge.RestrictedContextObservationLower

/-!
# Minimum simultaneous observation order

The order needed on a fixed support of h named worlds lies in a gap of
at most one. A finite family of rational linear systems determines which
endpoint holds. Explicit parity tables already resolve whole intervals.
The first budget outside these intervals is 17.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset

variable {h d m : ℕ}

private theorem exists_order (h : ℕ) : ∃ d, Determines h d := by
  by_cases pos : 0 < h
  · exact ⟨_, (log_bounds pos).1⟩
  exact ⟨1, determines (by decide) (by omega)⟩

open Classical in
/-- Least panel size identifying feasibility for all records on h worlds. -/
noncomputable def order (h : ℕ) : ℕ := Nat.find (exists_order h)

theorem order_le : order h ≤ d ↔ Determines h d := by
  classical
  refine ⟨fun le => Determines.mono (Nat.find_spec (exists_order h)) le_rfl le, ?_⟩
  exact Nat.find_min' (exists_order h)

theorem order_le_fixed : order h ≤ d ↔ Fixed h d := order_le.trans fixed_iff.symm

theorem order_zero : order 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply order_le.mpr
  intro H K X Z M s t store a _ hs
  simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero a)] at hs

theorem order_exact (bits : 2 ≤ m)
    (lo : 2 ^ (m - 1) + max 1 (m - 1).log2 ≤ h) (hi : h ≤ 2 ^ m) :
    order h = m := by
  have test (d) : order h ≤ d ↔ m ≤ d := order_le.trans (sharp bits lo hi)
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

open Classical in
/-- Only one observation order needs to be checked by the finite criterion. -/
theorem order_eq (pos : 0 < h) :
    order h = if Counterexample h (max 1 h.log2) then max 1 h.log2 + 1 else max 1 h.log2 := by
  have lo := (log_bounds pos).2 _ (order_le.mp (le_refl (order h)))
  have hi : order h ≤ max 1 h.log2 + 1 := by
    apply order_le.mpr
    apply determines (by omega)
    exact ((Nat.log2_lt pos.ne').mp (by omega)).le
  have law := (finite_iff (h := h) (d := max 1 h.log2) (by omega)).symm
  rw [← order_le] at law
  split
  · next yes => have := law.mp yes; omega
  · next no => have := mt law.mpr no; omega

/-- The first undecided case of the interval bounds. Four observations
fail exactly when a failing 17-row table admits a matching teacher on
16 or 17 feasible rows. At most 17 column pairs need be used. -/
theorem seventeen :
    order 17 = 5 ↔ ∃ n k, (n = 16 ∨ n = 17) ∧ k ≤ 17 ∧
      ∃ (A : Table n k) (B : Table 17 k),
        Table.Compatible A B 4 ∧ Table.Works A ∧ Table.Blocked B := by
  have eq : order 17 = 5 ↔ Counterexample 17 4 := by
    rw [order_eq (by decide), show max 1 (17 : ℕ).log2 = 4 by decide]
    split <;> simp_all
  rw [eq]
  constructor
  · rintro ⟨n, m, k, a, b, c, e, small, data⟩
    obtain rfl : m = 17 := by omega
    exact ⟨n, k, by omega, small, data⟩
  rintro ⟨n, k, a, small, data⟩
  exact ⟨n, 17, k, by omega, by omega, by decide, le_rfl, small, data⟩

end Rati.Bridge.RestrictedContext.Observation
