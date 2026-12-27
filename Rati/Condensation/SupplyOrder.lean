/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DrawSupply
import Rati.Condensation.SpreadDraws

/-!
# Equivalence of one isolated draw and simultaneous supply
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E D : Type} [Fintype E] [Fintype D]
    {μ : Law E} {κ : Law D} {n m k r : ℕ}

open Filter

theorem supplies_of_draw {f : (Fin m → E) → D} (a : IsolatedDraw μ κ r f)
    (l : (2 * (m + 1)) ^ 2 ≤ n) : Supplies μ κ n (r + 1) := by
  obtain ⟨b⟩ := Arrangement.large l
  exact ⟨_, a.spread b⟩

/-- A single length suffices, with a quadratic bound on the new lengths. -/
theorem Supplies.longer (a : Supplies μ κ m (r + 1)) (p : 0 < m)
    (l : (2 * m) ^ 2 ≤ n) : Supplies μ κ n (r + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨f, h⟩ := a.draw
  exact supplies_of_draw h l

theorem supply_order_iff :
    (∃ n : ℕ, 0 < n ∧ Supplies μ κ n (r + 1)) ↔
      ∃ (m : ℕ) (f : (Fin m → E) → D), IsolatedDraw μ κ r f := by
  constructor
  · rintro ⟨n, p, a⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact ⟨m, a.draw⟩
  rintro ⟨m, f, h⟩
  exact ⟨_, by positivity, supplies_of_draw h le_rfl⟩

theorem supply_eventually_iff :
    (∀ᶠ n : ℕ in atTop, Supplies μ κ n (r + 1)) ↔
      ∃ n : ℕ, 0 < n ∧ Supplies μ κ n (r + 1) := by
  refine ⟨fun h => ((eventually_gt_atTop 0).and h).exists, ?_⟩
  rintro ⟨m, p, a⟩
  exact (eventually_ge_atTop _).mono fun _ l => a.longer p l

end Rati.Condensation.TwoReader.Experiment
