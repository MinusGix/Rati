/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RepeatOrders

/-!
# A rational shared source can be copied on pairs exactly when it has a uniform factor
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Allocation

variable {E : Type} [Fintype E] [Nontrivial E] {μ : Law E} {N : ℕ} {W : E → ℕ}

theorem no_full_copy (μ : Law E) : ¬ ExactCode μ (fun _ => id) (withTag μ id μ) 1 1 0 := by
  intro h
  have a := (full_tag μ _ _ _ zero_lt_one).mp h
  rw [both_objective, zero_add] at a
  have u := (μ.H_eq_iff (f := fun _ => ()) (g := id) (fun _ _ _ => rfl)).mp
    ((μ.H_const ()).trans ((μ.H_nonneg id).antisymm a))
  obtain ⟨x, y, e⟩ := exists_pair_ne E
  exact e (u (a := x) (b := y) rfl)

/-- On a rational shared alphabet with at least two letters, the
weak divisibility condition is already necessary for copying pairs. -/
theorem rational_pair_iff (s : ∀ i, (W i : ℝ) = N * μ.p i) (l : 0 < N) (c : Primitive W) :
    (∃ n : ℕ, 0 < n ∧ Supplies μ μ n 2) ↔ TwoWeights W := by
  constructor
  · intro h
    by_contra z
    obtain ⟨p, a, i, o, v⟩ := exceptional_weight c z
    have b := bounded_orders_iff (K := withTag μ id μ) μ.push_id (x := fun _ => id)
      (fun _ _ _ e => e) (both_info μ) s (i.coprime_iff_not_dvd.mpr o) v i.one_lt
    exact no_full_copy μ (b.mp (copy_orders_iff.mpr h))
  intro u
  have v : HasDenominator (N ^ 1) μ.p := by
    rw [pow_one]
    exact fun i => ⟨W i, s i⟩
  obtain ⟨L, p, a⟩ := draw_supply_rate (draws_uniform s l u) l v
  exact ⟨L * 2, by positivity, a (by decide) le_rfl⟩

theorem pair_iff_uniform (s : ∀ i, (W i : ℝ) = N * μ.p i) (l : 1 < N) (c : Primitive W) :
    (∃ n : ℕ, 0 < n ∧ Supplies μ μ n 2) ↔
      ∃ q : ℕ, 1 < q ∧ μ.DrawsUniform q :=
  (rational_pair_iff s (by omega) c).trans (draws_iff s l c).symm

end Rati.Condensation.TwoReader.Experiment
