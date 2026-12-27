/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RowEvent

/-!
# A degree bound on simultaneous inspections along a line through a point mass
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J}
    {K : Channel E D ℝ} {n r : ℕ}
    {B : Type} [Field B] [CharZero B] [Algebra B ℝ]
    {a : J} {b : J → B} {t : ℝ}

theorem ExactCode.degree_bound (h : ExactCode μ x K n r 0) (l : 0 < n) (i : 2 ≤ r)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (line : σ.OnLine (algebraMap B ℝ) a b t) (no : ¬ ExactCode μ x K 1 1 0) :
    IsAlgebraic B t ∧ (r - 1) * (minpoly B t).natDegree + 2 ≤ n := by
  obtain ⟨e, d, y⟩ := h.split l (by omega) no
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have w := (h.row_event u read common e d).degree line y (by omega)
  exact ⟨w.1, by simpa only [Nat.succ_sub_one] using Nat.succ_le_succ w.2⟩

theorem ExactCode.base_degree (h : ExactCode μ x K n r 0) (l : 0 < n) (i : 1 ≤ r)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (line : σ.OnLine (algebraMap B ℝ) a b t) {e : E} {d : D} (y : K e d ∈ Ioo (0 : ℝ) 1)
    (s : ∃ z, algebraMap B ℝ z = K e d) :
    IsAlgebraic B t ∧ r * (minpoly B t).natDegree < n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have w := (h.row_event u read common e d).degree_of_mem line y s
  exact ⟨w.1, Nat.lt_succ_of_le w.2⟩

/-- For a transcendental parameter, even two positions
are impossible unless the full word is free at every length. -/
theorem transcendental_pair_iff (l : 0 < n) (i : 2 ≤ r)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (line : σ.OnLine (algebraMap B ℝ) a b t) (z : Transcendental B t) :
    ExactCode μ x K n r 0 ↔ ExactCode μ x K 1 1 0 := by
  refine ⟨fun h => ?_, fun a => a.one_full _ _⟩
  by_contra no
  exact z (h.degree_bound l i u read common line no).1

end Rati.Condensation.TwoReader.Experiment
