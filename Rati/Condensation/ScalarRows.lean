/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.JointRows
import Rati.Condensation.FiniteFieldRows
import Rati.Condensation.RowOrder

/-!
# Scalar tests for finite orders

For a mixed common law with arbitrary real probabilities, genuine
row draws can be replaced by signed integer scores and a sign test
at every nonnegative real image of that law.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic Filter
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ} {r : ℕ}

/-- A single isolated position already forces algebraicity. At
order zero of isolation we require it as a separate hypothesis. -/
theorem finite_order_signed_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (h : Mixed σ)
    (p : 1 ≤ r ∨ ∀ e d, IsAlgebraic ℚ (K e d)) :
    (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n (r+1) 0) ↔ directPrice μ x K = 0 ∧
      ∀ e d, 0 < K e d → Signed σ r (K e d) ∧ Positive σ (K e d) := by
  rw [order_iff_rows u read common]
  refine and_congr_right fun _ => ⟨?_,fun a => ?_⟩
  · rintro ⟨m,b⟩ e d l
    have v := row_event (b e).choose_spec d
    exact ⟨signed_of_event v,positive_of_event v l (p.elim v.algebraic (fun t => t e d))⟩
  exact (eventually_all.mpr fun e => h.row (q := K e) (r := r) (a e)).exists

/-- For two or more inspected positions, the individual events may
use completely unrelated rules and word lengths. -/
theorem finite_order_events_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (h : Mixed σ) (l : 1 ≤ r) :
    (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n (r+1) 0) ↔ directPrice μ x K = 0 ∧
      ∀ e d, ∃ m : ℕ, σ.IsolatedEvent m r (K e d) := by
  rw [order_iff_rows u read common]
  refine and_congr_right fun _ => ⟨?_,fun a => ?_⟩
  · rintro ⟨m,b⟩ e d
    exact ⟨m,row_event (b e).choose_spec d⟩
  suffices v : ∀ᶠ m : ℕ in atTop, ∀ e, ∃ f : (Fin m → J) → D, IsolatedRow σ (K e) r f from v.exists
  refine eventually_all.mpr fun e => ?_
  obtain ⟨_,_,v⟩ := (h.row_iff_events (q := K e) l).mpr (a e)
  exact row_pad v

theorem finite_one_of_positive (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (h : Mixed σ) (p : directPrice μ x K = 0)
    (a : ∀ e d, 0 < K e d → Positive σ (K e d)) :
    ∃ n : ℕ, ExactCode μ x K (n+1) 1 0 := by
  have t := eventually_all.mpr fun e => h.row (q := K e) (r := 0)
    (fun d l => ⟨signed_zero (a e d l).mem,a e d l⟩)
  obtain ⟨n,l,b⟩ := (order_iff_rows (K := K) (r := 0) u read common).mpr ⟨p,t.exists⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact ⟨m,b⟩

theorem finite_algebraic_one_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (h : Mixed σ) (p : ∀ e d, IsAlgebraic ℚ (K e d)) :
    (∃ n : ℕ, ExactCode μ x K (n+1) 1 0) ↔ directPrice μ x K = 0 ∧
      ∀ e d, 0 < K e d → Positive σ (K e d) := by
  refine ⟨?_,fun ⟨b,a⟩ => finite_one_of_positive u read common h b a⟩
  rintro ⟨n,a⟩
  obtain ⟨b,t⟩ := (finite_order_signed_iff (r := 0) u read common h (.inr p)).mp
    ⟨_,Nat.succ_pos n,a⟩
  exact ⟨b,fun e d v => (t e d v).2⟩

end Rati.Condensation.TwoReader.Experiment
