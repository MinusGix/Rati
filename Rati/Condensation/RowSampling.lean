/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CopyOrders

/-!
# Repeating channel rows using a second, copyable law
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Filter
variable {E J X D A : Type} [Fintype E] [Fintype J] [Fintype D] [Fintype A]
    {μ : Law E} {σ : Law J} {τ : Law A} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {k m n r : ℕ}

/-- A literal one-position test is equivalent to sampling each row
from a common word of some fixed length, together with price zero. -/
theorem one_iff_rows (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    (∃ n : ℕ, ExactCode μ x K (n + 1) 1 0) ↔ directPrice μ x K = 0 ∧
      ∃ m : ℕ, ∀ e, ∃ g : (Fin m → J) → D, (σ.iid m).mass g = (K e : D → ℝ) := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨h.zero_direct (Nat.succ_pos n) le_rfl,n, (exact_on_id.mpr h).row_sample u
      read common (fun _ _ _ f => f) le_rfl⟩
  rintro ⟨v,m,h⟩
  obtain ⟨n,l,s⟩ := (supply_order_iff (μ := σ) (κ := σ.iid m) (r := 0)).mpr
    ⟨m,id,IsolatedDraw.zero (σ.iid m).push_id⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact ⟨n,code_of_sampling u read common v s h⟩

/-- First sample another law by disjoint blocks. If that law can
copy itself, it can supply entire words to the original source. -/
theorem supply_via_pair {f : (Fin k → J) → A} (g : (σ.iid k).Push τ f)
    (a : ∃ n : ℕ, 0 < n ∧ Supplies τ τ n 2) (m r : ℕ) :
    ∀ᶠ n : ℕ in atTop, Supplies σ (τ.iid m) n (r + 1) := by
  obtain ⟨_,_,h⟩ := (supply_order_iff (r := 1)).mp a
  obtain ⟨_,b⟩ := h.iterate r
  obtain ⟨_,t⟩ := (IsolatedDraw.zero g).join b (t := r)
    (by have l := Nat.lt_two_pow_self (n := r); simp only [zero_add,mul_one]; omega)
  obtain ⟨y,v⟩ := t.join (IsolatedDraw.zero (τ.iid m).push_id) (t := r) (by simp)
  exact supply_eventually_iff.mpr (supply_order_iff.mpr ⟨_,y,v⟩)

/-- It suffices that the rows be sampled from any copyable law
which can itself be drawn from a block of the shared letters. -/
theorem orders_of_sampling (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (v : directPrice μ x K = 0)
    {f : (Fin k → J) → A} (g : (σ.iid k).Push τ f)
    (a : ∃ n : ℕ, 0 < n ∧ Supplies τ τ n 2)
    (p : ∀ e, ∃ q : (Fin m → A) → D, (τ.iid m).mass q = (K e : D → ℝ)) :
    FreeOrders (ExactCode μ x K) := by
  intro r
  obtain ⟨n,l,b⟩ := ((eventually_gt_atTop 0).and (supply_via_pair g a m r)).exists
  exact ⟨n,r+1,l, Nat.lt_succ_self r,code_of_sampling u read common v b p⟩

end Rati.Condensation.TwoReader.Experiment
