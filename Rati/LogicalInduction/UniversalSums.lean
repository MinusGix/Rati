/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalExtension

/-!
# Bounded error budgets on an ordered field

Only finite sums are needed. These estimates apply to market
perturbations as well as the overnight movement of portfolio bounds.
-/

namespace Rati.LogicalInduction.Universal

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {e : ℕ → R} {B δ : R} {i m n : ℕ}

/-- A nonnegative sequence with uniformly bounded finite totals.
The sequence of partial sums need not have a limit in the field. -/
def FiniteCost (e : ℕ → R) : Prop :=
  (∀ i, 0 ≤ e i) ∧ ∃ B, ∀ n, ∑ i ∈ Finset.range n, e i ≤ B

/-- A bound starting at any fixed date controls the total with a finite initial charge. -/
theorem FiniteCost.of_tail {g : ℕ → R} {d : R}
    (nn : ∀ i, 0 ≤ g i)
    (cap : ∀ n ≥ m, ∑ i ∈ Finset.Ico m n, g i ≤ d) : FiniteCost g := by
  refine ⟨nn, (∑ i ∈ Finset.range m, g i) + d, fun n => ?_⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (le_max_right m n)) fun i _ _ => nn i) ?_
  rw [← Finset.sum_range_add_sum_Ico g (le_max_left m n)]
  exact add_le_add le_rfl (cap _ (le_max_left ..))

/-- A bounded nonnegative cost has arbitrarily small tail sums. -/
theorem quiet_tail [Archimedean R] (nn : ∀ i, 0 ≤ e i)
    (cap : ∀ n, ∑ i ∈ Finset.range n, e i ≤ B) (m : ℕ) (pos : 0 < δ) :
    ∃ a ≥ m, ∀ i ≥ a, ∀ n ≥ i, ∑ j ∈ Finset.Ico i n, e j ≤ δ := by
  let f (i) := ∑ j ∈ Finset.range i, e j
  have live := Set.range_nonempty f
  have bound : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨n,rfl⟩; exact cap n⟩
  obtain ⟨_, ⟨k, rfl⟩, best⟩ := near_max live bound pos
  refine ⟨max k m, le_max_right .., fun i hi n hn => ?_⟩
  have pre : f k ≤ f i := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono ((le_max_left ..).trans hi)) (fun j _ _ => nn j)
  have le := best (f n) (Set.mem_range_self _)
  unfold f at pre le
  linarith [Finset.sum_range_add_sum_Ico e hn]

theorem FiniteCost.small [Archimedean R] (h : FiniteCost e) (m : ℕ) (pos : 0 < δ) :
    ∃ a ≥ m, ∀ i ≥ a, e i ≤ δ := by
  obtain ⟨_, cap⟩ := h.2
  obtain ⟨a, ha, bound⟩ := quiet_tail h.1 cap m pos
  exact ⟨a, ha, fun i hi => by simpa using bound i hi (i+1) (Nat.le_succ _)⟩

theorem pair_bound (nn : ∀ i, 0 ≤ e i) (cap : ∀ n, ∑ i ∈ Finset.range n, e i ≤ B)
    (m n : ℕ) : ∑ i ∈ Finset.Ico m n, (e i + e (i+1)) ≤ B+B := by
  have lt : Finset.Ico m n ⊆ Finset.range n :=
    fun _ h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg lt
    fun i _ _ => add_nonneg (nn i) (nn _)) ?_
  rw [Finset.sum_add_distrib]
  have next := cap (n+1)
  rw [Finset.sum_range_succ'] at next
  exact add_le_add (cap n) ((le_add_of_nonneg_right (nn 0)).trans next)

end Rati.LogicalInduction.Universal
