/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreBand

/-!
# Disjoint score streams

If at most one test has positive weight on each date, a finite
basis exists exactly when only finitely many tests can accumulate
infinite mass. Interleaving countably many rows by pairing preserves
the boundedness of partial sums in each individual row.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile OpenFrontier Effective
open Diagonal (orders discount mark)

variable {f g : ℕ → ℚ} {w : ℕ → ℕ → ℚ} {i j k m n : ℕ}
  {u v : Bits} {P Q : Path}

def Separate (w : ℕ → ℕ → ℚ) :=
  ∀ t i j, i ≠ j → w i t = 0 ∨ w j t = 0

theorem separate_iff (h : Weights w) (part : Separate w) :
    Basis w ↔ ∃ k, ∀ i ≥ k, FiniteCost (w i) := by
  constructor
  · rintro ⟨k, cover⟩
    refine ⟨k, fun i late => ?_⟩
    obtain ⟨C, _, cost⟩ := cover i
    apply cost.of_eventually_le (fun t => (h i t).1)
    refine ⟨0, fun t _ => ?_⟩
    by_cases eq : w i t = 0
    · exact eq.trans_le (le_max_left ..)
    have zero : pool w k t = 0 :=
      sum_eq_zero fun j hj => (part t i j (by have := mem_range.mp hj; omega)).resolve_left eq
    simp only [zero, mul_zero, sub_zero]
    exact le_max_right ..
  rintro ⟨k, cheap⟩
  refine ⟨k, fun i => ?_⟩
  rcases lt_or_ge i k with lt | le
  · refine ⟨1, zero_le_one, ?_⟩
    have eq (t) : max 0 (w i t - 1 * pool w k t) = 0 :=
      max_eq_left (by rw [one_mul]; exact sub_nonpos.mpr (h.entry lt _))
    simp only [eq]
    exact ⟨fun _ => le_rfl, 0, by simp⟩
  refine ⟨0, le_rfl, ?_⟩
  have eq (t) : max 0 (w i t - 0 * pool w k t) = w i t := by
    rw [zero_mul, sub_zero, max_eq_right (h i t).1]
  simp only [eq]
  exact cheap i le

def route (i n : ℕ) : ℚ := if n.unpair.1 = i then 1 else 0

theorem route_valid : Weights route := by
  intro i n
  unfold route
  split <;> simp

theorem separate (b : Band) : Separate (b.scaled route) := by
  intro t i j ne
  by_cases eq : t.unpair.1 = i
  · exact .inr (by simp [Band.scaled, Band.weight, route, eq, ne])
  exact .inl (by simp [Band.scaled, Band.weight, route, eq])

theorem route_iff (nn : ∀ t, 0 ≤ f t) (i : ℕ) :
    Pass (route i) f ↔ FiniteCost (fun j => f (Nat.pair i j)) := by
  let c (t) := route i t * f t
  let cells (n) := (range n).image (Nat.pair i)
  have nonneg (t) : 0 ≤ c t := mul_nonneg (route_valid i t).1 (nn t)
  have mass (n) : ∑ t ∈ cells n, c t = ∑ j ∈ range n, f (Nat.pair i j) := by
    unfold cells
    rw [sum_image (fun _ _ _ _ eq => (Nat.pair_eq_pair.mp eq).2)]
    simp [c, route]
  constructor
  · rintro ⟨_, B, cap⟩
    refine ⟨fun _ => nn _, B, fun n => ?_⟩
    rw [← mass]
    let N := (cells n).sup id + 1
    have sub : cells n ⊆ range N := fun _ ht =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) ht))
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nonneg _)).trans (cap N)
  rintro ⟨_, B, cap⟩
  refine ⟨nonneg, B, fun n => ?_⟩
  let active := (range n).filter (fun t => t.unpair.1 = i)
  have sub : active ⊆ cells n := by
    intro t ht
    obtain ⟨small, eq⟩ := mem_filter.mp ht
    have le : t.unpair.2 ≤ t := (Nat.right_le_pair ..).trans_eq (Nat.pair_unpair t)
    exact mem_image.mpr ⟨t.unpair.2, mem_range.mpr (le.trans_lt (mem_range.mp small)),
      eq ▸ Nat.pair_unpair t⟩
  have skip : ∑ t ∈ range n, c t = ∑ t ∈ active, c t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t ht miss
    have ne : t.unpair.1 ≠ i := fun eq => miss (mem_filter.mpr ⟨ht, eq⟩)
    simp [c, route, ne]
  change ∑ t ∈ range n, c t ≤ B
  rw [skip]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nonneg _)).trans
    ((mass n).trans_le (cap n))

theorem route_basis (b : Band) :
    Basis (b.scaled route) ↔ ∃ k, ∀ i ≥ k, FiniteCost (fun j => b.room (Nat.pair i j)) := by
  rw [separate_iff (b.weights route_valid) (separate b)]
  exact exists_congr fun k => forall_congr' fun i => forall_congr' fun _ =>
    route_iff (fun _ => sq_nonneg _) i

end Score

end Rati.LogicalInduction.Compact
