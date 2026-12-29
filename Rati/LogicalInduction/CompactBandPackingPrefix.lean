/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandWindow

/-!
# Forcing a large fee on a finite itinerary

At a fixed width, a disjoint list of intervals certifies a lower bound
on the sum of their fees. If the certificates of all extensions of one
list are bounded, their approximate maxima before each date give a daily
fee schedule. The errors of approximation sum to a finite amount even
when the exact suprema are irrational.
-/

namespace Rati.LogicalInduction.Compact.Band.Packing

open Finset
open Universal (FiniteCost near_max)
open Universal.Effective.Moving.Gate (mesh mesh_pos mesh_sum)
open Rati.LogicalInduction.Compact.Existence (Prices)

/-- Only the first `size` cells matter. -/
structure Segment where
  size : ℕ
  cell : ℕ → ℕ × ℕ
  valid : ∀ i < size, (cell i).1 ≤ (cell i).2
  ordered : ∀ i, i + 1 < size → (cell i).2 < (cell (i + 1)).1

def Initial (p q : Segment) :=
  p.size ≤ q.size ∧ ∀ i < p.size, q.cell i = p.cell i

def Demand (D : Prices) (c : ℚ) (p : Segment) (x : ℚ) :=
  ∀ a : ℕ → ℚ, (∀ i, 0 ≤ a i) →
    (∀ i < p.size, Window (D (p.cell i).1 (p.cell i).2) (a i) c) →
    x ≤ ∑ i ∈ range p.size, a i

variable {D : Prices} {p q : Segment} {n j : ℕ} {x c l : ℚ}

private def Before (p : Segment) (t : ℕ) := ∀ i < p.size, (p.cell i).2 < t

private def horizon (p : Segment) := (range p.size).sup (fun i => (p.cell i).2 + 1)

private def append (early : Before q n) (le : n ≤ j) : Segment where
  size := q.size + 1
  cell i := if i < q.size then q.cell i else (n, j)
  valid i _ := by
    split
    next lt => exact q.valid i lt
    exact le
  ordered i lt := by
    have old := Nat.lt_of_succ_lt_succ lt
    rw [ite_eq_left old]
    split
    next inside => exact q.ordered i inside
    exact early i old

/-- The initial segment fits from the outset. From its horizon onward,
the cutoff is precisely the date before which every cell must end. -/
private def totals (D : Prices) (c : ℚ) (p : Segment) (t : ℕ) : Set ℚ :=
  {x | ∃ q, Initial p q ∧ Before q (max (horizon p) t) ∧ Demand D c q x}

private theorem live (t : ℕ) : (totals D c p t).Nonempty := by
  refine ⟨0, p, ⟨le_rfl, fun _ _ => rfl⟩, fun i hi => ?_,
    fun a nn _ => sum_nonneg fun i _ => nn i⟩
  exact Nat.lt_of_succ_le ((le_sup (f := fun k => (p.cell k).2 + 1) (mem_range.mpr hi)).trans
    (le_max_left ..))

private theorem later (mem : x ∈ totals D c p n) : x ∈ totals D c p (n + 1) := by
  obtain ⟨q, init, early, paid⟩ := mem
  exact ⟨q, init, fun i hi => (early i hi).trans_le (max_le_max le_rfl (Nat.le_succ _)), paid⟩

/-- A gap on a new interval adds its lower endpoint to the certificate. -/
private theorem add (mem : x ∈ totals D c p n) (late : horizon p ≤ n) (le : n ≤ j)
    (gap : ∀ z, Window (D n j) z c → l ≤ z) :
    x + l ∈ totals D c p (j + 1) := by
  obtain ⟨q, init, early, paid⟩ := mem
  rw [max_eq_right late] at early
  refine ⟨append early le, ⟨init.1.trans (Nat.le_succ _), fun i hi => ?_⟩, ?_, ?_⟩
  · simp [append, hi.trans_le init.1, init.2 i hi]
  · intro i _
    apply lt_of_lt_of_le _ (le_max_right ..)
    simp only [append]
    split
    next old => exact (early i old).trans_le (le.trans (Nat.le_succ _))
    exact Nat.lt_succ_self _
  intro a nn windows
  simp only [append] at windows ⊢
  rw [sum_range_succ]
  refine add_le_add (paid a nn fun i hi => ?_) (gap _ ?_)
  · simpa only [ite_eq_left hi] using windows i (Nat.lt_succ_of_lt hi)
  simpa using windows q.size (Nat.lt_succ_self _)

theorem mesh_cost : FiniteCost mesh := by
  refine ⟨fun i => (mesh_pos i).le, 2, fun n => ?_⟩
  linarith only [mesh_sum n, mesh_pos n]

/-- A bound on finite certificates supplies a potential at each cut.
Charge the increase of that potential plus the error at the next cut. -/
private theorem room (pos : 0 < c) (small : c ≤ 1) {B : ℚ}
    (cap : ∀ t, ∀ x ∈ totals D c p t, x ≤ B) : Room D := by
  choose f mem best using fun t => near_max (live t) ⟨B, fun _ h => cap t _ h⟩ (mesh_pos t)
  let a (t : ℕ) := if t < horizon p then (1 : ℚ) else f (t+1) - f t + mesh (t+1)
  have nn (t) : 0 ≤ a t := by
    unfold a
    split
    · exact zero_le_one
    linarith only [best (t+1) _ (later (mem t))]
  have total (m t : ℕ) (late : horizon p ≤ m) (le : m ≤ t) :
      ∑ i ∈ Ico m t, a i = f t - f m + ∑ i ∈ Ico m t, mesh (i+1) := by
    rw [← sum_Ico_sub f le, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => ite_eq_right (late.trans (mem_Ico.mp hi).1).not_gt
  refine ⟨c, pos, small, a, FiniteCost.of_tail (m := horizon p) (d := B - f (horizon p) + 2)
    nn ?_, ?_⟩
  · intro t le
    rw [total _ _ le_rfl le]
    apply add_le_add (sub_le_sub_right (cap t _ (mem t)) _)
    have sub : Ico (horizon p) t ⊆ range t := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
    refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (mesh_pos (i+1)).le)).trans ?_
    have sum := mesh_sum (t + 1)
    rw [sum_range_succ'] at sum
    linarith only [sum, mesh_pos (t+1), mesh_pos 0]
  intro n j le l r above lt below
  by_contra miss
  by_cases early : n < horizon p
  · have paid := single_le_sum (f := a) (fun i _ => nn i)
      (mem_Ico.mpr ⟨le_refl n, Nat.lt_succ_of_le le⟩)
    rw [show a n = 1 from ite_eq_left early] at paid
    exact (above.trans (lt.trans below)).not_ge (small.trans paid)
  have late := le_of_not_gt early
  have gap (z) (ok : Window (D n j) z c) : l ≤ z :=
    le_of_not_gt fun low => miss (ok l r low lt below)
  have price := best (j+1) _ (add (mem n) late le gap)
  have fee := single_le_sum (f := fun i => mesh (i+1)) (fun i _ => (mesh_pos (i+1)).le)
    (mem_Ico.mpr ⟨le, Nat.lt_succ_self j⟩)
  rw [total n _ late (Nat.le_succ_of_le le)] at above
  linarith only [fee, price, above]

/-- Every prescribed prefix can be extended to force arbitrarily
large total fees at any fixed positive width. -/
theorem extension (lack : ¬ Room D) (p : Segment) (pos : 0 < c) (small : c ≤ 1) (B : ℚ) :
    ∃ q, Initial p q ∧ Demand D c q B := by
  by_contra fail
  apply lack
  refine room (p := p) pos small (B := B) ?_
  rintro _ x ⟨q, init, _, paid⟩
  exact le_of_not_gt fun high => fail ⟨q, init, fun a nn windows =>
    high.le.trans (paid a nn windows)⟩

end Rati.LogicalInduction.Compact.Band.Packing
