/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandPacking

/-!
# Exact tests by disjoint intervals

Summing the daily allowance over each exposure interval gives one
fee per cell. Disjoint intervals can spend each day's allowance only
once. Consequently a single bound works for all finite segments. Even
allowing each infinite itinerary to choose its own width and bound
gives the same criterion.
-/

namespace Rati.LogicalInduction.Compact.Band

open Finset Packing Universal.Effective
open Rati.LogicalInduction.Compact.Existence (Prices)

variable {D : Prices} {s t : ℕ → ℕ}

private def charge (a : ℕ → ℚ) (x : ℕ × ℕ) := ∑ i ∈ Ico x.1 (x.2 + 1), a i

private theorem disjoint_sum {a : ℕ → ℚ} (nn : ∀ i, 0 ≤ a i) {B : ℚ}
    (cap : ∀ n, ∑ i ∈ range n, a i ≤ B) (p : Segment) :
    ∑ i ∈ range p.size, charge a (p.cell i) ≤ B := by
  have paid (n : ℕ) (hi : n < p.size) :
      ∑ i ∈ range (n + 1), charge a (p.cell i) ≤ ∑ t ∈ range ((p.cell n).2 + 1), a t := by
    induction n with
    | zero =>
      rw [sum_range_succ, sum_range_zero, zero_add, charge]
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ h => mem_range.mpr (mem_Ico.mp h).2) (fun i _ _ => nn i)
    | succ n ih =>
      have le := Nat.le_succ_of_le (p.valid _ hi)
      rw [sum_range_succ, ← sum_range_add_sum_Ico a le]
      apply add_le_add _ le_rfl
      exact (ih (Nat.lt_of_succ_lt hi)).trans (sum_le_sum_of_subset_of_nonneg
        (range_mono (p.ordered n hi)) (fun i _ _ => nn i))
  cases h : p.size with
  | zero => simpa using cap 0
  | succ n => exact (paid n (by omega)).trans (cap _)

/-- One choice of width and fees works simultaneously for all finite
segments, regardless of the number of other intervals sharing a day. -/
theorem Room.allowances (room : Room D) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ f : ℕ × ℕ → ℚ, (∀ z, 0 ≤ f z) ∧
      (∀ n j, n ≤ j → Window (D n j) (f (n, j)) c) ∧
      ∃ B, ∀ p : Segment, ∑ i ∈ range p.size, f (p.cell i) ≤ B := by
  obtain ⟨c, pos, le, a, ⟨nn, B, cap⟩, fit⟩ := room
  exact ⟨c, pos, le, charge a, fun _ => sum_nonneg fun i _ => nn i, fit,
    B, disjoint_sum nn cap⟩

/-- At the correct width the cost forced by every finite segment
has a uniform upper bound. -/
theorem room_iff_finite :
    Room D ↔ ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ B, ∀ p x, Demand D c p x → x ≤ B := by
  constructor
  · intro room
    obtain ⟨c, pos, le, f, nn, fit, B, cap⟩ := room.allowances
    exact ⟨c, pos, le, B, fun p _ demand =>
      (demand (fun i => f (p.cell i)) (fun i => nn _) fun i hi =>
        fit _ _ (p.valid i hi)).trans (cap p)⟩
  rintro ⟨c, pos, le, B, cap⟩
  by_contra lack
  let empty : Segment := ⟨0, fun _ => (0, 0), by simp, by simp⟩
  obtain ⟨p, _, paid⟩ := extension lack empty pos le (B + 1)
  exact (lt_add_one B).not_ge (cap p _ paid)

theorem Room.windows (room : Room D) (plan : Itinerary s t) :
    Moving.Windows (test (fun i => D (s i) (t i))) := by
  obtain ⟨c, pos, le, f, nn, fit, B, cap⟩ := room.allowances
  exact windows_iff.mpr ⟨c, pos, le, fun i => f (s i, t i),
    ⟨fun _ => nn _, B, fun n => cap ⟨n, fun i => (s i, t i),
      fun i _ => plan.1 i, fun i _ => plan.2 i⟩⟩, fun i => fit _ _ (plan.1 i)⟩

/-- Different widths and budgets for each itinerary already suffice
to yield one common width and a summable daily allowance. -/
theorem room_iff_itineraries :
    Room D ↔ ∀ s t, Itinerary s t → Moving.Windows (test (fun i => D (s i) (t i))) := by
  refine ⟨fun room _ _ plan => room.windows plan, fun all => ?_⟩
  by_contra lack
  obtain ⟨s, t, plan, fail⟩ := itinerary lack
  exact fail (all s t plan)

end Rati.LogicalInduction.Compact.Band
