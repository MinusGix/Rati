/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandPackingPrefix

/-!
# One itinerary witnessing failure of a common window

Extend a finite itinerary at each stage, forcing ever larger total
fees at ever smaller widths. The constant fee one is always feasible,
so the lengths of the nested segments tend to infinity.
-/

namespace Rati.LogicalInduction.Compact.Band

open Finset Packing Universal.Effective
open Universal.Effective.Moving.Gate (mesh mesh_pos)
open Rati.LogicalInduction.Compact.Existence (Prices)

variable {D : Prices}

namespace Packing

private theorem width (k : ℕ) : mesh k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem chain (lack : ¬ Room D) :
    ∃ p : ℕ → Segment, (∀ k, Initial (p k) (p (k + 1))) ∧ (∀ k, k ≤ (p k).size) ∧
      ∀ k, Demand D (mesh k) (p (k + 1)) (k + 1 : ℚ) := by
  choose extend good using fun k p => extension lack p (mesh_pos k) (width k) (k + 1 : ℚ)
  let start : Segment := ⟨0, fun _ => (0, 0), by simp, by simp⟩
  let p : ℕ → Segment := Nat.rec start extend
  refine ⟨p, fun k => (good k (p k)).1, ?_, fun k => (good k (p k)).2⟩
  intro k
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have paid := (good k (p k)).2 (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ _ _ low lt hi => ((low.trans (lt.trans hi)).not_ge (width k)).elim)
    have le : (k + 1 : ℚ) ≤ (p (k + 1)).size := by
      change (k + 1 : ℚ) ≤ (extend k (p k)).size
      simpa using paid
    exact_mod_cast le

/-- Every fixed index can be read from the first segment long enough
to contain it. All later extensions keep that interval. -/
private theorem thread (p : ℕ → Segment) (grow : ∀ k, Initial (p k) (p (k + 1)))
    (long : ∀ k, k ≤ (p k).size) :
    ∃ x : ℕ → ℕ × ℕ, ∀ k i, i < (p k).size → x i = (p k).cell i := by
  have nested {k m : ℕ} (le : k ≤ m) : Initial (p k) (p m) := by
    induction m, le using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ m _ ih =>
      exact ⟨ih.1.trans (grow m).1, fun i hi =>
        ((grow m).2 i (hi.trans_le ih.1)).trans (ih.2 i hi)⟩
  refine ⟨fun i => (p (i + 1)).cell i, fun k i hi => ?_⟩
  rcases le_total k (i + 1) with le | le
  · exact (nested le).2 i hi
  exact ((nested le).2 i (Nat.lt_of_succ_le (long _))).symm

end Packing

/-- Failure of a common summable allowance is already visible along a
single sequence of pairwise disjoint exposure intervals. -/
theorem itinerary (lack : ¬ Room D) :
    ∃ s t : ℕ → ℕ, Itinerary s t ∧ ¬ Moving.Windows (test (fun i => D (s i) (t i))) := by
  obtain ⟨p, grow, long, costs⟩ := chain lack
  obtain ⟨x, eq⟩ := thread p grow long
  refine ⟨fun i => (x i).1, fun i => (x i).2, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have hi : i < (p (i + 1)).size := Nat.lt_of_succ_le (long _)
    dsimp only
    rw [eq _ _ hi]
    exact (p _).valid i hi
  · intro i
    have hi : i + 1 < (p (i + 2)).size := Nat.lt_of_succ_le (long _)
    dsimp only
    rw [eq _ _ (Nat.lt_of_succ_lt hi), eq _ _ hi]
    exact (p _).ordered i hi
  intro windows
  obtain ⟨c, pos, _, a, ⟨nn, B, cap⟩, fit⟩ := windows_iff.mp windows
  obtain ⟨N, high⟩ := exists_nat_gt B
  obtain ⟨k, late, thin⟩ := mesh_cost.small N pos
  have big : B < (k + 1 : ℚ) := (high.trans_le (Nat.cast_le.mpr late)).trans (lt_add_one _)
  refine big.not_ge ((costs k a nn ?_).trans (cap _))
  intro i hi l r low lt upper
  rw [← eq _ _ hi]
  exact fit i l r low lt (upper.trans_le (thin k le_rfl))

end Rati.LogicalInduction.Compact.Band
