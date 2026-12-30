/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroups

/-!
# A common grouping for countably many families

At step `k`, extend the next cutoff past every cell of partitions
`0, …, k` meeting the current initial segment. For partition `i`, apart
from the first `i` intervals, each old cell meets at most two consecutive
new intervals. Thus an overlap bound `K` becomes at most `i + 2 * K`.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

/-- The partition is shared, while each support family has its own bound. -/
def Common (C : Set (Set (Finset ℕ))) : Prop :=
  ∃ block : ℕ → ℕ, (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
    ∀ S ∈ C, ∃ K : ℕ, ∀ F ∈ S, (F.image block).card ≤ K

theorem Common.mono {C D : Set (Set (Finset ℕ))} (h : Common D) (sub : C ⊆ D) : Common C := by
  obtain ⟨block, finite, bound⟩ := h
  exact ⟨block, finite, fun S hS => bound S (sub hS)⟩

private theorem index_exists {n : ℕ → ℕ} (inc : StrictMono n) (j : ℕ) : ∃ k, j < n k :=
  ⟨j + 1, (Nat.lt_succ_self _).trans_le (inc.id_le _)⟩

/-- Index of the first right endpoint strictly beyond the requested coordinate. -/
def intervalIndex {n : ℕ → ℕ} (inc : StrictMono n) (j : ℕ) : ℕ :=
  Nat.find (index_exists inc j)

theorem intervalIndex_le {n : ℕ → ℕ} (inc : StrictMono n) (j k : ℕ) :
    intervalIndex inc j ≤ k ↔ j < n k := by
  unfold intervalIndex
  exact ⟨fun le => (Nat.find_spec (index_exists inc j)).trans_le (inc.monotone le),
    fun lt => Nat.find_min' (index_exists inc j) lt⟩

/-- Number intervals by their successive right endpoints (exclusive). -/
theorem intervals {n : ℕ → ℕ} (inc : StrictMono n) :
    ∃ block : ℕ → ℕ, ∀ j k, block j ≤ k ↔ j < n k :=
  ⟨intervalIndex inc, intervalIndex_le inc⟩

/-- Once the next interval reaches the end of every old cell seen so
far, each old cell meets at most two intervals beyond the initial ones. -/
theorem interval_count {n block old bound : ℕ → ℕ} {i : ℕ}
    (cut : ∀ j k, block j ≤ k ↔ j < n k)
    (below : ∀ j, j ≤ bound (old j))
    (next : ∀ k ≥ i, ∀ j < n k, bound (old j) < n (k + 1)) (F : Finset ℕ) :
    (F.image block).card ≤ i + 2 * (F.image old).card := by
  have ordered : Monotone block :=
    fun a b le => (cut a _).mpr (le.trans_lt ((cut b _).mp le_rfl))
  let A := F.image old
  let last (b : ℕ) := block (bound b)
  have sub : F.image block ⊆ range i ∪ (A.image last ∪ A.image (fun b => last b - 1)) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rcases lt_or_ge (block j) i with early | late
    · exact mem_union_left _ (mem_range.mpr early)
    have lo : block j ≤ last (old j) := ordered (below j)
    have hi : last (old j) ≤ block j + 1 :=
      (cut _ _).mpr (next _ late j ((cut j _).mp le_rfl))
    have hit : old j ∈ A := mem_image_of_mem _ hj
    apply mem_union_right
    rw [mem_union]
    rcases lo.eq_or_lt with eq | lt
    · exact Or.inl (mem_image.mpr ⟨_, hit, eq.symm⟩)
    · exact Or.inr (mem_image.mpr ⟨_, hit, by omega⟩)
  apply (card_le_card sub).trans
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (card_range i).le
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)))

/-- Simultaneous bound for a sequence of finite-cell partitions. The new
cells are finite intervals, even when the given cells are scattered. -/
theorem coarsen (old : ℕ → ℕ → ℕ)
    (finite : ∀ i b, ∃ m, ∀ j, old i j = b → j < m) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      ∀ i (F : Finset ℕ), (F.image block).card ≤ i + 2 * (F.image (old i)).card := by
  choose bound below using finite
  let reach (i p : ℕ) := (range p).sup fun j => bound i (old i j)
  let n : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1 fun k p =>
    p + 1 + (range (k + 1)).sup (fun i => reach i p)
  have inc : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (Nat.lt_succ_self _).trans_le (Nat.le_add_right ..)
  have next {i k j : ℕ} (hi : i ≤ k) (hj : j < n k) : bound i (old i j) < n (k + 1) := by
    have first : bound i (old i j) ≤ reach i (n k) :=
      le_sup (f := fun r => bound i (old i r)) (mem_range.mpr hj)
    have second : reach i (n k) ≤ (range (k + 1)).sup (fun t => reach t (n k)) :=
      le_sup (f := fun t => reach t (n k)) (mem_range.mpr (Nat.lt_succ_of_le hi))
    exact (first.trans second).trans_lt (Nat.lt_add_of_pos_left (Nat.succ_pos _))
  obtain ⟨block, cut⟩ := intervals inc
  have ordered : Monotone block :=
    fun i j le => (cut i _).mpr (le.trans_lt ((cut j _).mp le_rfl))
  refine ⟨block, ordered, fun b => ⟨n b, fun j eq => (cut j b).mp eq.le⟩, fun i F => ?_⟩
  exact interval_count (bound := bound i) cut (fun j => (below i _ j rfl).le)
    (fun _ hi _ hj => next hi hj) F

/-- Every common grouping may be taken to consist of consecutive intervals. -/
theorem Common.monotone {C : Set (Set (Finset ℕ))} (h : Common C) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      ∀ S ∈ C, ∃ K : ℕ, ∀ F ∈ S, (F.image block).card ≤ K := by
  obtain ⟨old, finite, bound⟩ := h
  obtain ⟨block, ordered, cells, count⟩ := coarsen (fun _ => old) (fun _ => finite)
  refine ⟨block, ordered, cells, fun S hS => ?_⟩
  obtain ⟨K, ok⟩ := bound S hS
  refine ⟨2 * K, fun F hF => (count 0 F).trans ?_⟩
  simpa only [zero_add] using Nat.mul_le_mul_left 2 (ok F hF)

/-- Sharing one grouping is preserved under countable unions. -/
theorem Common.iUnion {ι : Type*} [Countable ι] {C : ι → Set (Set (Finset ℕ))}
    (each : ∀ i, Common (C i)) : Common (⋃ i, C i) := by
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    refine ⟨id, fun b => ⟨b + 1, fun j eq => Nat.lt_succ_of_le eq.le⟩, fun _ h => ?_⟩
    exact (empty.false (Set.mem_iUnion.mp h).choose).elim
  | inr inhabited =>
    obtain ⟨f, onto⟩ := exists_surjective_nat ι
    choose old finite bound using fun i => each (f i)
    obtain ⟨block, _, cells, count⟩ := coarsen old finite
    refine ⟨block, cells, fun S hS => ?_⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hS
    obtain ⟨i, rfl⟩ := onto a
    obtain ⟨K, ok⟩ := bound i S ha
    exact ⟨i + 2 * K, fun F hF => (count i F).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (ok F hF)) i)⟩

/-- Countably many individually grouped families admit common cells. -/
theorem common_range {ι : Type*} [Countable ι] {S : ι → Set (Finset ℕ)}
    (each : ∀ i, Grouped (S i)) : Common (Set.range S) := by
  rw [← Set.iUnion_singleton_eq_range]
  apply Common.iUnion
  intro i
  obtain ⟨block, finite, bound⟩ := each i
  refine ⟨block, finite, ?_⟩
  simpa using bound

end Rati.LogicalInduction.Universal.Groups
