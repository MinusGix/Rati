/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupCoarsen
import Rati.LogicalInduction.UniversalGroupBlind

/-!
# A common grouping yields an eventual upper bound on functions

The support family of a function contains every subset of each interval
from `n` to `max n (f n)`. Each family separately fits a partition into
finite intervals with overlap at most two. Conversely, given one common
partition, look far enough past `n` to encounter more than `n` cells.
Any function whose supports have bounded overlap must eventually stop
short of these endpoints. The same argument applies if only supports
lying in a single cell of the individual partition are tested.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

/-- All finite subsets of intervals prescribed by a function. -/
def Span (f : ℕ → ℕ) : Set (Finset ℕ) :=
  {F | ∃ n, F ⊆ Icc n (max n (f n))}

theorem full_span (f : ℕ → ℕ) : Full (Span f) :=
  fun j => ⟨j, singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl, le_max_left ..⟩)⟩

/-- Place the next cutoff beyond the images of all indices below the
current cutoff. Each prescribed interval then occupies at most two cells. -/
theorem span_partition (f : ℕ → ℕ) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      ∀ F ∈ Span f, (F.image block).card ≤ 2 := by
  let c : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1 fun _ p => p + 1 + (range p).sup f
  have inc : StrictMono c := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (Nat.lt_succ_self _).trans_le (Nat.le_add_right ..)
  obtain ⟨block, cut⟩ := intervals inc
  have mono : Monotone block :=
    fun i j le => (cut i _).mpr (le.trans_lt ((cut j _).mp le_rfl))
  refine ⟨block, mono, fun b => ⟨c b, fun j eq => (cut j b).mp eq.le⟩, ?_⟩
  rintro F ⟨n, sub⟩
  have before : n < c (block n) := (cut n _).mp le_rfl
  have bound : f n < c (block n + 1) :=
    (le_sup (f := f) (mem_range.mpr before)).trans_lt (Nat.lt_add_of_pos_left (Nat.succ_pos _))
  have last : max n (f n) < c (block n + 1) :=
    max_lt (before.trans (inc (Nat.lt_succ_self _))) bound
  have cover : F.image block ⊆ {block n, block n + 1} := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨low, high⟩ := mem_Icc.mp (sub hj)
    have lo := mono low
    have hi := (cut j (block n + 1)).mpr (high.trans_lt last)
    rw [mem_insert, mem_singleton]
    omega
  exact (card_le_card cover).trans card_le_two

noncomputable def spanBlock (f : ℕ → ℕ) : ℕ → ℕ := (span_partition f).choose

theorem spanBlock_spec (f : ℕ → ℕ) :
    Monotone (spanBlock f) ∧ (∀ b, ∃ m, ∀ j, spanBlock f j = b → j < m) ∧
      ∀ F ∈ Span f, (F.image (spanBlock f)).card ≤ 2 :=
  (span_partition f).choose_spec

theorem grouped_span (f : ℕ → ℕ) : Grouped (Span f) :=
  ⟨spanBlock f, (spanBlock_spec f).2.1, 2, (spanBlock_spec f).2.2⟩

/-- From any starting index a finite set can visit arbitrarily many
cells, since no tail is contained in finitely many finite cells. -/
private theorem many {block : ℕ → ℕ} (finite : ∀ b, ∃ m, ∀ j, block j = b → j < m)
    (n : ℕ) : ∃ F : Finset ℕ, (∀ j ∈ F, n ≤ j) ∧ n < (F.image block).card := by
  by_contra! small
  have groups : Grouped {F | (F.image block).card ≤ n} :=
    ⟨block, finite, n, fun _ h => h⟩
  obtain ⟨m, bound⟩ := groups.bounded (fun j => n ≤ j) small
  exact (bound _ (le_max_left n m)).not_ge (le_max_right ..)

/-- A single grouping bounds all the associated functions. The date
from which the bound holds can depend on the function. -/
theorem dominates_spans {C : Set (Set (Finset ℕ))} (common : Common C) :
    ∃ g : ℕ → ℕ, ∀ f, Span f ∈ C → ∃ m, ∀ n ≥ m, f n ≤ g n := by
  obtain ⟨block, finite, bound⟩ := common
  choose F later large using many finite
  refine ⟨fun n => (F n).sup id, fun f hf => ?_⟩
  obtain ⟨K, cap⟩ := bound _ hf
  refine ⟨K, fun n hn => ?_⟩
  by_contra! gt
  have mem : F n ∈ Span f := by
    refine ⟨n, fun j hj => mem_Icc.mpr ⟨later n j hj, ?_⟩⟩
    exact (le_sup (f := id) hj).trans (gt.le.trans (le_max_right ..))
  exact (large n).not_ge ((cap _ mem).trans hn)

/-- If each class of `b` visits at most `K` common cells, taking several
classes costs at most `K` per class. -/
theorem card_of_oneBlock {b block : ℕ → ℕ} {K : ℕ}
    (bound : ∀ A ∈ oneBlock b, (A.image block).card ≤ K) (F : Finset ℕ) :
    (F.image block).card ≤ (F.image b).card * K := by
  let part (i : ℕ) := F.filter (fun j => b j = i)
  have count (i : ℕ) : ((part i).image block).card ≤ K := by
    apply bound
    have sub : (part i).image b ⊆ {i} := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      exact mem_singleton.mpr (mem_filter.mp hj).2
    exact (card_le_card sub).trans_eq (card_singleton _)
  have sub : F.image block ⊆ (F.image b).biUnion (fun i => (part i).image block) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    exact mem_biUnion.mpr ⟨b j, mem_image_of_mem _ hj,
      mem_image_of_mem _ (mem_filter.mpr ⟨hj, rfl⟩)⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul (F.image b) (fun i => ((part i).image block).card) K (fun i _ => count i)

/-- Single-cell support families for monotone finite partitions already
give the same obstruction to a common grouping. -/
theorem dominates_oneBlock {C : Set (Set (Finset ℕ))} (common : Common C) :
    ∃ g : ℕ → ℕ, ∀ f, oneBlock (spanBlock f) ∈ C → ∃ m, ∀ n ≥ m, f n ≤ g n := by
  let D : Set (Set (Finset ℕ)) :=
    {S | ∃ f, oneBlock (spanBlock f) ∈ C ∧ S = Span f}
  have larger : Common D := by
    obtain ⟨block, finite, bound⟩ := common
    refine ⟨block, finite, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨K, cap⟩ := bound _ hf
    exact ⟨2 * K, fun F hF => (card_of_oneBlock cap F).trans
      (Nat.mul_le_mul_right K ((spanBlock_spec f).2.2 F hF))⟩
  obtain ⟨g, large⟩ := dominates_spans larger
  exact ⟨g, fun f hf => large f ⟨f, hf, rfl⟩⟩

end Rati.LogicalInduction.Universal.Groups
