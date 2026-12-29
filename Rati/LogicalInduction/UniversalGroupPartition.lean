/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroups

/-!
# A partition forced by local prediction and bounded movement

Choose successively larger coordinate cutoffs. At each stage wait until
every allowed support below the cutoff is predicted accurately. Place the
next cutoff beyond all coordinates needed to determine those predictions.

Keep only the blocks of a single parity in a given support. The neighboring
blocks are empty. Apart from the first two blocks, locality then forces a
change of at least half the signal on each occupied block, over time
intervals with disjoint interiors.
Tracking the fastest moving retained coordinate each night pays for every
such change out of the same budget.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {S : Set (Finset ℕ)} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {L : Finset ℕ → Market ℕ R} {k m : ℕ} {δ B : R}

namespace Partition

omit [IsStrictOrderedRing R] in
/-- If block `i + 1` is empty, the stage-`i` forecast already approximates
the target truncated at the end of block `i`. -/
private theorem stages
    (loc : ∀ F i, ∃ n, ∀ G, (∀ j < n, j ∈ F ↔ j ∈ G) → L F i = L G i)
    (accurate : ∀ F, Allowed S F → ∃ N, ∀ i ≥ N, ∀ j ≥ k,
      |L F i j - (if j ∈ F then δ else 0)| ≤ δ / 4) (m : ℕ) :
    ∃ block t : ℕ → ℕ, Monotone block ∧
      (∀ b, ∃ n, ∀ j, block j = b → j < n) ∧
      (∀ j, 0 < block j → k ≤ j) ∧
      (∀ i, m ≤ t i) ∧ Monotone t ∧
      ∀ F, Allowed S F → ∀ i, (∀ j ∈ F, block j ≠ i + 1) → ∀ j ≥ k,
        |L F (t i) j - (if j ∈ F ∧ block j ≤ i then δ else 0)| ≤ δ / 4 := by
  classical
  choose! N ready using accurate
  choose U agree using loc
  let time (p : ℕ) := m + (range p).powerset.sup N
  let step (p : ℕ) := p + 1 + (range p).powerset.sup (fun H => U H (time p))
  let n : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) k fun _ p => step p
  have inc : StrictMono n := by
    apply strictMono_nat_of_lt_succ
    intro i
    change n i < step (n i)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)
  have cover (j : ℕ) : ∃ i, j < n i :=
    ⟨j + 1, (Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  let block (j : ℕ) := Nat.find (p := fun i => j < n i) (cover j)
  have cut (j i : ℕ) : block j ≤ i ↔ j < n i :=
    ⟨fun le => (Nat.find_spec (cover j)).trans_le (inc.monotone le),
      fun lt => Nat.find_min' (cover j) lt⟩
  have ordered : Monotone block :=
    fun i j le => (cut i _).mpr (le.trans_lt ((cut j _).mp le_rfl))
  refine ⟨block, fun i => time (n i), ordered,
    fun b => ⟨n b, fun j eq => (cut j b).mp eq.le⟩, ?_, fun i => Nat.le_add_right .., ?_, ?_⟩
  · exact fun j pos => le_of_not_gt fun lt => pos.not_ge ((cut j 0).mpr lt)
  · intro i h le
    exact Nat.add_le_add_left (sup_mono (powerset_mono.mpr
      (range_mono (inc.monotone le)))) _
  intro F ok i gap j hj
  let H := F.filter (fun r => block r ≤ i)
  have small : H ∈ (range (n i)).powerset :=
    mem_powerset.mpr fun r hr => mem_range.mpr ((cut r i).mp (mem_filter.mp hr).2)
  have allowed : Allowed S H := by
    obtain ⟨A, ha, sub⟩ := ok
    exact ⟨A, ha, (filter_subset ..).trans sub⟩
  have early : N H ≤ time (n i) := (le_sup (f := N) small).trans (Nat.le_add_left ..)
  have bound : U H (time (n i)) ≤ n (i + 1) :=
    (le_sup (f := fun H => U H (time (n i))) small).trans (Nat.le_add_left ..)
  have eq : L H (time (n i)) = L F (time (n i)) := by
    apply agree
    intro r hr
    unfold H
    rw [mem_filter]
    exact and_iff_left_of_imp fun hit =>
      Nat.le_of_lt_succ (((cut r (i + 1)).mpr (hr.trans_le bound)).lt_of_ne (gap r hit))
  have good := ready H allowed _ early j hj
  rw [eq] at good
  simpa only [H, mem_filter] using good

/-- Charges for one parity use disjoint increments of the cumulative cost. -/
private theorem separated_sum {u : ℕ → R} (nn : ∀ i, 0 ≤ u i) (up : Monotone u)
    {A : Finset ℕ} {r : ℕ}
    (test : ∀ b ∈ A, 2 ≤ b ∧ b % 2 = r ∧ δ / 2 ≤ u b - u (b - 2)) :
    (A.card : R) * (δ / 2) ≤ u (A.sup id) := by
  induction A using Finset.induction_on_max with
  | empty => simpa using nn 0
  | insert b A last ih =>
    obtain ⟨_, parity, charge⟩ := test b (mem_insert_self ..)
    have old := fun i (hi : i ∈ A) => test i (mem_insert_of_mem hi)
    have first : A.sup id ≤ b - 2 := by
      apply Finset.sup_le
      intro i hi
      change i ≤ b - 2
      have := (old i hi).2.1
      have := last i hi
      omega
    have high : b ≤ (insert b A).sup id := le_sup (f := id) (mem_insert_self ..)
    have miss : b ∉ A := fun h => (last b h).false
    rw [card_insert_of_notMem miss, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [ih old, up first, charge, up high]

/-- On each night choose a coordinate attaining the largest movement on
the given finite support. This one sequence dominates all the test changes. -/
private theorem movement {P : Market ℕ R} {F A : Finset ℕ} {t : ℕ → ℕ} {r : ℕ}
    (late : ∀ i, m ≤ t i) (mono : Monotone t) (nn : 0 ≤ B)
    (cost : ∀ n ≥ m, ∀ f : ℕ → ℕ, ∑ i ∈ Ico m n, |P (i + 1) (f i) - P i (f i)| ≤ B)
    (test : ∀ b ∈ A, 2 ≤ b ∧ b % 2 = r ∧
      ∃ j ∈ F, δ / 2 ≤ P (t b) j - P (t (b - 2)) j) :
    (A.card : R) * (δ / 2) ≤ B := by
  rcases A.eq_empty_or_nonempty with eq | ⟨b, hb⟩
  · simpa [eq] using nn
  have live : F.Nonempty := (test b hb).2.2.imp fun _ h => h.1
  let d (i j : ℕ) := |P (i + 1) j - P i j|
  choose f _ best using fun i => F.exists_max_image (d i) live
  let u (b : ℕ) := ∑ i ∈ Ico m (t b), d i (f i)
  have inc : Monotone u := by
    intro i j le
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (mono le))
      fun _ _ _ => abs_nonneg _
  refine le_trans (separated_sum (δ := δ) (r := r) (A := A)
    (fun i => show 0 ≤ u i from sum_nonneg fun _ _ => abs_nonneg _) inc ?_)
    (cost _ (late _) f)
  intro a ha
  obtain ⟨two, parity, j, hj, large⟩ := test a ha
  refine ⟨two, parity, large.trans ?_⟩
  have order := mono (Nat.sub_le a 2)
  unfold u
  rw [← sum_Ico_consecutive _ (late (a - 2)) order, add_sub_cancel_left]
  change (fun i => P i j) (t a) - (fun i => P i j) (t (a - 2)) ≤ _
  rw [← sum_Ico_sub (fun i => P i j) order]
  exact sum_le_sum fun i _ => (le_abs_self _).trans (best i j hj)

end Partition

/-- Quantitative grouping into consecutive finite intervals. The two initial
blocks are free. Each parity can spend at most `B` on later blocks at cost
`δ / 2` each. -/
theorem partition_of_uniform_nonempty (base : S.Nonempty) (pos : 0 < δ)
    (loc : ∀ F i, ∃ n, ∀ G, (∀ j < n, j ∈ F ↔ j ∈ G) → L F i = L G i)
    (accurate : ∀ F, Allowed S F → ∃ N, ∀ i ≥ N, ∀ j ≥ k,
      |L F i j - (if j ∈ F then δ else 0)| ≤ δ / 4)
    (cost : ∀ F, Allowed S F → ∀ n ≥ m, ∀ f : ℕ → ℕ,
      ∑ i ∈ Ico m n, |L F (i + 1) (f i) - L F i (f i)| ≤ B) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ n, ∀ j, block j = b → j < n) ∧
      ∀ F, Allowed S F → ((F.image block).card : R) ≤ 2 + 4 * B / δ := by
  have nn : 0 ≤ B := by
    obtain ⟨A, hA⟩ := base
    simpa using cost A ⟨A, hA, Subset.rfl⟩ m le_rfl (fun _ => 0)
  obtain ⟨block, t, ordered, finite, outside, late, mono, stage⟩ := Partition.stages loc accurate m
  refine ⟨block, ordered, finite, fun F hF => ?_⟩
  obtain ⟨G, hG, sub⟩ := hF
  let A (r : ℕ) := (F.image block).filter (fun b => 2 ≤ b ∧ b % 2 = r)
  have charged (r : ℕ) : ((A r).card : R) * (δ / 2) ≤ B := by
    let H := F.filter (fun j => block j % 2 = r)
    have ok : Allowed S H := ⟨G, hG, (filter_subset ..).trans sub⟩
    have gap (i : ℕ) (other : (i + 1) % 2 ≠ r) : ∀ j ∈ H, block j ≠ i + 1 := by
      intro j hj eq
      exact other (eq ▸ (mem_filter.mp hj).2)
    apply Partition.movement (r := r) (F := H) late mono nn (cost H ok)
    intro b hb
    obtain ⟨mem, two, parity⟩ := mem_filter.mp hb
    obtain ⟨j, hj, eq⟩ := mem_image.mp mem
    have retained : j ∈ H := mem_filter.mpr ⟨hj, by rw [eq, parity]⟩
    have high := outside j (by omega)
    have lo := stage H ok (b - 2) (gap _ (by omega)) j high
    have hi := stage H ok b (gap _ (by omega)) j high
    rw [ite_eq_right (fun h => (by omega : ¬ block j ≤ b - 2) h.2), sub_zero] at lo
    rw [ite_eq_left ⟨retained, eq.le⟩] at hi
    refine ⟨two, parity, j, retained, ?_⟩
    linarith only [(abs_le.mp lo).2, (abs_le.mp hi).1]
  have cover : F.image block ⊆ range 2 ∪ (A 0 ∪ A 1) := by
    intro b hb
    simp only [A, mem_union, mem_range, mem_filter, hb, true_and]
    omega
  have count : (F.image block).card ≤ 2 + ((A 0).card + (A 1).card) := by
    apply (card_le_card cover).trans
    simpa only [card_range] using (card_union_le (range 2) (A 0 ∪ A 1)).trans
      (Nat.add_le_add_left (card_union_le (A 0) (A 1)) _)
  have bound : ((A 0).card : R) + (A 1).card ≤ 4 * B / δ := by
    rw [le_div_iff₀ pos]
    linarith only [charged 0, charged 1]
  exact (Nat.cast_le.mpr count).trans (by push_cast; exact add_le_add le_rfl bound)

theorem partition_of_uniform (full : Full S) (pos : 0 < δ)
    (loc : ∀ F i, ∃ n, ∀ G, (∀ j < n, j ∈ F ↔ j ∈ G) → L F i = L G i)
    (accurate : ∀ F, Allowed S F → ∃ N, ∀ i ≥ N, ∀ j ≥ k,
      |L F i j - (if j ∈ F then δ else 0)| ≤ δ / 4)
    (cost : ∀ F, Allowed S F → ∀ n ≥ m, ∀ f : ℕ → ℕ,
      ∑ i ∈ Ico m n, |L F (i + 1) (f i) - L F i (f i)| ≤ B) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ n, ∀ j, block j = b → j < n) ∧
      ∀ F, Allowed S F → ((F.image block).card : R) ≤ 2 + 4 * B / δ :=
  partition_of_uniform_nonempty ⟨_, full 0⟩ pos loc accurate cost

theorem grouped_of_uniform_nonempty {S : Set (Finset ℕ)} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    (base : S.Nonempty) (witness :
      ∃ (L : Finset ℕ → Market ℕ R) (k m : ℕ) (δ B : R), 0 < δ ∧
      (∀ F i, ∃ n, ∀ G, (∀ j < n, j ∈ F ↔ j ∈ G) → L F i = L G i) ∧
      (∀ F, Allowed S F → ∃ N, ∀ i ≥ N, ∀ j ≥ k,
        |L F i j - (if j ∈ F then δ else 0)| ≤ δ / 4) ∧
      ∀ F, Allowed S F → ∀ n ≥ m, ∀ f : ℕ → ℕ,
        ∑ i ∈ Ico m n, |L F (i + 1) (f i) - L F i (f i)| ≤ B) : Grouped S := by
  obtain ⟨L, k, m, δ, B, pos, loc, accurate, cost⟩ := witness
  obtain ⟨block, _, finite, bound⟩ := partition_of_uniform_nonempty base pos loc accurate cost
  obtain ⟨K, large⟩ := exists_nat_gt (2 + 4 * B / δ)
  exact ⟨block, finite, K, fun F hF =>
    Nat.cast_le.mp ((bound F ⟨F, hF, Subset.rfl⟩).trans large.le)⟩

theorem grouped_of_uniform {S : Set (Finset ℕ)} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    (full : Full S) (witness :
      ∃ (L : Finset ℕ → Market ℕ R) (k m : ℕ) (δ B : R), 0 < δ ∧
      (∀ F i, ∃ n, ∀ G, (∀ j < n, j ∈ F ↔ j ∈ G) → L F i = L G i) ∧
      (∀ F, Allowed S F → ∃ N, ∀ i ≥ N, ∀ j ≥ k,
        |L F i j - (if j ∈ F then δ else 0)| ≤ δ / 4) ∧
      ∀ F, Allowed S F → ∀ n ≥ m, ∀ f : ℕ → ℕ,
        ∑ i ∈ Ico m n, |L F (i + 1) (f i) - L F i (f i)| ≤ B) : Grouped S := by
  exact grouped_of_uniform_nonempty ⟨_, full 0⟩ witness

end Rati.LogicalInduction.Universal.Groups
