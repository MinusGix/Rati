/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupCriterion
import Rati.LogicalInduction.UniversalGroupCoarsen

/-!
# One decoder for countably many moving evidence streams

A date of stabilization need only exist for the actual stream. A finite
initial segment of premature publications has no effect on safety or
agreement. This permits diagonal waiting times, one for each coordinate,
even if there is no common time at which a fixed window settles.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {W : WorldStream (ℕ → R)} {m n K : ℕ} {block : ℕ → ℕ}

/-- Postponing the first groups until round m changes only an initial
segment of the output, independently of all the observed prices. -/
theorem delayed_close (W : WorldStream (ℕ → R)) (block : ℕ → ℕ) (m : ℕ) (y : ℕ → R) :
    Close W eval (decode (fun j => max m (block j)) y) (decode block y) := by
  obtain ⟨n, hn⟩ := last_late m
  refine ⟨n, fun _ => 0, ⟨fun _ => le_rfl, 0, by simp⟩, fun i hi => ?_⟩
  have le := hn.trans (last_mono hi)
  have same : decode (fun j => max m (block j)) y i = decode block y i := by
    funext j
    simp only [decode, Function.comp_apply, snapshot, max_le_iff, le, true_and]
  rw [same]
  exact Within.refl _ _ _ le_rfl

/-- The first good date need not be known to the decoder. A proof for
a learner delayed until that date transfers back to the original one. -/
theorem decodes_eventually [Archimedean R] (base : S.Nonempty)
    (kept : ∀ i, (stream R S).atDay i ⊆ W.atDay i)
    (cube : ∀ i, ∀ w ∈ W.atDay i, ∀ j, |w j| ≤ 1)
    (late : ∀ j, j < block j) (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (settled : ∀ i ≥ m, ∀ w ∈ W.atDay i,
      (fun j => if block j ≤ i then w j else 0) ∈ (stream R S).atDay i) :
    (Refresh.coordinates R).Decodes W eval (decode block) := by
  let delayed := max m ∘ block
  have later (j) : j < delayed j := (late j).trans_le (le_max_right ..)
  have bound (F) (hF : F ∈ S) : (F.image delayed).card ≤ K := by
    rw [show delayed = max m ∘ block from rfl, ← image_image]
    exact card_image_le.trans (overlap F hF)
  have ready (i) (w) (hw : w ∈ W.atDay i) :
      (fun j => if delayed j ≤ i then w j else 0) ∈ (stream R S).atDay i := by
    by_cases h : m ≤ i
    · simpa [delayed, max_le_iff, h] using settled i h w hw
    simp only [delayed, Function.comp_apply, max_le_iff, h, false_and, ite_false]
    exact available base i
  have delayed_ok := decodes_moving base kept cube later bound ready
  refine ⟨causal late, fun P safe y accept => ?_⟩
  obtain ⟨good, near⟩ := delayed_ok.2 P safe y accept
  have cost := delayed_close W block m y
  exact ⟨cost.safe_iff.mp good, near.trans cost.approaches⟩

theorem Boxes.decodes_eventually [Archimedean R] (boxes : Boxes W)
    (live : ∀ i, (W.atDay i).Nonempty) (late : ∀ j, j < block j)
    (overlap : ∀ F ∈ persistent W, (F.image block).card ≤ K)
    (settled : ∃ m, ∀ i ≥ m, ∀ w ∈ W.atDay i,
      (fun j => if block j ≤ i then w j else 0) ∈ (stream R (persistent W)).atDay i) :
    (Refresh.coordinates R).Decodes W eval (decode block) := by
  obtain ⟨_, done⟩ := settled
  exact Groups.decodes_eventually (persistent_nonempty.mpr live) boxes.kept boxes.cube
    late overlap done

/-- A single time bound eventually dominates each member of a countable
family. This also covers an empty family without choosing a stream. -/
theorem countable_wait [Countable ι] (schedule : ι → ℕ → ℕ) :
    ∃ wait : ℕ → ℕ, ∀ a, ∃ n, ∀ j ≥ n, schedule a j ≤ wait j := by
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat ι
  let seen (j : ℕ) := (range (j + 1)).preimage code inj.injOn
  refine ⟨fun j => (seen j).sup (fun a => schedule a j), fun a => ⟨code a, fun j hj => ?_⟩⟩
  exact le_sup (f := fun a => schedule a j)
    (mem_preimage.mpr (mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- If publication waits long enough on all but finitely many coordinates,
then after a finite date the larger window contains the visible one. -/
theorem settled_of_later {ready : ℕ → ℕ}
    (settled : ∀ i, ∀ w ∈ W.atDay i,
      (fun j => if ready j ≤ i then w j else 0) ∈ (stream R S).atDay i)
    (later : ∀ j ≥ n, ready j ≤ block j) :
    ∃ m, ∀ i ≥ m, ∀ w ∈ W.atDay i,
      (fun j => if block j ≤ i then w j else 0) ∈ (stream R S).atDay i := by
  refine ⟨(range n).sup ready, fun i hi w hw => ?_⟩
  have enough (j) (on : block j ≤ i) : ready j ≤ i := by
    rcases lt_or_ge j n with lt | le
    · exact (le_sup (f := ready) (mem_range.mpr lt)).trans hi
    exact (later j le).trans on
  have eq : (fun j => if block j ≤ i then w j else 0) =
      (fun j => if block j ≤ i then (if ready j ≤ i then w j else 0) else 0) := by
    funext j
    by_cases on : block j ≤ i
    · simp [on, enough j on]
    simp [on]
  rw [eq]
  exact mask_world _ (settled i w hw)

/-- Make the cells consecutive and wait for all previous cells to be
ready. The permitted publication dates may be arbitrary. -/
theorem Common.monotone_delay {C : Set (Set (Finset ℕ))} (h : Common C) (wait : ℕ → ℕ) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ j, j < block j) ∧ (∀ j, wait j ≤ block j) ∧
      ∀ S ∈ C, ∃ K : ℕ, ∀ F ∈ S, (F.image block).card ≤ K := by
  obtain ⟨group, ordered, finite, bounds⟩ := h.monotone
  choose endOf after using finite
  let first b := max (endOf b) ((range (endOf b)).sup wait)
  let date b := (range (b + 1)).sup first
  have mono : Monotone date :=
    fun _ _ le => Finset.sup_mono (range_mono (Nat.succ_le_succ le))
  have timely (b) : first b ≤ date b := le_sup (f := first) (mem_range.mpr (Nat.lt_succ_self b))
  refine ⟨date ∘ group, mono.comp ordered, fun j => ?_, fun j => ?_, fun S mem => ?_⟩
  · exact (after (group j) j rfl).trans_le ((le_max_left ..).trans (timely _))
  · exact (le_sup (f := wait) (mem_range.mpr (after (group j) j rfl))).trans
      ((le_max_right ..).trans (timely _))
  obtain ⟨K, overlap⟩ := bounds S mem
  refine ⟨K, fun F hF => ?_⟩
  rw [← image_image]
  exact card_image_le.trans (overlap F hF)

theorem Common.delay {C : Set (Set (Finset ℕ))} (h : Common C) (wait : ℕ → ℕ) :
    ∃ block : ℕ → ℕ, (∀ j, j < block j) ∧ (∀ j, wait j ≤ block j) ∧
      ∀ S ∈ C, ∃ K : ℕ, ∀ F ∈ S, (F.image block).card ≤ K := by
  obtain ⟨block, _, spec⟩ := h.monotone_delay wait
  exact ⟨block, spec⟩

/-- A single publication schedule suffices for countably many streams.
The overlap bound and date of validity may depend on the stream. -/
theorem countable_windows [Countable ι] {W : ι → WorldStream (ℕ → R)}
    (box : ∀ a, Boxes (W a)) (live : ∀ a i, ((W a).atDay i).Nonempty)
    (grouped : ∀ a, Grouped (persistent (W a))) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ j, j < block j) ∧ ∀ a,
      (∃ K : ℕ, ∀ F ∈ persistent (W a), (F.image block).card ≤ K) ∧
      ∃ m, ∀ i ≥ m, ∀ w ∈ (W a).atDay i,
        (fun j => if block j ≤ i then w j else 0) ∈ (stream R (persistent (W a))).atDay i := by
  choose individual spec using fun a => (box a).schedule (live a) (grouped a)
  obtain ⟨wait, dominates⟩ := countable_wait individual
  have shared := common_range (S := fun a => persistent (W a)) grouped
  obtain ⟨block, mono, late, ready, bounds⟩ := shared.monotone_delay wait
  refine ⟨block, mono, late, fun a => ⟨bounds _ ⟨a, rfl⟩, ?_⟩⟩
  obtain ⟨n, fromNow⟩ := dominates a
  exact settled_of_later (n := n) (spec a).2.2 fun j hj => (fromNow j hj).trans (ready j)

/-- **Countable uniformization.** One noisy coordinate scan decodes every
member of a countable family of individually decodable evidence streams.
Neither the identity of the stream nor the settling date is an input. -/
theorem countable_monotone_decodes [Countable ι] [Archimedean R] {W : ι → WorldStream (ℕ → R)}
    (box : ∀ a, Boxes (W a)) (possible : ∀ a, HasDecoder (W a)) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ j, j < block j) ∧
      ∀ a, (Refresh.coordinates R).Decodes (W a) eval (decode block) := by
  have fit a := (box a).possible_iff.mp (possible a)
  have live a := persistent_nonempty.mp (fit a).1
  obtain ⟨block, mono, late, all⟩ := countable_windows box live (fun a => (fit a).2)
  refine ⟨block, mono, late, fun a => ?_⟩
  obtain ⟨⟨K, overlap⟩, settled⟩ := all a
  exact (box a).decodes_eventually (live a) late overlap settled

theorem countable_decodes [Countable ι] [Archimedean R] {W : ι → WorldStream (ℕ → R)}
    (box : ∀ a, Boxes (W a)) (possible : ∀ a, HasDecoder (W a)) :
    ∃ block, ∀ a, (Refresh.coordinates R).Decodes (W a) eval (decode block) := by
  obtain ⟨block, _, _, dec⟩ := countable_monotone_decodes box possible
  exact ⟨block, dec⟩

theorem countable_decodes_iff [Countable ι] [Archimedean R] {W : ι → WorldStream (ℕ → R)}
    (box : ∀ a, Boxes (W a)) :
    (∃ block, ∀ a, (Refresh.coordinates R).Decodes (W a) eval (decode block)) ↔
      ∀ a, HasDecoder (W a) := by
  exact ⟨fun ⟨_, h⟩ a => (box a).scan_iff.mp ⟨_, h a⟩, countable_decodes box⟩

end Rati.LogicalInduction.Universal.Groups
