/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupCriterion
import Rati.LogicalInduction.UniversalGroupBlind

/-!
# Revealing a partition one label at a time

After `i` labels are known, a finite support may visit only one group
among those first `i` coordinates. Every finite support in the unseen
tail remains possible. The persistent supports are exactly those in a
single group. Thus each finite-fiber labeling admits a decoder, even
though freezing the evidence at any finite date would defeat decoding.
-/

namespace Rati.LogicalInduction.Universal.Groups.Reveal

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {b c : ℕ → ℕ} {i k : ℕ} {F : Finset ℕ}

/-- The rule imposes no restriction on coordinates at or beyond `i`. -/
def family (b : ℕ → ℕ) (i : ℕ) : Set (Finset ℕ) :=
  {F | F ∩ range i ∈ oneBlock b}

private theorem smaller {A B : Finset ℕ} (sub : A ⊆ B) (mem : B ∈ oneBlock b) :
    A ∈ oneBlock b :=
  (card_le_card (image_mono b sub)).trans mem

private theorem earlier (le : i ≤ k) (mem : F ∈ family b k) : F ∈ family b i :=
  smaller (inter_subset_inter (Subset.rfl) (range_mono le)) mem

/-- Possible worlds have finite support and independently signed
payoffs of magnitude at most one on the permitted coordinates. -/
def worlds (R : Type*) [Field R] [LinearOrder R] (b : ℕ → ℕ) : WorldStream (ℕ → R) where
  atDay i := (stream R (family b i)).atDay i
  anti _ _ le := by
    rintro w ⟨cube, F, mem, off⟩
    exact ⟨cube, F, earlier le mem, off⟩

omit [IsStrictOrderedRing R] in
theorem day_congr (same : ∀ j < i, b j = c j) :
    (worlds R b).atDay i = (worlds R c).atDay i := by
  have eq : family b i = family c i := by
    ext F
    have image : (F ∩ range i).image b = (F ∩ range i).image c :=
      image_congr fun j hj => same j (mem_range.mp (mem_inter.mp hj).2)
    simp only [family, oneBlock, Set.mem_ofPred_eq, image]
  change (stream R (family b i)).atDay i = (stream R (family c i)).atDay i
  rw [eq]

theorem boxes (R : Type*) [Field R] [LinearOrder R] (b : ℕ → ℕ) : Boxes (worlds R b) := by
  refine ⟨fun _ _ hw => hw.1, ?_⟩
  exact fun i => (Groups.boxes (R := R) (family b i)).fill i

omit [IsStrictOrderedRing R] in
theorem kept (b : ℕ → ℕ) (i : ℕ) :
    (stream R (oneBlock b)).atDay 0 ⊆ (worlds R b).atDay i := by
  rintro w ⟨cube, F, mem, off⟩
  exact ⟨cube, F, smaller inter_subset_left mem, off⟩

omit [IsStrictOrderedRing R] in
theorem sub_univ (b : ℕ → ℕ) (i : ℕ) :
    (worlds R b).atDay i ⊆ (stream R Set.univ).atDay i := by
  rintro w ⟨cube, F, _, off⟩
  exact ⟨cube, F, Set.mem_univ _, off⟩

theorem live (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (b : ℕ → ℕ) (i : ℕ) : ((worlds R b).atDay i).Nonempty :=
  (Groups.live (full_oneBlock b) 0).mono (kept b i)

theorem together_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (b : ℕ → ℕ) (i : ℕ) (F : Finset ℕ) :
    Together (worlds R b) i F ↔ F ∈ family b i := by
  have static : Together (worlds R b) i F ↔ F ∈ persistent (stream R (family b i)) :=
    ⟨fun h _ => h, fun h => h i⟩
  rw [static, persistent_static]
  constructor
  · rintro ⟨A, mem, sub⟩
    exact smaller (inter_subset_inter sub Subset.rfl) mem
  exact fun h => ⟨F, h, Subset.rfl⟩

theorem persistent_eq (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (b : ℕ → ℕ) : persistent (worlds R b) = oneBlock b := by
  ext F
  constructor
  · intro all
    let n := F.sup Nat.succ
    have sub : F ⊆ range n := fun _ h => mem_range.mpr (le_sup (f := Nat.succ) h)
    have mem : F ∩ range n ∈ oneBlock b := (together_iff R b n F).mp (all n)
    rwa [inter_eq_left.mpr sub] at mem
  exact fun mem i => (together_iff R b i F).mpr (smaller inter_subset_left mem)

/-- Every label has only finitely many occurrences. The bound can
depend on the label and need not be available to the learner. -/
def FiniteFibers (b : ℕ → ℕ) : Prop :=
  ∀ a, ∃ m, ∀ j, b j = a → j < m

theorem grouped_iff (b : ℕ → ℕ) : Grouped (oneBlock b) ↔ FiniteFibers b := by
  refine ⟨fun groups a => groups.bounded (fun j => b j = a) ?_, grouped_oneBlock⟩
  intro F same
  have sub : F.image b ⊆ {a} := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    exact mem_singleton.mpr (same j hj)
  exact (card_le_card sub).trans_eq (card_singleton _)

/-- Every finite set in the unseen tail remains jointly active. -/
theorem not_grouped (b : ℕ → ℕ) (i : ℕ) : ¬ Grouped (family b i) := by
  intro groups
  obtain ⟨m, bound⟩ := groups.bounded (fun j => i ≤ j) (by
    intro F late
    have eq : F ∩ range i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨mem, lt⟩ := mem_inter.mp hj
      exact (late j mem).not_gt (mem_range.mp lt)
    simp [family, oneBlock, eq])
  exact (bound (max i m) (le_max_left ..)).not_ge (le_max_right ..)

/-- The permanent family alone determines the answer. -/
theorem possible_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (b : ℕ → ℕ) : HasDecoder (worlds R b) ↔ FiniteFibers b := by
  rw [(boxes R b).possible_iff, persistent_eq, grouped_iff]
  exact and_iff_right ⟨_, full_oneBlock b 0⟩

theorem has_decoder [Archimedean R] (finite : FiniteFibers b) : HasDecoder (worlds R b) :=
  (possible_iff R b).mpr finite

/-- Permanently freezing the evidence at a single date destroys the
possibility of reconstruction, even for the best choice of probe. -/
theorem no_frozen_decoder (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (b : ℕ → ℕ) (i : ℕ) :
    ¬ HasDecoder (WorldStream.const ((worlds R b).atDay i)) :=
  fun has => not_grouped b i ((Groups.possible_iff (R := R) (S := family b i)).mp has).2

end Rati.LogicalInduction.Universal.Groups.Reveal
