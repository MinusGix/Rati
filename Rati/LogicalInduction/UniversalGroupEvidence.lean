/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupLearn

/-!
# Which coordinates can stay active together?

Each plausible world supplies a set of possible nonzero coordinates.
Allow the entire signed unit box on each such set, including worlds with
infinite support. The evidence may shrink forever. A finite pattern is
persistent when it can occur at every date. Each finite window settles
after some finite time, although these times need have no uniform bound.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}
variable {W : WorldStream (ℕ → R)} {block : ℕ → ℕ} {y : ℕ → R}

/-- Conditional on the possible support, all signs, magnitudes up to
one, and deletions of coordinates are allowed. -/
structure Boxes (W : WorldStream (ℕ → R)) : Prop where
  cube : ∀ i, ∀ w ∈ W.atDay i, ∀ j, |w j| ≤ 1
  fill : ∀ i, ∀ w ∈ W.atDay i, ∀ v : ℕ → R,
    (∀ j, |v j| ≤ 1) → (∀ j, w j = 0 → v j = 0) → v ∈ W.atDay i

/-- All coordinates in F can be active in one world. -/
def Together (W : WorldStream (ℕ → R)) (i : ℕ) (F : Finset ℕ) : Prop :=
  ∃ w ∈ W.atDay i, ∀ j ∈ F, w j ≠ 0

/-- Only finite patterns enter the classification. -/
def persistent (W : WorldStream (ℕ → R)) : Set (Finset ℕ) :=
  {F | ∀ i, Together W i F}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem persistent_nonempty : (persistent W).Nonempty ↔ ∀ i, (W.atDay i).Nonempty := by
  constructor
  · rintro ⟨F, h⟩ i
    obtain ⟨w, hw, _⟩ := h i
    exact ⟨w, hw⟩
  intro live
  exact ⟨∅, fun i => (live i).elim fun w hw => ⟨w, hw, by simp⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Together.earlier {F : Finset ℕ} (ok : Together W i F) (le : n ≤ i) :
    Together W n F := by
  obtain ⟨w, hw, inside⟩ := ok
  exact ⟨w, W.anti le hw, inside⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- After one date all finite patterns on A still possible are persistent. -/
theorem settles (W : WorldStream (ℕ → R)) (A : Finset ℕ) :
    ∃ n, ∀ i ≥ n, ∀ F ⊆ A, Together W i F → F ∈ persistent W := by
  classical
  have each (F : Finset ℕ) : ∃ n, Together W n F → F ∈ persistent W := by
    by_cases h : F ∈ persistent W
    · exact ⟨0, fun _ => h⟩
    obtain ⟨n, hn⟩ := not_forall.mp h
    exact ⟨n, fun atDay => (hn atDay).elim⟩
  choose date done using each
  exact ⟨A.powerset.sup date, fun _ hi F sub ok => done F
    (ok.earlier ((le_sup (f := date) (mem_powerset.mpr sub)).trans hi))⟩

omit [IsStrictOrderedRing R] in
theorem Boxes.kept (boxes : Boxes W) (i : ℕ) :
    (stream R (persistent W)).atDay i ⊆ W.atDay i := by
  rintro v ⟨bound, F, hF, off⟩
  obtain ⟨w, hw, onF⟩ := hF i
  exact boxes.fill i w hw v bound fun j h => off j fun hj => onF j hj h

omit [IsStrictOrderedRing R] in
theorem Boxes.symm (boxes : Boxes W) (i : ℕ) (w) (hw : w ∈ W.atDay i) :
    -w ∈ W.atDay i :=
  boxes.fill i w hw _ (fun j => by simpa using boxes.cube i w hw j)
    (fun j hj => by simp [hj])

theorem Boxes.width (boxes : Boxes W) (i j : ℕ) :
    Spread (W.atDay i) eval (Finsupp.single j 1) 2 := by
  intro w hw v hv
  simp only [eval, id_eq, value_single, one_mul]
  linarith only [(abs_le.mp (boxes.cube i w hw j)).2, (abs_le.mp (boxes.cube i v hv j)).1]

theorem Boxes.identifies [Archimedean R] (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty) :
    (Refresh.coordinates R).Identifies W eval :=
  Refresh.identifies live (fun j => ⟨0, 2, zero_le_two, boxes.width 0 j⟩)

omit [IsStrictOrderedRing R] in
theorem boxes (S : Set (Finset ℕ)) : Boxes (stream R S) := by
  refine ⟨fun _ _ hw => hw.1, ?_⟩
  rintro i w ⟨_, F, hF, off⟩ v bound sub
  exact ⟨bound, F, hF, fun j hj => sub j (off j hj)⟩

/-- On a constant family the persistent supports form exactly its
downward closure. -/
theorem persistent_static (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : Set (Finset ℕ)) (F : Finset ℕ) :
    F ∈ persistent (stream R S) ↔ Allowed S F := by
  constructor
  · intro h
    obtain ⟨w, ⟨_, A, mem, off⟩, active⟩ := h 0
    exact ⟨A, mem, fun j hj => by_contradiction fun no => active j hj (off j no)⟩
  rintro ⟨A, mem, sub⟩ i
  refine ⟨fun j => if j ∈ F then 1 else 0, ⟨fun j => ?_, A, mem, fun j hj => ?_⟩, ?_⟩
  · dsimp only
    split <;> simp
  · exact ite_eq_right (fun h => hj (sub h))
  exact fun j hj => by simp [hj]

/-- Delay a group until all coordinates up to its last index have
settled. The largest enabled coordinate at any date gives a single
window containing all enabled groups. -/
theorem Boxes.schedule (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (grouped : Grouped (persistent W)) :
    ∃ block : ℕ → ℕ, (∀ j, j < block j) ∧
      (∃ K : ℕ, ∀ F ∈ persistent W, (F.image block).card ≤ K) ∧
      ∀ i, ∀ w ∈ W.atDay i,
        (fun j => if block j ≤ i then w j else 0) ∈ (stream R (persistent W)).atDay i := by
  classical
  choose wait done using fun j => settles W (range (j + 1))
  obtain ⟨block, late, ready, overlap⟩ := grouped.delay wait
  refine ⟨block, late, overlap, fun i w hw => ?_⟩
  let F := (range i).filter (fun j => block j ≤ i ∧ w j ≠ 0)
  refine ⟨fun j => ?_, F, ?_, fun j hj => ?_⟩
  · dsimp only
    split
    · exact boxes.cube i w hw j
    simp
  · by_cases hF : F.Nonempty
    · have enabled := (mem_filter.mp (max'_mem F hF)).2.1
      exact done (F.max' hF) i ((ready _).trans enabled) F
        (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' F j hj)))
        ⟨w, hw, fun _ hj => (mem_filter.mp hj).2.2⟩
    rw [not_nonempty_iff_eq_empty.mp hF]
    exact fun t => (live t).elim fun v hv => ⟨v, hv, by simp⟩
  dsimp only
  split
  · next enabled =>
    by_contra neq
    exact hj (mem_filter.mpr ⟨mem_range.mpr ((late j).trans_le enabled), enabled, neq⟩)
  rfl

end Rati.LogicalInduction.Universal.Groups
