/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEvidence

/-!
# Reducing moving evidence to the permanent supports

When all enabled coordinates have settled, the projected price path is
safe in the static market of persistent supports. Replace the unused
observations by zeros. This makes the transcript legal for the projected
path while leaving every published prediction unchanged. Variation in the
smaller market controls variation in the original market.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}
variable {W : WorldStream (ℕ → R)} {block : ℕ → ℕ} {y : ℕ → R}

private def restrict (block : ℕ → ℕ) (y : ℕ → R) (i : ℕ) :=
  if block (Refresh.slot i) ≤ i then y i else 0

private theorem restrict_accepts (block : ℕ → ℕ)
    (accept : (Refresh.coordinates R).Accepts P y) :
    (Refresh.coordinates R).Accepts
      (fun i j => if block j ≤ i then P i j else 0) (restrict block y) := by
  intro i
  have err := accept i
  simp only [restrict, Refresh.coordinates, Probe.scan, Probe.questions,
    value_single, one_mul, Refresh.slot] at err ⊢
  by_cases h : block (Nat.unpair i).1 ≤ i
  · simpa [h] using err
  simp [h]

omit [IsStrictOrderedRing R] in
private theorem restrict_decode (block : ℕ → ℕ) (y : ℕ → R) :
    decode block (restrict block y) = decode block y := by
  funext n j
  simp only [decode, Function.comp_apply, snapshot]
  split
  · next active =>
    have enough : block j ≤ readDate (last n) j := active.trans (Nat.right_le_pair j (last n))
    simp only [clip, restrict, slot_date, ite_eq_left enough]
  rfl

variable [Archimedean R]

/-- Agreement on a tail of each individual claim and a variation
budget on the persistent worlds suffice. -/
theorem restore (base : S.Nonempty) (kept : ∀ i, (stream R S).atDay i ⊆ W.atDay i)
    (cube : ∀ i, ∀ w ∈ W.atDay i, ∀ j, |w j| ≤ 1)
    (block : ℕ → ℕ) (safe : IsLogicalInductorStream W eval Set.univ P)
    (good : IsLogicalInductorStream (stream R S) eval Set.univ Q)
    (near : Approaches (stream R S) eval
      (fun i j => if block j ≤ i then P i j else 0) Q) :
    IsLogicalInductorStream W eval Set.univ Q ∧ Approaches W eval P Q := by
  have surviving (i : ℕ) : ((stream R S).atDay i).Nonempty := ⟨_, available base i⟩
  have bounded (j : ℕ) : BoundedPayoff W eval (Finsupp.single j 1) := by
    refine ⟨0, 2, zero_le_two, fun v hv w hw => ?_⟩
    simp only [eval, id_eq, value_single, one_mul]
    linarith only [(abs_le.mp (cube 0 v hv j)).2, (abs_le.mp (cube 0 w hw j)).1]
  obtain ⟨a, V, var⟩ := variation_of_li good
  have finite : FiniteVariation W eval Q :=
    ⟨a, V, fun n hn _ H width => var n hn (surviving n) H
      fun i hi => (width i hi).mono (kept i)⟩
  apply reconstruct (fun i => (surviving i).mono (kept i)) safe bounded finite
  intro j m ε pos
  obtain ⟨k, close⟩ := near.claim j (n := 0) (b := 1) (fun _ hw => hw.1 j) ε pos
  let i := max m (max k (block j))
  have after : block j ≤ i := (le_max_right ..).trans (le_max_right ..)
  exact ⟨i, le_max_left .., by
    simpa only [ite_eq_left after] using close i ((le_max_left ..).trans (le_max_right ..))⟩

/-- The grouping and its schedule can be chosen once for W, before
the target or the observation errors are known. -/
theorem decodes_moving (base : S.Nonempty)
    (kept : ∀ i, (stream R S).atDay i ⊆ W.atDay i)
    (cube : ∀ i, ∀ w ∈ W.atDay i, ∀ j, |w j| ≤ 1)
    (late : ∀ j, j < block j) {K : ℕ} (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (settled : ∀ i, ∀ w ∈ W.atDay i,
      (fun j => if block j ≤ i then w j else 0) ∈ (stream R S).atDay i) :
    (Refresh.coordinates R).Decodes W eval (decode block) := by
  refine ⟨causal late, fun P safe y accept => ?_⟩
  have proj := project_safe base kept block overlap settled safe
  have result := (decodes base late overlap).2 _ proj _ (restrict_accepts block accept)
  rw [restrict_decode] at result
  exact restore base kept cube block safe result.1 result.2

theorem Boxes.decodes (boxes : Boxes W) (live : ∀ i, (W.atDay i).Nonempty)
    (grouped : Grouped (persistent W)) :
    ∃ block, (Refresh.coordinates R).Decodes W eval (decode block) := by
  obtain ⟨block, late, ⟨K, bound⟩, settled⟩ := boxes.schedule live grouped
  exact ⟨block, decodes_moving (persistent_nonempty.mpr live) boxes.kept boxes.cube
    late bound settled⟩

end Rati.LogicalInduction.Universal.Groups
