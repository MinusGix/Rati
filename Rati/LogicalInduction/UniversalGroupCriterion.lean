/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupMoving
import Rati.LogicalInduction.UniversalGroupNecessity
import Rati.LogicalInduction.UniversalDecodeCube

/-!
# Exactly when a causal observer can reconstruct safe markets

On decreasing unions of signed boxes, identification requires only
survival. Reconstruction in addition requires a partition into finite
groups with bounded overlap on the persistent finite supports. The same
condition characterizes even local prediction on constant targets.
A fixed noisy scan is as powerful here as any valid adaptive probe.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}
variable {W : WorldStream (ℕ → R)} {block : ℕ → ℕ} {y : ℕ → R}

open Dictionary.ExactGap (target LocalRead local_gap)

/-- Local access to a constant target. The learner can inspect a
different finite prefix for every target and date. -/
def OnConstants (W : WorldStream (ℕ → R)) : Prop :=
  ∃ L, Local L ∧ ∀ p, IsLogicalInductorStream W eval Set.univ (fun _ => p) →
    IsLogicalInductorStream W eval Set.univ (L p) ∧ Approaches W eval (fun _ => p) (L p)

/-- Existence of an adaptive observation policy and a causal decoder. -/
def HasDecoder (W : WorldStream (ℕ → R)) : Prop :=
  ∃ observer : Probe ℕ R, observer.Valid ∧ ∃ D, observer.Decodes W eval D

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem local_of_probe (observer : Probe ℕ R) {D : (ℕ → R) → Market ℕ R}
    (causal : Probe.Causal D) : Local (fun p => D (observer.truthful (fun _ => p))) := by
  intro p i
  obtain ⟨k, same⟩ := observer.truthful_local (fun _ => p) i
  exact ⟨k, fun q agree => causal _ _ _ (same _ (fun _ _ => agree))⟩

theorem HasDecoder.constants (has : HasDecoder W) : OnConstants W := by
  obtain ⟨observer, valid, D, decoder⟩ := has
  exact ⟨_, local_of_probe observer decoder.1, fun _ safe => decoder.2 _ safe _ (valid.accepts _)⟩

variable [Archimedean R]

theorem OnConstants.live (learner : OnConstants W)
    (bounded : ∀ j, ∃ b : R, ∀ w ∈ W.atDay 0, |w j| ≤ b) (m : ℕ) :
    (W.atDay m).Nonempty := by
  by_contra gone
  obtain ⟨L, loc, learn⟩ := learner
  have bits : LocalRead (fun x => L (target R x 0)) := by
    intro x i
    obtain ⟨k, same⟩ := loc (target R x 0) i
    refine ⟨k, fun x' agree => same _ ?_⟩
    intro j hj
    simp only [target, agree j hj]
  obtain ⟨x, miss⟩ := local_gap bits
  have ok := safe_of_empty (eval := eval) gone bounded (target R x)
  obtain ⟨n, same⟩ := (learn _ ok).2.same_of_empty gone
  obtain ⟨j, _, gap⟩ := miss n 0
  have eq : target R x n j = L (target R x 0) n j := congrFun (same n le_rfl) _
  rw [eq, sub_self, abs_zero] at gap
  exact (by norm_num : (0 : R) < 1 / 2).not_ge gap

/-- For identification alone no partition is needed. -/
theorem Boxes.identifies_iff (boxes : Boxes W) :
    (Refresh.coordinates R).Identifies W eval ↔ (persistent W).Nonempty :=
  ⟨fun h => persistent_nonempty.mpr
    (h.live (Refresh.valid R) fun j => ⟨1, fun _ hw => boxes.cube 0 _ hw j⟩),
    fun h => boxes.identifies (persistent_nonempty.mp h)⟩

theorem Boxes.constants_iff (boxes : Boxes W) :
    OnConstants W ↔ (persistent W).Nonempty ∧ Grouped (persistent W) := by
  constructor
  · intro learner
    have live := learner.live fun j => ⟨1, fun _ hw => boxes.cube 0 _ hw j⟩
    obtain ⟨L, loc, learn⟩ := learner
    exact ⟨persistent_nonempty.mpr live, grouped_of_local (persistent_nonempty.mpr live)
      boxes.kept boxes.cube boxes.symm loc learn⟩
  rintro ⟨base, groups⟩
  obtain ⟨_, dec⟩ := boxes.decodes (persistent_nonempty.mp base) groups
  exact HasDecoder.constants ⟨_, Refresh.valid R, _, dec⟩

/-- **Reconstruction criterion for shrinking signed boxes.** -/
theorem Boxes.possible_iff (boxes : Boxes W) :
    HasDecoder W ↔ (persistent W).Nonempty ∧ Grouped (persistent W) := by
  refine ⟨fun h => boxes.constants_iff.mp h.constants, ?_⟩
  rintro ⟨base, groups⟩
  obtain ⟨_, dec⟩ := boxes.decodes (persistent_nonempty.mp base) groups
  exact ⟨_, Refresh.valid R, _, dec⟩

/-- Even an adaptive exact observer can be replaced by a fixed
scan, with positive noise tolerance at every date. -/
theorem Boxes.scan_iff (boxes : Boxes W) :
    (∃ block, (Refresh.coordinates R).Decodes W eval (decode block)) ↔ HasDecoder W := by
  refine ⟨fun ⟨_, dec⟩ => ⟨_, Refresh.valid R, _, dec⟩, fun has => ?_⟩
  obtain ⟨base, groups⟩ := boxes.possible_iff.mp has
  exact boxes.decodes (persistent_nonempty.mp base) groups

/-- **Static criterion.** No closure assumptions on the listed supports. -/
theorem possible_iff : HasDecoder (stream R S) ↔ S.Nonempty ∧ Grouped S := by
  constructor
  · intro has
    obtain ⟨_, loc, learn⟩ := has.constants
    obtain ⟨_, _, F, mem, _⟩ := has.constants.live (fun j => ⟨1, fun _ hw => hw.1 j⟩) 0
    have base : S.Nonempty := ⟨F, mem⟩
    exact ⟨base, grouped_of_local base (fun _ => Set.Subset.rfl) (boxes S).cube
      (boxes S).symm loc learn⟩
  rintro ⟨base, grouped⟩
  obtain ⟨D, dec⟩ := grouped.decodes (R := R) base
  exact ⟨_, Refresh.valid R, D, dec⟩

theorem constants_iff : (∃ L : (ℕ → R) → Market ℕ R, Local L ∧ Learns S L) ↔
    S.Nonempty ∧ Grouped S := by
  change OnConstants (stream R S) ↔ _
  rw [(boxes S).constants_iff, ← (boxes S).possible_iff, possible_iff]

end Rati.LogicalInduction.Universal.Groups
