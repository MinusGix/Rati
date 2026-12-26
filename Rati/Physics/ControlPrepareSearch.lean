/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlRank
public import Rati.Physics.ControlWordSearch
import Mathlib.Data.Fintype.Powerset

/-!
# Synthesis of uniform local edit sequences

Search possible sets of remaining states instead of all transformations.
Keep a representative word on first discovering a set and stop as soon
as there are no new sets. The search returns shortest preparations and
also enumerates all strongest achievable guarantees.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} [Fintype X] [DecidableEq X] (E : EditAction X A)

/-- A computable description of the image of the whole state space. -/
def remaining (w : List A) := Finset.univ.image (E.execute w)

@[simp] theorem coe_remaining (w : List A) : ↑(E.remaining w) = E.image w := by
  ext x
  simp [remaining, image]

private theorem stable : EditFactors.Stable E.remaining := by
  intro u v eq w
  have same : E.image u = E.image v := by simp only [← E.coe_remaining, eq]
  apply Finset.coe_injective
  rw [coe_remaining, coe_remaining, image_append, image_append, same]

variable (alphabet : List A)

/-- The strict powerset bound only supplies termination fuel.
The implementation stops on saturation. -/
def representatives : List (List A) :=
  EditFactors.Search.explore E.remaining alphabet (2 ^ Fintype.card X - 1) [[]]

def prepare? (goal : Finset X) : Option (List A) :=
  ((E.representatives alphabet).filter (fun w => E.remaining w ⊆ goal)).argmin List.length

variable (all : ∀ a, a ∈ alphabet)
include all

theorem representative (w : List A) :
    ∃ u ∈ E.representatives alphabet, u.length ≤ w.length ∧ E.remaining u = E.remaining w := by
  apply EditFactors.Search.representative E.remaining alphabet all E.stable
  rw [Fintype.card_finset]
  omega

omit all in
private theorem within (goal : Finset X) (w : List A) :
    E.remaining w ⊆ goal ↔ ∀ x, E.execute w x ∈ goal := by
  rw [← Finset.coe_subset, coe_remaining]
  exact Set.range_subset_iff

theorem prepare_some (goal : Finset X) (w : List A)
    (found : E.prepare? alphabet goal = some w) :
    (∀ x, E.execute w x ∈ goal) ∧
      ∀ v, (∀ x, E.execute v x ∈ goal) → w.length ≤ v.length := by
  unfold prepare? at found
  have ok := List.mem_filter.mp (List.argmin_mem (Option.mem_def.mpr found))
  refine ⟨(E.within _ _).mp (of_decide_eq_true ok.2), fun v good => ?_⟩
  obtain ⟨u, hu, le, eq⟩ := E.representative alphabet all v
  refine le_trans (List.le_of_mem_argmin ?_ (Option.mem_def.mpr found)) le
  exact List.mem_filter.mpr ⟨hu, decide_eq_true (eq.symm ▸ (E.within goal v).mpr good)⟩

theorem prepare_none (goal : Finset X) :
    E.prepare? alphabet goal = none ↔ ¬ E.Can ↑goal := by
  rw [prepare?, List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro bad ⟨v, ok⟩
    obtain ⟨u, hu, _, eq⟩ := E.representative alphabet all v
    exact bad u (List.mem_filter.mpr ⟨hu, decide_eq_true (eq.symm ▸ (E.within goal v).mpr ok)⟩)
  · intro bad u hu
    exact bad ⟨u, (E.within goal u).mp (of_decide_eq_true (List.mem_filter.mp hu).2)⟩

/-- Output all inclusion-minimal residual sets as a finite collection. -/
def strongest : Finset (Finset X) :=
  let imgs := ((E.representatives alphabet).map E.remaining).toFinset
  -- Quantify over reached images. The ambient type of all subsets can
  -- be exponentially larger even when search saturates in one round.
  imgs.filter fun U => ∀ V : imgs, U.card ≤ V.val.card

theorem mem_strongest (U : Finset X) :
    U ∈ E.strongest alphabet ↔ E.MinimalImage ↑U := by
  let imgs := ((E.representatives alphabet).map E.remaining).toFinset
  have reaches (V) : V ∈ imgs ↔ ∃ w, E.remaining w = V := by
    simp only [imgs, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨v, hv, _, eq⟩ := E.representative alphabet all w
      exact ⟨_, hv, eq⟩
  have size (v w) : (E.remaining v).card ≤ (E.remaining w).card ↔
      (E.image v).encard ≤ (E.image w).encard := by
    simp only [← coe_remaining, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  change U ∈ imgs.filter _ ↔ _
  rw [Finset.mem_filter, reaches, minimal_iff_minimum]
  constructor
  · rintro ⟨⟨u, rfl⟩, least⟩
    exact ⟨u, fun w => (size _ _).mp (least ⟨_, (reaches _).mpr ⟨w, rfl⟩⟩),
      (E.coe_remaining u).symm⟩
  · rintro ⟨u, least, eq⟩
    have clear : E.remaining u = U := Finset.coe_injective ((E.coe_remaining u).trans eq)
    subst U
    refine ⟨⟨u, rfl⟩, ?_⟩
    rintro ⟨V, hv⟩
    obtain ⟨w, rfl⟩ := (reaches _).mp hv
    exact (size _ _).mpr (least w)

end Rati.Physics.EditAction
