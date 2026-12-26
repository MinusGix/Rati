/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFeedbackRank

/-!
# Testing feedback by a single conditional choice

The choice can be made after an arbitrary blind preparation. A test
need only consider preparations reaching a minimum image.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A O : Type} (E : EditAction X A) (sense : X → O)

open scoped Classical in
/-- Commit to one of two blind words using a single observation. -/
noncomputable def chooseWord (o : O) (l r : List A) (x : X) : X :=
  if sense x = o then E.execute l x else E.execute r x

theorem chooseWord_plan (o : O) {l r : List A} (len : l.length = r.length) :
    ∃ p : Plan O A l.length, p.run (E.feedback sense) = E.chooseWord sense o l r := by
  classical
  obtain ⟨pl, one⟩ := fixed_word (E := E) (read := sense) l rfl
  obtain ⟨pr, two⟩ := fixed_word (E := E) (read := sense) r len.symm
  refine ⟨Plan.select (fun i => if i = o then pl else pr), funext fun x => ?_⟩
  rw [Plan.run_select]
  by_cases eq : sense x = o <;> simp only [feedback, chooseWord, eq, ite_true, ite_false]
  · exact congrFun one _
  · exact congrFun two _

/-- Start on the image of a blind preparation and use one bit once.
Can the resulting guarantee always be achieved without observing? -/
def NoBranchGain : Prop :=
  ∀ (b : E.Mark) (o : O) (l r : List A), l.length = r.length →
    E.Can (E.chooseWord sense o l r '' b.val)

variable {E sense}

theorem SameGoals.noBranchGain (h : E.SameGoals sense) : E.NoBranchGain sense := by
  intro b o l r len
  obtain ⟨p, ok⟩ := E.chooseWord_plan sense o len
  obtain ⟨v, hit⟩ := b.property.realized
  obtain ⟨w, eq⟩ := E.adaptive_word sense v
  apply (h _).mp
  refine ⟨w ++ [Plant.Effect.ofPlan _ p], fun x => ?_⟩
  rw [execute_append, eq, ← ok, ← hit]
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

variable [Finite X]

/-- The image of a minimum set under an arbitrary transformation can
only be attainable if it too is a minimum set, with no collisions. -/
theorem Mark.can_image (b : E.Mark) (f : X → X) (ok : E.Can (f '' b.val)) :
    E.MinimalImage (f '' b.val) ∧ Set.InjOn f b.val := by
  obtain ⟨w, best, hit⟩ := (E.minimal_iff_minimum _).mp b.property
  obtain ⟨v, sub⟩ := (E.can_iff_image _).mp ok
  have bound : b.val.encard ≤ (E.image v).encard := hit ▸ best v
  have eq := (E.image v).toFinite.eq_of_subset_of_encard_le sub
    ((Set.encard_image_le ..).trans bound)
  exact ⟨(E.minimal_iff_minimum _).mpr
    ⟨v, fun t => (Set.encard_mono sub).trans ((Set.encard_image_le ..).trans (hit ▸ best t)), eq⟩,
    b.val.toFinite.injOn_of_encard_image_eq
      (le_antisymm (Set.encard_image_le ..) (bound.trans (Set.encard_mono sub)))⟩

theorem NoBranchGain.sameRank (h : E.NoBranchGain sense) : E.SameRank sense := by
  apply (E.sameRank_iff _).mpr
  rintro x y ⟨D, best, hx, hy⟩ ⟨u, v, len, hit⟩
  by_contra ne
  let b : E.Mark := ⟨D, best⟩
  have inj := (b.can_image _ (h b (sense x) u v len)).2
  apply ne
  apply congrArg sense
  apply inj hx hy
  simp [chooseWord, Ne.symm ne, hit]

end Rati.Physics.EditAction
