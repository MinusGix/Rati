/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFeedbackGoals

/-!
# Two canonical sensors computed from blind edits

A readout leaves the blind guarantees unchanged exactly if it factors
through goalSensor. The analogous quotient for minimum rank is rankSensor.
Both are themselves stable under the edits. Even jointly using many
sensors that preserve the menu cannot enlarge the menu.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X O A : Type} (E : EditAction X A)

/-- Collapse co-possible pairs for which the indicated test succeeds.
The quotient also identifies all pairs joined by chains of such edges. -/
def SensorQuotient (R : X → X → Prop) := Quot (fun x y => E.together x y ∧ R x y)

def projectSensor (R : X → X → Prop) (x : X) : E.SensorQuotient R :=
  Quot.mk (fun x y => E.together x y ∧ R x y) x

theorem projectSensor_iff (R : X → X → Prop) (sense : X → O) :
    (∃! g, g ∘ E.projectSensor R = sense) ↔
      ∀ x y, E.together x y → R x y → sense x = sense y := by
  constructor
  · rintro ⟨g, rfl, _⟩ x y h r
    exact congrArg g (show E.projectSensor R x = E.projectSensor R y from
      Quot.sound (r := fun x y => E.together x y ∧ R x y) ⟨h, r⟩)
  · intro ok
    refine ⟨Quot.lift sense (fun x y h => ok x y h.1 h.2), rfl, fun g eq => funext fun c => ?_⟩
    exact Quot.inductionOn c fun x => congrFun eq x

/-- Finest sensor preserving all attainable postconditions. -/
def goalSensor : X → E.SensorQuotient E.CanLink := E.projectSensor E.CanLink

/-- Finest sensor preserving the least attainable number of possibilities. -/
def rankSensor : X → E.SensorQuotient E.Meet := E.projectSensor E.Meet

variable [Finite X]

theorem factors_goalSensor_iff (sense : X → O) :
    (∃! g, g ∘ E.goalSensor = sense) ↔ E.SameGoals sense :=
  (E.projectSensor_iff E.CanLink sense).trans (E.sameGoals_iff_blocks sense).symm

theorem factors_rankSensor_iff (sense : X → O) :
    (∃! g, g ∘ E.rankSensor = sense) ↔ E.SameRank sense :=
  (E.projectSensor_iff E.Meet sense).trans (E.sameRank_iff sense).symm

theorem goalSensor_same : E.SameGoals E.goalSensor :=
  (E.sameGoals_iff_blocks _).mpr fun _ _ h r => Quot.sound
    (r := fun x y => E.together x y ∧ E.CanLink x y) ⟨h, r⟩

theorem rankSensor_same : E.SameRank E.rankSensor :=
  (E.sameRank_iff _).mpr fun _ _ h r => Quot.sound
    (r := fun x y => E.together x y ∧ E.Meet x y) ⟨h, r⟩

/-- Any resettable autonomous readout is coarser than the first
sensor. The first sensor is coarser than the second. -/
theorem sensor_chain :
    (∃! g, g ∘ E.goalSensor = E.code) ∧ (∃! g, g ∘ E.rankSensor = E.goalSensor) :=
  ⟨(E.factors_goalSensor_iff _).mpr (E.sameGoals_of_code _ ⟨id, rfl⟩),
    (E.factors_rankSensor_iff _).mpr E.goalSensor_same.sameRank⟩

theorem goalSensor_stable : E.Stable E.goalSensor := by
  intro x y eq a
  have ok : E.SameGoals (fun z => E.goalSensor (E.move z a)) := by
    apply E.sameGoals_of_blocks
    rintro s t ⟨D, best, hs, ht⟩ ⟨u, v, len, linked⟩
    obtain ⟨r, undo⟩ := Mark.undo (E := E) ⟨D, best⟩ [a]
    apply (E.sameGoals_iff_blocks _).mp E.goalSensor_same
    · exact ⟨_, best.follow [a], ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
    · refine ⟨r ++ u, r ++ v, by simp [len], ?_⟩
      rw [execute_append, execute_append, show E.execute r (E.move t a) = _ from undo t ht,
        show E.execute r (E.move s a) = _ from undo s hs]
      exact linked
  obtain ⟨g, rule, _⟩ := (E.factors_goalSensor_iff _).mpr ok
  exact (congrFun rule x).symm.trans ((congrArg g eq).trans (congrFun rule y))

theorem rankSensor_stable : E.Stable E.rankSensor := by
  intro x y eq a
  have ok : E.SameRank (fun z => E.rankSensor (E.move z a)) := by
    apply (E.sameRank_iff _).mpr
    rintro s t ⟨D, best, hs, ht⟩ ⟨u, v, len, hit⟩
    obtain ⟨r, undo⟩ := Mark.undo (E := E) ⟨D, best⟩ [a]
    apply (E.sameRank_iff _).mp E.rankSensor_same
    · exact ⟨_, best.follow [a], ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
    · refine ⟨r ++ u, r ++ v, by simp [len], ?_⟩
      rw [execute_append, execute_append, show E.execute r (E.move s a) = _ from undo s hs,
        show E.execute r (E.move t a) = _ from undo t ht]
      exact hit
  obtain ⟨g, rule, _⟩ := (E.factors_rankSensor_iff _).mpr ok
  exact (congrFun rule x).symm.trans ((congrArg g eq).trans (congrFun rule y))

/-- Combining two individually powerless sensors cannot create a new
attainable postcondition, even when their readings can be used repeatedly. -/
theorem sameGoals_pair_iff {V : Type} (p : X → O) (q : X → V) :
    E.SameGoals (fun x => (p x, q x)) ↔ E.SameGoals p ∧ E.SameGoals q := by
  simp only [sameGoals_iff_blocks, Prod.mk.injEq, forall_and]

theorem sameRank_pair_iff {V : Type} (p : X → O) (q : X → V) :
    E.SameRank (fun x => (p x, q x)) ↔ E.SameRank p ∧ E.SameRank q := by
  simp only [sameRank_iff, Prod.mk.injEq, forall_and]

end Rati.Physics.EditAction
