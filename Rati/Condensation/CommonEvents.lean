/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.CommonPart
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Events shared by a family of discrete observations

Use the full power set on every observation alphabet. The results
apply to arbitrary context types. Only the family of views is finite.
-/

@[expose] public section

namespace Rati.Condensation
open scoped MeasureTheory

/-- The σ-algebra read by seeing the exact value of a record. -/
abbrev events {E Z : Type} (f : E → Z) : MeasurableSpace E :=
  MeasurableSpace.comap f ⊤

variable {E X Y D : Type} {f : E → X} {g : E → Y} {s : Set E}

theorem event_iff :
    MeasurableSet[events f] s ↔ Function.FactorsThrough (fun w => w ∈ s) f := by
  constructor
  · rintro ⟨t,_,rfl⟩ x y h
    exact congrArg (· ∈ t) h
  intro h
  refine ⟨f '' s,trivial,?_⟩
  ext x
  exact ⟨fun ⟨y,hy,e⟩ => (h e).mp hy,fun hx => ⟨x,hx,rfl⟩⟩

theorem events_le_iff : events f ≤ events g ↔ Function.FactorsThrough f g := by
  constructor
  · intro h x y eq
    have m : MeasurableSet[events f] {z | f x = f z} :=
      event_iff.mpr fun a b h => congrArg (f x = ·) h
    exact (event_iff.mp (h _ m) eq).mp rfl
  intro h t ht
  exact event_iff.mpr fun _ _ e => event_iff.mp ht (h e)

theorem events_comap (f : E → X) (e : D → E) :
    MeasurableSpace.comap e (events f) = events (f ∘ e) := by
  rw [events,events,MeasurableSpace.comap_comp]

variable {I : Type} {Z : I → Type} (obs : (i : I) → E → Z i) (A : Finset I)

/-- All and only the events readable from every selected report.
The case of an empty menu gives the full power set. -/
theorem events_part :
    events (part obs A) = ⨅ i ∈ A, events (obs i) := by
  apply MeasurableSpace.ext
  intro t
  simp only [MeasurableSpace.measurableSet_iInf,event_iff,universal]

/-- Discard impossible worlds before intersecting events. A different
representative off the support is allowed for each report. -/
theorem supported_events (e : D → E) :
    events (part (fun i => obs i ∘ e) A) =
      ⨅ i ∈ A, MeasurableSpace.comap e (events (obs i)) := by
  simp only [events_part,events_comap]

/-- Intersecting first can lose events. It works exactly when every
pair of retained worlds connected in the old graph still has a path
entirely in the restricted graph. -/
theorem restrict_intersection_iff (e : D → E) :
    MeasurableSpace.comap e (⨅ i ∈ A, events (obs i)) =
      (⨅ i ∈ A, MeasurableSpace.comap e (events (obs i))) ↔
    ∀ a b, Linked obs A (e a) (e b) → Linked (fun i => obs i ∘ e) A a b := by
  rw [← events_part,← supported_events,events_comap]
  have l := events_le_iff.mpr (restrict obs A e)
  rw [le_antisymm_iff, and_iff_right l, events_le_iff]
  exact ⟨fun h a b m => (part_eq_iff _ _ _ _).mp (h ((part_eq_iff obs A _ _).mpr m)),
    fun h a b m => (part_eq_iff _ _ _ _).mpr (h a b ((part_eq_iff obs A _ _).mp m))⟩

end Rati.Condensation
