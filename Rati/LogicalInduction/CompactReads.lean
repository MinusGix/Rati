/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSelection

/-!
# Reading finitely many coordinates

An observation determines a finite set of needed coordinates at
each input. No order, computability or numerical continuity is assumed.
The set may be chosen after reading earlier answers.
-/

namespace Rati.LogicalInduction.Compact

open Finset

variable {C V X Y A : Type*} {f : (C → V) → X} {g : (C → V) → Y}

def Reads (f : (C → V) → X) : Prop :=
  ∀ x, ∃ F : Finset C, ∀ y, (∀ c ∈ F, x c = y c) → f x = f y

namespace Reads

theorem const (a : X) : Reads (fun _ : C → V => a) :=
  fun _ => ⟨∅, fun _ _ => rfl⟩

theorem get (c : C) : Reads (fun x : C → V => x c) :=
  fun _ => ⟨{c}, fun _ agree => agree c (mem_singleton_self _)⟩

theorem map (h : Reads f) (u : X → Y) : Reads (fun x => u (f x)) := by
  intro x
  obtain ⟨F, good⟩ := h x
  exact ⟨F, fun y eq => congrArg u (good y eq)⟩

/-- After learning one value, choose what else to read. -/
theorem bind (h : Reads f) {u : X → (C → V) → Y} (next : ∀ a, Reads (u a)) :
    Reads (fun x => u (f x) x) := by
  classical
  intro x
  obtain ⟨F, good⟩ := h x
  obtain ⟨G, step⟩ := next (f x) x
  refine ⟨F ∪ G, fun y agree => ?_⟩
  dsimp only
  rw [← good y (fun _ mem => agree _ (mem_union_left _ mem))]
  exact step y fun _ mem => agree _ (mem_union_right _ mem)

theorem pair (h : Reads f) (k : Reads g) : Reads (fun x => (f x, g x)) :=
  h.bind (u := fun a x => (a, g x)) fun a => k.map (Prod.mk a)

theorem finite {u : A → (C → V) → X} (h : ∀ a, Reads (u a)) (s : Finset A) (x : C → V) :
    ∃ F : Finset C, ∀ y, (∀ c ∈ F, x c = y c) → ∀ a ∈ s, u a x = u a y := by
  classical
  choose t ok using fun a => h a x
  refine ⟨s.biUnion t, fun y agree a ha => ok a y fun c hc => ?_⟩
  exact agree c (mem_biUnion.mpr ⟨a, ha, hc⟩)

/-- Substitution preserves finite reading, including for an infinite
table of auxiliary answers. -/
theorem comp {u : (C → V) → A → X} {w : (A → X) → Y}
    (h : Reads w) (k : ∀ a, Reads (fun x => u x a)) : Reads (fun x => w (u x)) := by
  intro x
  obtain ⟨S, step⟩ := h (u x)
  obtain ⟨F, ok⟩ := finite (u := fun a x => u x a) k S x
  exact ⟨F, fun y agree => step _ (ok y agree)⟩


/-- On finite menus pointwise dependence gives one finite read set
for all allowed inputs, even when the original reads are adaptive. -/
theorem uniform (h : Reads f) (menu : C → Finset V) :
    ∃ F : Finset C, ∀ x, (∀ c, x c ∈ menu c) →
      ∀ y, (∀ c ∈ F, x c = y c) → f x = f y := by
  classical
  by_contra! fail
  let miss (s : Finset C) (x : C → V) :=
    ∃ y, (∀ c ∈ s, x c = y c) ∧ f x ≠ f y
  have trials (S : Finset (Finset C)) (F : Finset C) :
      ∃ x : C → V, (∀ s ∈ S, miss s x) ∧ ∀ c ∈ F, x c ∈ menu c := by
    obtain ⟨x, allowed, y, matchAll, ne⟩ := fail (S.biUnion id)
    exact ⟨x, fun s hs => ⟨y, fun c hc =>
      matchAll c (mem_biUnion.mpr ⟨s, hs, hc⟩), ne⟩, fun _ _ => allowed _⟩
  obtain ⟨x, _, hits⟩ := select menu miss trials
  obtain ⟨s, eq⟩ := h x
  obtain ⟨z, bad, same⟩ := hits {s} s
  obtain ⟨y, agree, ne⟩ := bad s (mem_singleton_self _)
  exact ne ((eq z same).symm.trans (eq y fun c hc => (same c hc).trans (agree c hc)))

end Reads

end Rati.LogicalInduction.Compact
