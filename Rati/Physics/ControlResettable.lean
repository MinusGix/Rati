/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlRank

/-!
# The finest autonomous state description that admits a reset

A readout can be updated without consulting the rest of the state when
the edits respect its kernel. It admits a reset when some word fixes
its value independently of the starting state. In a finite machine,
join states that occur in the same minimum image and take connected
components. The resulting quotient admits a reset and determines every
other readout having both properties.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A V : Type} (E : EditAction X A)

/-- Stability refers to *edits*. No property of any subsequent
ordinary, unedited dynamics is required. -/
def Stable (read : X → V) : Prop :=
  ∀ x y, read x = read y → ∀ a, read (E.move x a) = read (E.move y a)

structure Resettable (read : X → V) : Prop where
  stable : E.Stable read
  reset : ∃ w, ∀ x y, read (E.execute w x) = read (E.execute w y)

/-- Values that can actually be forced. -/
def writes (read : X → V) : Set V := {m | ∃ w, ∀ x, read (E.execute w x) = m}

/-- Two states left possible together by a strongest guarantee. -/
def together (x y : X) : Prop := ∃ D, E.MinimalImage D ∧ x ∈ D ∧ y ∈ D

def overlap : Setoid X :=
  ⟨Relation.EqvGen E.together, Relation.EqvGen.is_equivalence _⟩

def Code := Quotient E.overlap

def code (x : X) : E.Code := Quotient.mk _ x

theorem code_onto : Function.Surjective E.code := Quotient.mk_surjective

theorem code_eq {x y : X} : E.code x = E.code y ↔ Relation.EqvGen E.together x y :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

theorem code_same {D : Set X} (h : E.MinimalImage D) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    E.code x = E.code y :=
  (E.code_eq).mpr (Relation.EqvGen.rel _ _ ⟨D, h, hx, hy⟩)

/-- An arbitrary deterministic readout of the connected components. -/
theorem factors_code_iff (read : X → V) :
    (∃! g, g ∘ E.code = read) ↔ ∀ x y, E.together x y → read x = read y := by
  constructor
  · rintro ⟨g, rfl, _⟩ x y ⟨D, ok, hx, hy⟩
    exact congrArg g (E.code_same ok hx hy)
  · intro ok
    have well (x y : X) (h : E.overlap x y) : read x = read y := by
      change Relation.EqvGen E.together x y at h
      induction h with
      | rel x y e => exact ok x y e
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ l r => exact l.trans r
    refine ⟨Quotient.lift read well, rfl, fun g eq => funext fun c => ?_⟩
    obtain ⟨x, rfl⟩ := E.code_onto c
    exact congrFun eq x

variable {E} {read : X → V}

theorem Stable.execute (h : E.Stable read) (w : List A) (x y : X) (eq : read x = read y) :
    read (E.execute w x) = read (E.execute w y) := by
  induction w generalizing x y with
  | nil => exact eq
  | cons a _ ih => exact ih _ _ (h x y eq a)

/-- Any minimal set of residual possibilities can be forced even
after an arbitrary prefix. This uses only minimality under inclusion. -/
theorem MinimalImage.after {D} (h : E.MinimalImage D) {w} (hit : E.image w = D) (v) :
    E.image (v ++ w) = D := by
  have sub : E.image (v ++ w) ⊆ D := hit ▸ E.image_subset v w
  exact Set.Subset.antisymm sub (h.2 _ sub ((E.can_iff_image _).mpr ⟨_, Set.Subset.rfl⟩))

theorem MinimalImage.realized {D} (h : E.MinimalImage D) : ∃ w, E.image w = D := by
  obtain ⟨w, sub⟩ := (E.can_iff_image D).mp h.1
  exact ⟨w, Set.Subset.antisymm sub
    (h.2 _ sub ((E.can_iff_image _).mpr ⟨_, Set.Subset.rfl⟩))⟩

/-- Prefix a reset before realizing the minimum image. Stability
propagates the reset and minimality keeps every point of that image. -/
theorem Resettable.factors (h : E.Resettable read) : ∃! g, g ∘ E.code = read := by
  apply (E.factors_code_iff read).mpr
  rintro x y ⟨D, ok, hx, hy⟩
  obtain ⟨u, reset⟩ := h.reset
  obtain ⟨w, hit⟩ := ok.realized
  rw [← ok.after hit u] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [execute_append, execute_append]
  exact h.stable.execute _ _ _ (reset a b)

variable [Finite X]

theorem MinimalImage.follow {D} (h : E.MinimalImage D) (v : List A) :
    E.MinimalImage (E.execute v '' D) := by
  obtain ⟨w, best, rfl⟩ := (E.minimal_iff_minimum D).mp h
  exact (E.minimal_iff_minimum _).mpr ⟨_, E.minimum_append best v, E.image_append w v⟩

variable (E)

theorem code_stable : E.Stable E.code := by
  intro x y eq a
  have h := E.code_eq.mp eq
  clear eq
  induction h with
  | rel x y e =>
    obtain ⟨D, best, hx, hy⟩ := e
    exact E.code_same (best.follow [a]) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

theorem code_resettable : E.Resettable E.code := by
  obtain ⟨w, best⟩ := E.exists_minimum
  have ok := (E.minimal_iff_minimum _).mpr ⟨w, best, rfl⟩
  exact ⟨E.code_stable, w, fun x y => E.code_same ok ⟨x, rfl⟩ ⟨y, rfl⟩⟩

/-- Universality for arbitrary output types. -/
theorem resettable_iff (stable : E.Stable read) :
    E.Resettable read ↔ ∃! g, g ∘ E.code = read := by
  refine ⟨fun h => h.factors, ?_⟩
  rintro ⟨g, rfl, _⟩
  obtain ⟨w, ok⟩ := E.code_resettable.reset
  exact ⟨stable, w, fun x y => congrArg g (ok x y)⟩

/-- Every edit acts on the quotient by a unique function. -/
theorem code_update (a : A) : ∃! g : E.Code → E.Code, ∀ x, g (E.code x) = E.code (E.move x a) := by
  obtain ⟨g, eq, uniq⟩ := (E.factors_code_iff (fun x => E.code (E.move x a))).mpr
    (fun _ _ e => E.code_stable _ _ (E.code_eq.mpr (Relation.EqvGen.rel _ _ e)) a)
  exact ⟨g, fun x => congrFun eq x, fun f h => uniq f (funext h)⟩

end Rati.Physics.EditAction
