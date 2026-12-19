/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFull

/-!
# Decomposing a menu of whole responses

Each available implementation determines a family of transformations.
A single implementation must match the entire requested family. For
example it could be one initial register value and its whole time course.
No sequential composition, waiting, feedback or reset is assumed.

To reuse the Boolean algebra of control decompositions we represent
central selectors exactly as the decompositions of an auxiliary blind
plant. Its commands are retractions onto a base state. These commands
are a proof device and need not be available in the original system.
-/

@[expose] public section

namespace Rati.Physics.Embedded

/-- K indexes the allowed choices. The tag T may be a time, a trial,
or any index across which the choice must remain the same. -/
structure ControlFamily (S K T : Type) where
  run : K → T → S → S

namespace ControlFamily

variable {S K T : Type} (R : ControlFamily S K T)

/-- No flow between the factors. A *single* choice splices two complete
responses, simultaneously for every tag and every starting state. -/
structure Split (d : S → S → S) : Prop where
  diag : ∀ x, d x x = x
  rect : ∀ x y z w, d (d x y) (d z w) = d x w
  preserve : ∀ k t x y, R.run k t (d x y) = d (R.run k t x) (R.run k t y)
  merge : ∀ i j, ∃ k, ∀ t s, R.run k t s = d (R.run i t s) (R.run j t s)

/-- Compatibility of two proposed replacements. -/
def Interchange (d e : S → S → S) : Prop :=
  ∀ x y z w, d (e x y) (e z w) = e (d x z) (d y w)

/-- The splits which admit joint coordinates with each other split. -/
def Central (d : S → S → S) : Prop :=
  R.Split d ∧ ∀ e, R.Split e → Interchange d e

/-- A common coordinate system will require this of the entire family. -/
def Compatible : Prop := ∀ d, R.Split d → ∀ e, R.Split e → Interchange d e

variable {R} {d e g : S → S → S}

theorem Interchange.symm (h : Interchange d e) : Interchange e d :=
  fun x y z w => (h x z y w).symm

theorem Split.merge_inputs (h : R.Split d) (i j : K) :
    ∃ k, ∀ t x y, R.run k t (d x y) = d (R.run i t x) (R.run j t y) := by
  obtain ⟨k, eq⟩ := h.merge i j
  exact ⟨k, fun t x y => by rw [h.preserve, eq, eq, h.rect]⟩

/-- Combining three central selectors gives a central selector.
This includes taking meets and composing their associated retractions. -/
theorem Central.combine (a : R.Central d) (b : R.Central e) (c : R.Central g) :
    R.Central (fun x y => d (e x y) (g x y)) := by
  refine ⟨⟨fun x => ?_, fun x y z w => ?_, fun k t x y => ?_, fun i j => ?_⟩, ?_⟩
  · rw [b.1.diag, c.1.diag, a.1.diag]
  · rw [b.2 _ a.1, c.2 _ a.1, a.1.rect, b.1.rect, c.1.rect]
  · rw [a.1.preserve, b.1.preserve, c.1.preserve]
  · obtain ⟨u, ue⟩ := b.1.merge i j
    obtain ⟨v, vg⟩ := c.1.merge i j
    obtain ⟨w, wd⟩ := a.1.merge u v
    exact ⟨w, fun t s => by rw [wd, ue, vg]⟩
  · intro f hf x y z w
    dsimp only
    rw [b.2 _ hf, c.2 _ hf, a.2 _ hf]

variable (R)

def Selector := {d : S → S → S // R.Central d}

def keep : R.Selector :=
  ⟨fun x _ => x, ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun i _ => ⟨i, fun _ _ => rfl⟩⟩, fun _ _ _ _ _ _ => rfl⟩

def clear : R.Selector :=
  ⟨fun _ y => y, ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ j => ⟨j, fun _ _ => rfl⟩⟩, fun _ _ _ _ _ _ => rfl⟩

variable (base : S)

/-- Retract to the chosen side of a central split, putting the other
side at a reference state. The original responses are left untouched. -/
def retractions : Plant S Unit R.Selector :=
  ⟨fun _ => (), fun x a => a.val x base⟩

private theorem collapse {n : ℕ} {f : S → S} (ok : (R.retractions base).Implements n f) :
    ∃ d : R.Selector, ∀ x, f x = d.val x base := by
  obtain ⟨p, rfl⟩ := ok
  induction p with
  | done => exact ⟨R.keep, fun _ => rfl⟩
  | step send next ih =>
    obtain ⟨e, eq⟩ := ih ()
    exact ⟨⟨_, e.property.combine (send ()).property R.clear.property⟩,
      fun x => eq ((send ()).val x base)⟩

private theorem execute (n : ℕ) (d : R.Selector) :
    (R.retractions base).Implements (n + 1) (fun x => d.val x base) := by
  have stay (k : ℕ) : (R.retractions base).Implements k id := by
    induction k with
    | zero => exact ⟨.done, rfl⟩
    | succ k ih => exact ih.seq (g := id) ⟨Plan.finish R.keep [], rfl⟩
  exact (stay n).seq (g := fun x => d.val x base) ⟨Plan.finish d [], rfl⟩

theorem coordinated : (R.retractions base).CommonCoordinates :=
  (R.retractions base).common_of_synchronizing
    (Plant.Decomposition.synchronizing_of_reset (s := base)
      (R.execute base 0 R.keep) (R.execute base 0 R.clear))

/-- Every central selector acts as an ordinary timed decomposition
of the auxiliary plant. -/
def realize (a : R.Selector) : (R.retractions base).Decomposition where
  pick := a.val
  diag := a.property.1.diag
  rect := a.property.1.rect
  preserve := by
    intro n f ok x y
    obtain ⟨d, eq⟩ := R.collapse base ok
    rw [eq, eq, eq]
    simpa only [a.property.1.diag] using d.property.2 _ a.property.1 x y base base
  merge := by
    rintro (_ | n) f g ok ok'
    · obtain ⟨p, rfl⟩ := ok
      obtain ⟨q, rfl⟩ := ok'
      cases p
      cases q
      exact ⟨.done, funext fun x => (a.property.1.diag x).symm⟩
    · obtain ⟨d, eq⟩ := R.collapse base ok
      obtain ⟨e, eq'⟩ := R.collapse base ok'
      simp only [eq, eq']
      exact R.execute base n ⟨_, a.property.combine d.property e.property⟩

private theorem determined {O A : Type} {P : Plant S O A} (a b : P.Center)
    (eq : ∀ x, a.split.pick x base = b.split.pick x base) : a = b := by
  have le (u v : P.Center) (ok : ∀ x, u.split.pick x base = v.split.pick x base) : u ≤ v := by
    intro x y same
    have rep (x : S) : u.split.left (v.split.pick x base) x :=
      ok x ▸ u.split.pick_left x base
    exact u.split.left.trans (u.split.left.symm (rep x))
      ((congrFun same base).symm ▸ rep y)
  exact le_antisymm (le _ _ eq) (le _ _ fun x => (eq x).symm)

/-- There are no extra splits. Mixing the identity with a constant
at one tick recovers the selector at the base. Compatibility recovers
the whole selector from this restriction. -/
theorem central_of_retraction (a : (R.retractions base).Decomposition) : R.Central a.pick := by
  obtain ⟨d, eq⟩ := R.collapse base
    (a.merge 1 _ _ (R.execute base 0 R.keep) (R.execute base 0 R.clear))
  have same : a = R.realize base d :=
    congrArg Subtype.val (determined base
      (⟨a, (R.coordinated base).compatible a⟩ : (R.retractions base).Center)
      ⟨_, (R.coordinated base).compatible (R.realize base d)⟩ eq)
  rw [same]
  exact d.property

/-- This identifies the actual central selectors independently of base. -/
theorem central_iff (d : S → S → S) :
    R.Central d ↔ ∃ a : (R.retractions base).Center, a.split.pick = d := by
  constructor
  · intro ok
    let a := R.realize base ⟨d, ok⟩
    exact ⟨⟨a, (R.coordinated base).compatible _⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact R.central_of_retraction base a.split

end ControlFamily
end Rati.Physics.Embedded
