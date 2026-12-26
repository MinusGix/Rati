/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLabellingLimits
public import Rati.Physics.ControlFamilyProduct

/-!
# Independence of contexts versus a product of physical states

When a choice can change the outcome at exactly one input, any
nontrivial state decomposition would replicate the change across
multiple inputs. In particular, if there are two distinct responses
surviving all assignments of hidden labels, the external state has
exactly one intrinsic factor. Every cut of *input contexts* still works.
-/

@[expose] public section

namespace Rati.Physics

variable {M S K T : Type}

namespace Embedded.ControlFamily

/-- A single disagreement in one slice of a response table obstructs
every nontrivial product, even without assuming closure under merges. -/
theorem Split.projection_of_single {R : ControlFamily S K T} {d : S → S → S}
    (h : R.Split d) {k l : K} {t : T} {s : S}
    (diff : R.run k t s ≠ R.run l t s)
    (away : ∀ x, x ≠ s → R.run k t x = R.run l t x) :
    (∀ x y, d x y = x) ∨ ∀ x y, d x y = y := by
  by_cases fixed : ∀ a, d s a = s
  · left
    intro x y
    rw [← h.rect x x s y, (fixed y).trans (fixed x).symm, h.rect, h.diag]
  by_cases fixed' : ∀ b, d b s = s
  · right
    intro x y
    rw [← h.rect x s y y, (fixed' x).trans (fixed' y).symm, h.rect, h.diag]
  obtain ⟨a, ha⟩ := not_forall.mp fixed
  obtain ⟨b, hb⟩ := not_forall.mp fixed'
  have lft := away _ ha
  have rgt := away _ hb
  rw [h.preserve, h.preserve, away a (by rintro rfl; exact ha (h.diag _))] at lft
  rw [h.preserve, h.preserve, away b (by rintro rfl; exact hb (h.diag _))] at rgt
  have eq := congrArg₂ d lft rgt
  rw [h.rect, h.rect, h.diag, h.diag] at eq
  exact (diff eq).elim

/-- A one-coordinate representation accounts for every split. -/
theorem single_product (R : ControlFamily S K T) {k l : K} {t : T} {s : S}
    (diff : R.run k t s ≠ R.run l t s)
    (away : ∀ x, x ≠ s → R.run k t x = R.run l t x) :
    R.ProductView (V := fun _ : Unit => S) (fun _ => id) := by
  refine ⟨fun _ _ eq => congrFun eq (), fun _ => ⟨_, _, diff⟩, fun _ m n _ _ eq =>
    congrArg (R.run m n) eq, fun f => ⟨f (), fun _ => rfl⟩, fun f => ⟨f (), fun _ => rfl⟩, ?_⟩
  intro d ok
  rcases ok.projection_of_single diff away with a | b
  · exact ⟨Set.univ, fun x y => ⟨fun _ _ => a x y, fun _ h => (h trivial).elim⟩⟩
  · exact ⟨∅, fun x y => ⟨fun _ h => h.elim, fun _ _ => b x y⟩⟩

end Embedded.ControlFamily

namespace Labelling

variable (run : M → S → T → S)

/-- Choices are entire profiles available for every alignment. -/
def assured : Embedded.ControlFamily S (forced (V := fun _ => T → S) run) T :=
  ⟨fun f t s => f.val s t⟩

/-- Variation anywhere in the common menu rules out a nontrivial
physical split. No cardinality assumptions are needed. -/
theorem assured_product {f g : S → T → S}
    (h : f ∈ forced (V := fun _ => T → S) run)
    (k : g ∈ forced (V := fun _ => T → S) run) (diff : f ≠ g) :
    (assured run).ProductView (V := fun _ : Unit => S) (fun _ => id) := by
  have witness : ∃ s t, f s t ≠ g s t := by
    by_contra! eq
    exact diff (funext fun s => funext (eq s))
  obtain ⟨s, t, ne⟩ := witness
  have atS : f s ≠ g s := fun eq => ne (congrFun eq t)
  exact (assured run).single_product (k := ⟨f, h⟩) (l := ⟨g, k⟩) (t := t) (s := s) ne
    (fun x hx => congrFun (by_contra fun bad => hx (only_one h k bad atS)) t)

end Labelling
end Rati.Physics
