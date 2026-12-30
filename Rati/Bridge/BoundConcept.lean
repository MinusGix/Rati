/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ContextLearning

/-!
# Concepts determined by bound queries

A term is observed by asking which targets bound it. The three proof
roles sought by `examples/OrderHints.lean` can yield a compositional rule
for answering all such queries. Reversing the relation gives the dual.
-/

@[expose] public section

namespace Rati.Bridge.BoundConcept

open Rati.Condensation.ContextLearning (future)

variable {X M : Type} (R : X → X → Prop) (op : X → X → X)

def Rule : Prop := ∀ x y z, R (op x y) z ↔ R x z ∧ R y z

structure Hints : Prop where
  left : ∀ x y, R x (op x y)
  right : ∀ x y, R y (op x y)
  combine : ∀ x y z, R x z → R y z → R (op x y) z

/-- Transitivity only for chains starting at one of the two inputs
and passing through their proposed bound. -/
def Through : Prop :=
  ∀ x y w z, (w = x ∨ w = y) → R w (op x y) → R (op x y) z → R w z

def row (x : X) : X → Prop := fun z => R x z

def Answers (store : X → M) : Prop :=
  ∃ decode : M → X → Prop, ∀ x z, decode (store x) z ↔ R x z

theorem answers_iff (store : X → M) :
    Answers R store ↔ Function.FactorsThrough (row R) store := by
  constructor
  · rintro ⟨decode, ok⟩ x y same
    funext z
    exact propext ((ok x z).symm.trans (same.symm ▸ ok y z))
  · intro h
    let fallback : M → X → Prop := fun _ _ => False
    exact ⟨Function.extend store (row R) fallback,
      fun x z => iff_of_eq (congrFun (h.extend_apply fallback x) z)⟩

/-- Compose at either input position, fixing the other argument. -/
def step (x : X) : X ⊕ X → X
  | .inl y => op x y
  | .inr y => op y x

variable {R op}

/-- With the three hints, the restricted transitivity condition is exact. -/
theorem Hints.rule_iff (h : Hints R op) : Rule R op ↔ Through R op := by
  constructor
  · rintro rule x y w z (rfl | rfl) _ bound
    · exact ((rule _ _ _).mp bound).1
    · exact ((rule _ _ _).mp bound).2
  · intro through x y z
    exact ⟨fun b => ⟨through x y x z (.inl rfl) (h.left x y) b,
      through x y y z (.inr rfl) (h.right x y) b⟩, fun p => h.combine x y z p.1 p.2⟩

namespace Rule

variable (law : Rule R op)
include law

/-- In the other direction only outputs of the operation need to be reflexive. -/
theorem hints_iff : Hints R op ↔ ∀ x y, R (op x y) (op x y) := by
  refine ⟨fun h x y => h.combine x y _ (h.left x y) (h.right x y), fun refl => ?_⟩
  exact ⟨fun x y => ((law _ _ _).mp (refl x y)).1,
    fun x y => ((law _ _ _).mp (refl x y)).2,
    fun x y z hx hy => (law x y z).mpr ⟨hx, hy⟩⟩

theorem compose (x y : X) :
    row R (op x y) = fun z => row R x z ∧ row R y z :=
  funext fun z => propext (law x y z)

theorem congr {x y x' y' : X} (hx : row R x = row R x') (hy : row R y = row R y') :
    row R (op x y) = row R (op x' y') := by
  rw [law.compose, law.compose, hx, hy]

/-- No new distinctions are required for any future sequence of compositions. -/
theorem answers_iff_future (store : X → M) :
    Answers R store ↔ Function.FactorsThrough (future (step op) (row R)) store := by
  rw [answers_iff]
  constructor
  · intro h x y eq
    have same := h eq
    funext ctx
    clear eq
    induction ctx generalizing x y with
    | nil => exact same
    | cons a ctx ih =>
      apply ih
      cases a with
      | inl z => exact law.congr same rfl
      | inr z => exact law.congr rfl same
  · exact fun h _ _ eq => congrFun (h eq) []

theorem comm (x y : X) : row R (op x y) = row R (op y x) := by
  simp only [law.compose, and_comm]

theorem idem (x : X) : row R (op x x) = row R x := by
  simp only [law.compose, and_self]

theorem assoc (x y z : X) : row R (op (op x y) z) = row R (op x (op y z)) := by
  simp only [law.compose, and_assoc]

theorem laws (separates : Function.Injective (row R)) :
    Std.Commutative op ∧ Std.IdempotentOp op ∧ Std.Associative op :=
  ⟨⟨fun x y => separates (law.comm x y)⟩, ⟨fun x => separates (law.idem x)⟩,
    ⟨fun x y z => separates (law.assoc x y z)⟩⟩

end Rule

end Rati.Bridge.BoundConcept
