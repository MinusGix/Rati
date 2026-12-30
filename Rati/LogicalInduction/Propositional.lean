/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Propositional expressions and changes of representation

The common fragment has atoms, negation and a parameterized family of binary
connectives. The carrier, interpretation and designated observations are
separate choices. Even involutivity of negation is optional.
-/

@[expose] public section

namespace Rati.LogicalInduction

inductive PropExpr (Atom Op : Type*) where
  | atom (a : Atom)
  | neg (x : PropExpr Atom Op)
  | binary (op : Op) (x y : PropExpr Atom Op)
  deriving Countable, DecidableEq

namespace PropExpr

variable {Atom Other Op V U : Type*}

/-- A carrier may be a set of truth degrees, pairs of evidence bits, or
expressions in a second language. -/
def fold (v : Atom → V) (negate : V → V) (combine : Op → V → V → V) :
    PropExpr Atom Op → V
  | .atom a => v a
  | .neg x => negate (fold v negate combine x)
  | .binary op x y => combine op (fold v negate combine x) (fold v negate combine y)

def subst (σ : Atom → PropExpr Other Op) : PropExpr Atom Op → PropExpr Other Op :=
  fold σ .neg .binary

theorem fold_subst (σ : Atom → PropExpr Other Op) (v : Other → V)
    (negate : V → V) (combine : Op → V → V → V) (x : PropExpr Atom Op) :
    fold v negate combine (subst σ x) =
      fold (fun a => fold v negate combine (σ a)) negate combine x := by
  unfold subst
  induction x <;> simp_all [fold]

/-- A representation map commuting with the local operations suffices for
every expression depth, including arbitrarily deep held-out expressions. -/
theorem transport (v : Atom → V) (f : V → U)
    (n : V → V) (c : Op → V → V → V) (n' : U → U) (c' : Op → U → U → U)
    (hn : ∀ a, f (n a) = n' (f a)) (hc : ∀ op a b, f (c op a b) = c' op (f a) (f b))
    (x : PropExpr Atom Op) :
    f (fold v n c x) = fold (f ∘ v) n' c' x := by
  induction x <;> simp_all [fold]

/-- Establish a semantic invariant once, locally at each operation. -/
theorem invariant (v : Atom → V) (n : V → V) (c : Op → V → V → V) (good : V → Prop)
    (atom_ok : ∀ a, good (v a)) (neg_ok : ∀ a, good a → good (n a))
    (op_ok : ∀ op a b, good a → good b → good (c op a b)) (x : PropExpr Atom Op) :
    good (fold v n c x) := by
  induction x with
  | atom a => exact atom_ok a
  | neg _ h => exact neg_ok _ h
  | binary op _ _ hx hy => exact op_ok op _ _ hx hy

end PropExpr
end Rati.LogicalInduction
