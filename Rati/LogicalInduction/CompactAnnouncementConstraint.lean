/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChoose

/-!
# The numerical constraints used at a node

The set of all rows that pass a fixed node is given by one weak
inequality on an expression. This is a closed condition on finitely
many input coordinates. Even a finite conjunction of such conditions
can be expressed as one test.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}
  {X Y : ℕ → Gamble Φ ℚ → Prop}

variable {A H₀ : Set (Φ → ℚ)} {E G : ℕ → Set (Φ → ℚ)}

def Constraint (A : Set (Φ → ℚ)) :=
  ∃ x, Scalar Φ x ∧ ∀ p, p ∈ A ↔ x p ≤ 0

theorem Constraint.all : Constraint (Set.univ : Set (Φ → ℚ)) :=
  ⟨_, .const 0, by simp⟩

theorem Constraint.empty : Constraint (∅ : Set (Φ → ℚ)) :=
  ⟨_, .const 1, by simp⟩

theorem Constraint.inter (h : Constraint A) (g : Constraint H₀) : Constraint (A ∩ H₀) := by
  obtain ⟨x, hx, px⟩ := h
  obtain ⟨y, hy, py⟩ := g
  exact ⟨_, hx.max hy, by simp only [Set.mem_inter_iff, px, py, max_le_iff, implies_true]⟩

theorem Constraint.union (h : Constraint A) (g : Constraint H₀) : Constraint (A ∪ H₀) := by
  obtain ⟨x, hx, px⟩ := h
  obtain ⟨y, hy, py⟩ := g
  have neg := Scalar.const (Φ := Φ) (-1)
  refine ⟨_, neg.mul ((neg.mul hx).max (neg.mul hy)), fun p => ?_⟩
  simp only [Set.mem_union, px, py, neg_one_mul, neg_nonpos, le_max_iff, neg_nonneg]

theorem Constraint.forall_mem {f : I → Set (Φ → ℚ)} (S : Finset I)
    (ok : ∀ i ∈ S, Constraint (f i)) : Constraint {p | ∀ i ∈ S, p ∈ f i} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (Constraint.all (Φ := Φ))
  | @insert i S miss ih =>
    rw [show {p | ∀ j ∈ insert i S, p ∈ f j} = f i ∩ {p | ∀ j ∈ S, p ∈ f j} by
      ext p
      simp]
    exact (ok i (mem_insert_self ..)).inter (ih fun _ h => ok _ (mem_insert_of_mem h))

theorem Constraint.exists_mem {f : I → Set (Φ → ℚ)} (S : Finset I)
    (ok : ∀ i ∈ S, Constraint (f i)) : Constraint {p | ∃ i ∈ S, p ∈ f i} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Constraint.empty (Φ := Φ))
  | @insert i S miss ih =>
    rw [show {p | ∃ j ∈ insert i S, p ∈ f j} = f i ∪ {p | ∃ j ∈ S, p ∈ f j} by
      ext p
      simp]
    exact (ok i (mem_insert_self ..)).union (ih fun _ h => ok _ (mem_insert_of_mem h))

theorem Constraint.finite (h : Constraint A) :
    ∃ F : Finset Φ, ∀ p q, (∀ i ∈ F, p i = q i) → (p ∈ A ↔ q ∈ A) := by
  obtain ⟨_, hx, spec⟩ := h
  obtain ⟨F, read⟩ := hx.input
  exact ⟨F, fun p q eq => by rw [spec, spec, read p q eq]⟩

theorem passing (bid : Bid Φ L) (eval : World → Φ → ℚ) (T : Finset World)
    (a : Gamble Φ ℚ) (d : ℚ) (B : Finset (Gamble Φ ℚ)) :
    Constraint {p | Passes eval T d B (next a p (L p))} := by
  refine Constraint.union
    (Constraint.exists_mem (f := fun w => {p | 1 + 4*d ≤ value (next a p (L p)) (eval w)}) T ?_)
    (Constraint.exists_mem (f := fun b => {p | Gate eval T d (next a p (L p)) b}) B ?_)
  · intro w _
    exact ⟨_, (Scalar.const (1 + 4*d)).sub (bid.mark a (eval w)), by simp⟩
  intro b _
  obtain ⟨x, ok, spec⟩ := gate_scalar bid eval T a b d
  exact ⟨x, ok, fun p => (spec p).symm⟩

end Announcement

end Rati.LogicalInduction.Compact
