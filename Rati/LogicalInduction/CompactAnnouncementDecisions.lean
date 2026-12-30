/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementPlay

/-!
# Finite binary decisions on previous rows

Each date uses a finite decision tree. Each test compares one
expression on one earlier row with zero. Each leaf is an order
on the current quote alone. A strategy may use a different tree
on each date. There is no uniform bound across dates.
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

inductive Decision (n : ℕ) : (Market Φ ℚ → Portfolio Φ ℚ) → Prop
  | today {L : Request Φ} : Bid Φ L → Decision n (fun P => L (P n))
  | test {i : ℕ} {x : (Φ → ℚ) → ℚ} {f g : Market Φ ℚ → Portfolio Φ ℚ} :
      i < n → Scalar Φ x → Decision n f → Decision n g →
      Decision n (fun P => if x (P i) ≤ 0 then f P else g P)

def Program (z : Strategy Φ) := ∀ n, Decision n fun P => z P n

variable {f g : Market Φ ℚ → Portfolio Φ ℚ}

theorem Decision.emit (h : Decision n f) :
    ∃ t : Adaptive.Transcript Φ n, ∀ P, output t P = f P := by
  induction h with
  | today bid =>
    obtain ⟨d, le, run⟩ := bid.compile n
    exact ⟨.emit d le, run⟩
  | @test i x f g lt test _ _ left right =>
    obtain ⟨u, l⟩ := left
    obtain ⟨v, r⟩ := right
    obtain ⟨S, read⟩ := test.input
    obtain ⟨t, ok⟩ := read_set ⟨i, lt⟩ S (fun p => if x p ≤ 0 then u else v)
    refine ⟨t, fun P => ?_⟩
    obtain ⟨p, same, eq⟩ := ok P
    rw [eq, read p (P i) same]
    dsimp only
    split
    · apply l
    apply r

theorem Program.script (h : Program z) : Script z := fun n => (h n).emit

theorem Decision.zero (n) : Decision n (fun _ => (0 : Portfolio Φ ℚ)) := .today (.fixed 0)

theorem Program.zero : Program (fun _ _ => (0 : Portfolio Φ ℚ)) := Decision.zero

theorem Decision.add (h : Decision n f) (k : Decision n g) :
    Decision n (fun P => f P + g P) := by
  induction h with
  | today bid =>
    induction k with
    | today other => exact .today (bid.add other)
    | test lt x _ _ l r =>
      simp only [add_ite]
      exact .test lt x l r
  | test lt x _ _ l r =>
    simp only [ite_add]
    exact .test lt x l r

theorem Decision.scale (h : Decision n f) (c : ℚ) : Decision n (fun P => c • f P) := by
  induction h with
  | today bid => exact .today (bid.scale (.const c))
  | test lt x _ _ l r =>
    simp only [smul_ite]
    exact .test lt x l r

theorem Program.scale (h : Program z) (c : ℚ) : Program (fun P t => c • z P t) :=
  fun t => (h t).scale c

theorem Program.launch {F : Family Φ} (h : ∀ i, Program (F i)) : Program (Game.launch F) := by
  intro n
  simp only [Game.launch]
  generalize range (n + 1) = S
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Decision.zero (Φ := Φ) n)
  | @insert i S miss ih =>
    simp only [sum_insert miss]
    exact (h i n).add ih

end Announcement

end Rati.LogicalInduction.Compact
