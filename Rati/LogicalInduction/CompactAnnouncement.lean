/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementOrders

/-!
# The game with orders announced first

The trader submits a single expression rule for the current row.
Every rational row must leave the account solvent. For every
permitted row the new position must have a live mark above one
or continue to win tomorrow. The market moves after the rule
is fixed. The trade is exactly self-financing.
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

def trade (p : Φ → ℚ) (q : Portfolio Φ ℚ) : Gamble Φ ℚ :=
  (-Universal.value p q, q)

noncomputable def next (a : Gamble Φ ℚ) (p : Φ → ℚ) (q : Portfolio Φ ℚ) : Gamble Φ ℚ :=
  a + trade p q

theorem mark_trade (p : Φ → ℚ) (q : Portfolio Φ ℚ) (r : Φ → ℚ) :
    value (trade p q) r = Universal.value r q - Universal.value p q :=
  (sub_eq_neg_add ..).symm

theorem mark_next (a : Gamble Φ ℚ) (p : Φ → ℚ) (q : Portfolio Φ ℚ) (r : Φ → ℚ) :
    value (next a p q) r = value a r + (Universal.value r q - Universal.value p q) := by
  rw [next, value_add, mark_trade]

theorem self_financing (a : Gamble Φ ℚ) (p : Φ → ℚ) (q : Portfolio Φ ℚ) :
    value (next a p q) p = value a p := by
  rw [mark_next, sub_self, add_zero]

theorem mark_scale (a : Gamble Φ ℚ) (p r : Φ → ℚ) (q : Portfolio Φ ℚ) (x : ℚ) :
    value (next a p (x • q)) r = (1 - x) * value a r + x * value (next a p q) r := by
  rw [mark_next, mark_next, Universal.value_smul, Universal.value_smul]
  ring

theorem Bid.mark (h : Bid Φ L) (a : Gamble Φ ℚ) (r : Φ → ℚ) :
    Scalar Φ (fun p => value (next a p (L p)) r) := by
  simp only [mark_next]
  exact (Scalar.const _).add ((h.pay r).sub h.cost)

def Turn (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (X : ℕ → Gamble Φ ℚ → Prop) (n : ℕ) (a : Gamble Φ ℚ) :=
  ∃ L, Bid Φ L ∧ (∀ p, Solvent W eval n (next a p (L p))) ∧
    ∀ p ∈ D n, High W eval n (next a p (L p)) ∨ X (n+1) (next a p (L p))

def Wins (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) :=
  ∀ X : ℕ → Gamble Φ ℚ → Prop, (∀ i b, Turn W eval D X i b → X i b) → X n a

theorem Wins.play (h : Turn W eval D (Wins W eval D) n a) :
    Wins W eval D n a := by
  obtain ⟨L, ok, low, high⟩ := h
  intro X step
  exact step n a ⟨L, ok, low, fun p fit => (high p fit).imp_right fun go => go X step⟩

theorem Wins.more (h : Wins W eval D n b)
    (le : ∀ w ∈ W.atDay n, value b (eval w) ≤ value a (eval w)) :
    Wins W eval D n a := by
  apply h (fun i x => ∀ y, (∀ w ∈ W.atDay i, value x (eval w) ≤ value y (eval w)) →
    Wins W eval D i y) _ a le
  rintro i x ⟨L, ok, low, high⟩ y better
  have compare (p w) (hw : w ∈ W.atDay i) :
      value (next x p (L p)) (eval w) ≤ value (next y p (L p)) (eval w) := by
    rw [mark_next, mark_next]
    exact add_le_add_left (better w hw) _
  apply Wins.play
  refine ⟨L, ok, fun p w hw => (low p w hw).trans (compare p w hw), fun p fit => ?_⟩
  rcases high p fit with ⟨w, hw, big⟩ | later
  · exact .inl ⟨w, hw, big.trans_le (compare p w hw)⟩
  exact .inr (later _ fun w hw => compare p w (W.anti (Nat.le_succ _) hw))

theorem defend (safe : ¬ Wins W eval D n a) (ok : Bid Φ L)
    (low : ∀ p, Solvent W eval n (next a p (L p))) :
    ∃ p ∈ D n, (∀ w ∈ W.atDay n, value (next a p (L p)) (eval w) ≤ 1) ∧
      ¬ Wins W eval D (n+1) (next a p (L p)) := by
  by_contra miss
  apply safe
  apply Wins.play
  refine ⟨L, ok, low, fun p hp => ?_⟩
  by_cases win : Wins W eval D (n+1) (next a p (L p))
  · exact .inr win
  by_cases goal : High W eval n (next a p (L p))
  · exact .inl goal
  exact (miss ⟨p, hp, fun w hw => le_of_not_gt fun gt => goal ⟨w, hw, gt⟩, win⟩).elim

def Viable (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
    ∃ n c, 0 < c ∧ ¬ Wins W eval D n (c, 0)

end Announcement

end Rati.LogicalInduction.Compact
