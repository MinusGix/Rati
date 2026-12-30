/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCompact

/-!
# Two finite versions of the announcement game

One version bounds the number of turns. A stronger certificate
also lists finitely many possible continuations and finitely many
test worlds at each node. Its branch tests use rational comparisons.
They are weak inequalities with positive slack in the corresponding
live mark or dominance inequality.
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

def Within (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :
    ℕ → ℕ → Gamble Φ ℚ → Prop
  | 0 => fun _ _ => False
  | k + 1 => Turn W eval D (Within W eval D k)

theorem Within.wins (h : Within W eval D k n a) : Wins W eval D n a := by
  induction k generalizing n a with
  | zero => exact (show False from h).elim
  | succ k ih =>
    rw [Within] at h
    obtain ⟨L, bid, low, hit⟩ := h
    exact Wins.play ⟨L, bid, low, fun p fit => (hit p fit).imp_right ih⟩

theorem Within.more (h : Within W eval D k n b)
    (le : ∀ w ∈ W.atDay n, value b (eval w) ≤ value a (eval w)) :
    Within W eval D k n a := by
  induction k generalizing n a b with
  | zero => exact (show False from h).elim
  | succ k ih =>
    rw [Within] at h ⊢
    obtain ⟨L, bid, low, hit⟩ := h
    have compare (p w) (hw : w ∈ W.atDay n) :
        value (next b p (L p)) (eval w) ≤ value (next a p (L p)) (eval w) := by
      rw [mark_next, mark_next]
      exact add_le_add_left (le w hw) _
    refine ⟨L, bid, fun p w hw => (low p w hw).trans (compare p w hw), fun p fit => ?_⟩
    rcases hit p fit with ⟨w, hw, gt⟩ | later
    · exact .inl ⟨w, hw, gt.trans_le (compare p w hw)⟩
    exact .inr (ih later fun w hw => compare p w (W.anti (Nat.le_succ _) hw))

def Gate (eval : World → Φ → ℚ) (T : Finset World) (d : ℚ) (a b : Gamble Φ ℚ) :=
  ∀ w ∈ T, 4*d ≤ value a (eval w) - value b (eval w) ∧
    value a (eval w) - value b (eval w) ≤ 6*d

def Hit (eval : World → Φ → ℚ) (T : Finset World) (d : ℚ) (a : Gamble Φ ℚ) :=
  ∃ w ∈ T, 1 + 4*d ≤ value a (eval w)

def Passes (eval : World → Φ → ℚ) (T : Finset World) (d : ℚ)
    (B : Finset (Gamble Φ ℚ)) (a : Gamble Φ ℚ) :=
  Hit eval T d a ∨ ∃ b ∈ B, Gate eval T d a b

def Node (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (X : ℕ → Gamble Φ ℚ → Prop)
    (n : ℕ) (a : Gamble Φ ℚ) :=
  ∃ (L : Request Φ) (T : Finset World) (d : ℚ) (B : Finset (Gamble Φ ℚ)),
    Bid Φ L ∧ (∀ p, Solvent W eval n (next a p (L p))) ∧
      (∀ w ∈ T, w ∈ W.atDay n) ∧ 0 < d ∧
      (∀ b ∈ B, X (n+1) b) ∧
      (∀ p, ∀ b ∈ B, Gate eval T d (next a p (L p)) b →
        ∀ w ∈ W.atDay n, value b (eval w) + d ≤ value (next a p (L p)) (eval w)) ∧
      ∀ p ∈ D n, Passes eval T d B (next a p (L p))

def Certificate (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) : ℕ → ℕ → Gamble Φ ℚ → Prop
  | 0 => fun _ _ => False
  | k + 1 => Node W eval D (Certificate W eval D k)

theorem Node.mono (h : Node W eval D X n a) (f : ∀ i b, X i b → Y i b) :
    Node W eval D Y n a := by
  obtain ⟨L, T, d, B, bid, low, live, pos, ready, fund, hit⟩ := h
  exact ⟨L, T, d, B, bid, low, live, pos, fun b hb => f _ b (ready b hb), fund, hit⟩

theorem Certificate.later (h : Certificate W eval D k n a) (le : k ≤ l) :
    Certificate W eval D l n a := by
  induction k generalizing n a l with
  | zero => exact (show False from h).elim
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l => exact Node.mono h (fun _ _ r => ih r (Nat.le_of_succ_le_succ le))

theorem Certificate.within (h : Certificate W eval D k n a) : Within W eval D k n a := by
  induction k generalizing n a with
  | zero => exact (show False from h).elim
  | succ k ih =>
    rw [Certificate] at h
    obtain ⟨L, T, d, B, bid, low, live, pos, ready, fund, hit⟩ := h
    rw [Within]
    refine ⟨L, bid, low, fun p fit => ?_⟩
    rcases hit p fit with ⟨w, hw, gt⟩ | ⟨b, hb, gate⟩
    · exact .inl ⟨w, live w hw, by linarith only [gt, pos]⟩
    refine .inr ((ih (ready b hb)).more fun w hw => ?_)
    exact (le_add_of_nonneg_right pos.le).trans
      (fund p b hb gate w (W.anti (Nat.le_succ _) hw))

end Announcement

end Rati.LogicalInduction.Compact
