/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementIntervalCrossing

/-!
# Two endpoint marks for a single claim

Live payoffs may fill out the interval between zero and one.
Only the existence of both extremes matters. An affine book is
bounded throughout the interval by the larger endpoint mark.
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

namespace Interval

open Game.Replay (Request)
open Endpoint (pay affine)

variable {l h t u z : ℚ} {L : Request Unit} {v : World → Unit → ℚ}
  {x : (Unit → ℚ) → ℚ} {g : Gamble Unit ℚ} {r : Unit → ℚ}

structure Spans (s : Set World) (v : World → Unit → ℚ) : Prop where
  unit : ∀ w ∈ s, 0 ≤ v w () ∧ v w () ≤ 1
  zero : ∃ w ∈ s, v w () = 0
  one : ∃ w ∈ s, v w () = 1

def mark (g : Gamble Unit ℚ) (t : ℚ) := value g (pay t)

theorem row_eq (r : Unit → ℚ) : pay (r ()) = r := by funext j; cases j; rfl

theorem position (g : Gamble Unit ℚ) (t : ℚ) :
    mark g t = (1-t)*mark g 0 + t*mark g 1 := by
  simp only [mark, affine]
  ring

theorem limit (ht : 0 ≤ t ∧ t ≤ 1) (left : mark g 0 ≤ c) (right : mark g 1 ≤ c) :
    mark g t ≤ c := by
  rw [position]
  exact (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left right ht.1)).trans_eq (by ring)

theorem floor (ht : 0 ≤ t ∧ t ≤ 1) (left : c ≤ mark g 0) (right : c ≤ mark g 1) :
    c ≤ mark g t := by
  rw [position]
  exact (show c = (1-t)*c + t*c by ring).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left right ht.1))

theorem cash (c t : ℚ) : mark (c, 0) t = c := value_cash ..

theorem price (g : Gamble Unit ℚ) (r : Unit → ℚ) : value g r = mark g (r ()) :=
  congrArg (value g) (row_eq r).symm

theorem change_at (g : Gamble Unit ℚ) (r : Unit → ℚ) (q : Portfolio Unit ℚ) (t : ℚ) :
    mark (next g r q) t = mark g t + q () * (t-r ()) := by
  unfold mark
  rw [mark_next]
  have eq u : Universal.value (pay u) q = q () * u := by
    have aux : 0 + Universal.value (pay u) q = 0 + q () * u := affine (0, q) u
    exact add_left_cancel aux
  rw [eq, show Universal.value r q = q () * r () from
    (congrArg (fun p => Universal.value p q) (row_eq r).symm).trans (eq _), mul_sub]

theorem Spans.low (span : Spans (W.atDay n) v) (sol : Solvent W v n g) :
    0 ≤ mark g 0 ∧ 0 ≤ mark g 1 := by
  obtain ⟨u, hu, left⟩ := span.zero
  obtain ⟨w, hw, right⟩ := span.one
  have a := sol u hu
  have b := sol w hw
  rw [price, left] at a
  rw [price, right] at b
  exact ⟨a, b⟩

theorem Spans.no_hit (span : Spans (W.atDay n) v) (left : mark g 0 ≤ 1)
    (right : mark g 1 ≤ 1) : ¬ High W v n g := by
  rintro ⟨w, hw, hit⟩
  rw [price] at hit
  exact hit.not_ge (limit (span.unit w hw) left right)

def Fits (l h : ℚ) (g : Gamble Unit ℚ) := mark g l ≤ 1-l ∧ mark g h ≤ h

def Slack (l h : ℚ) (g : Gamble Unit ℚ) :=
  Fits l h g ∧ (mark g l < 1-l ∨ mark g h < h)

theorem Fits.blocks (ok : Fits l h g) (band : Band l h) (left : l < 1) (right : 0 < h)
    (span : Spans (W.atDay n) v) (sol : Solvent W v n g) : ¬ High W v n g := by
  obtain ⟨a, b⟩ := span.low sol
  obtain ⟨lo, hi⟩ := ok
  rw [position] at lo hi
  apply span.no_hit
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr left)
    linarith only [lo, mul_nonneg band.left b]
  apply le_of_mul_le_mul_left _ right
  linarith only [hi, mul_nonneg (sub_nonneg.mpr band.right) a]

theorem small_gain (ht : 0 ≤ t ∧ t ≤ 1) (hp : 0 ≤ u ∧ u ≤ 1) (small : |z| ≤ ε) :
    z * (t-u) ≤ ε := by
  have diff : |t-u| ≤ 1 := abs_le.mpr
    ⟨by linarith only [ht.1, hp.2], by linarith only [ht.2, hp.1]⟩
  exact (le_abs_self _).trans ((abs_mul ..).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) diff).trans small))

end Interval

end Announcement

end Rati.LogicalInduction.Compact
