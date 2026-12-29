/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementClearing
import Mathlib.Data.Rat.Sqrt

/-!
# A continuous order that never vanishes at a rational price

Mark two possible values of a portfolio. The order buys below
an irrational threshold strictly between them and sells above.
It uses only rational expression primitives. Its magnitude is
bounded even at prices far outside the payoff range.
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

namespace UnitStake

open Game.Replay (Request)

variable {A : Set (Φ → ℚ)} {F : Finset (Portfolio Φ ℚ)}
  {q : Portfolio Φ ℚ} {l h t x y : ℚ} {L : Request Φ}

def level (l h t : ℚ) := max 0 ((t-l) * (2 / (h-l)))

def sign (l h t : ℚ) := max (-2) (2 - level l h t * level l h t)

theorem sign_scalar (q : Portfolio Φ ℚ) (l h : ℚ) :
    Scalar Φ (fun p => sign l h (Universal.value p q)) := by
  have z : Scalar Φ (fun p => level l h (Universal.value p q)) :=
    (Scalar.const _).max (((Scalar.cost q).sub (.const _)).mul (.const _))
  exact (Scalar.const _).max ((Scalar.const _).sub (z.mul z))

theorem no_zero (l h t : ℚ) : sign l h t ≠ 0 := by
  have irrational : ¬ IsSquare (2:ℚ) := by decide +kernel
  unfold sign
  rcases max_choice (-2:ℚ) (2 - level l h t * level l h t) with left | right
  · rw [left]
    norm_num
  rw [right]
  exact fun eq => irrational ⟨_, sub_eq_zero.mp eq⟩

theorem below (lt : l < h) (le : t ≤ l) : sign l h t = 2 := by
  have z : level l h t = 0 :=
    max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
      (div_nonneg (by norm_num) (sub_pos.mpr lt).le))
  norm_num [sign, z]

theorem above (lt : l < h) (le : h ≤ t) : sign l h t = -2 := by
  have hp := sub_pos.mpr lt
  have high : 2 ≤ level l h t := by
    unfold level
    apply LE.le.trans _ (le_max_right ..)
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [le]
  exact max_eq_left (by nlinarith only [high])

theorem direction (lt : l < h) (t : ℚ) :
    (0 < sign l h t ∧ t < h) ∨ (sign l h t < 0 ∧ l < t) := by
  rcases lt_or_gt_of_ne (no_zero l h t) with neg | pos
  · refine .inr ⟨neg, lt_of_not_ge fun le => ?_⟩
    rw [below lt le] at neg
    norm_num at neg
  refine .inl ⟨pos, lt_of_not_ge fun le => ?_⟩
  rw [above lt le] at pos
  norm_num at pos

theorem gain_bound (lt : l < h) (low : -K ≤ l) (high : h ≤ K)
    (hw : |y| ≤ K) (t : ℚ) : -(4*K) ≤ sign l h t * (y-t) := by
  have nn := (abs_nonneg _).trans hw
  rcases direction lt t with ⟨pos, upper⟩ | ⟨neg, lower⟩
  · have size : sign l h t ≤ 2 :=
      max_le (by norm_num) (sub_le_self _ (mul_self_nonneg _))
    have part := mul_le_mul_of_nonneg_left
      (show -(2*K) ≤ y-t by linarith only [(abs_le.mp hw).1, upper, high]) pos.le
    linarith only [part, mul_le_mul_of_nonneg_right size nn]
  have size : -2 ≤ sign l h t := le_max_left ..
  have part := mul_le_mul_of_nonpos_left
    (show y-t ≤ 2*K by linarith only [(abs_le.mp hw).2, lower, low]) neg.le
  linarith only [part, mul_le_mul_of_nonneg_right size nn]

end UnitStake

end Announcement

end Rati.LogicalInduction.Compact
