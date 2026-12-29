/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementWait

/-!
# A critical stake on a single open interval

The menu is the same every day. A quote high enough to defend
one quarter through a given finite date is still in the menu.
The limit of these quotes is excluded.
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

namespace Endpoint

variable {w q h u : ℚ} {r : Unit → ℚ} {b₀ : Gamble Unit ℚ}

def lower (n : ℕ) : ℚ := 1 / 3 - 1 / (n + (3:ℚ))

theorem rising : Monotone lower := by
  intro i j le
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity : 0 < i + (3:ℚ))
    (add_le_add_left (by exact_mod_cast le : (i:ℚ) ≤ j) 3)) _

theorem nonneg (n : ℕ) : 0 ≤ lower n := by
  simpa [lower] using rising (Nat.zero_le n)

theorem below (n : ℕ) : lower n < 1 / 3 :=
  sub_lt_self _ (by positivity)

def worlds : WorldStream ℚ where
  atDay n := Set.Icc (lower n) 1
  anti _ _ le _ hw := ⟨(rising le).trans hw.1, hw.2⟩

def pay (w : ℚ) (_ : Unit) := w

def menus (_ : ℕ) := {p : Unit → ℚ | 0 < p () ∧ p () < 1 / 2}

theorem top (n : ℕ) : (1:ℚ) ∈ worlds.atDay n := ⟨(below n).le.trans (by norm_num), le_rfl⟩

theorem cap (n) : FiniteUpside (worlds.atDay n) pay Set.univ := by
  apply Universal.finiteUpside_of_bounded
  intro _
  refine ⟨1, fun w hw => ?_⟩
  rw [pay, abs_of_nonneg ((nonneg n).trans hw.1)]
  exact hw.2

theorem affine (b : Gamble Unit ℚ) (w : ℚ) :
    value b (pay w) = b.1 + b.2 () * w := by
  have eq : b.2 = Finsupp.single () (b.2 ()) := by
    apply Finsupp.ext
    rintro ⟨⟩
    simp
  change b.1 + Universal.value (pay w) b.2 = _
  exact congrArg (b.1 + ·) ((congrArg (Universal.value (pay w)) eq).trans
    (Universal.value_single ..))

theorem bound (lo : 1 / 4 + 3 / 4 * lower n ≤ q) (hi : q ≤ 1 / 2)
    (sol : Solvent worlds pay n b₀) (hw : w ∈ worlds.atDay n) :
    1 / 4 * value b₀ (pay w) ≤ value b₀ (pay q) := by
  let v := (4*q - w) / 3
  have live : v ∈ worlds.atDay n := by
    constructor
    · unfold v
      linarith only [lo, hw.2]
    unfold v
    linarith only [hi, hw.1, nonneg n]
  have mix : value b₀ (pay q) = 1 / 4 * value b₀ (pay w) + 3 / 4 * value b₀ (pay v) := by
    simp only [affine, v]
    ring
  rw [mix]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sol v live))

theorem no_deadline (n k : ℕ) : ¬ Within worlds pay menus k n (1 / 4, 0) := by
  let q := 1 / 4 + 3 / 4 * lower (n+k)
  have hi : q < 1 / 2 := by unfold q; linarith only [below (n+k)]
  refine defend_window (p := pay q) (c := 1 / 4) (by norm_num) (by simp) ?_
  intro i _ lt
  refine ⟨⟨?_, hi⟩, fun _ ok _ hw => bound ?_ hi.le ok hw⟩
  · change 0 < q
    unfold q
    linarith only [nonneg (n+k)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (rising lt.le) (by norm_num)) _

theorem safe (lt : c < 1 / 4) (n) : ¬ Wins worlds pay menus n (c, 0) := by
  intro win
  obtain ⟨k, hit⟩ := finite_cash cap win lt
  exact no_deadline n k hit.within

theorem viable : Viable worlds pay menus :=
  ⟨fun _ => ⟨pay (1 / 4), by norm_num [menus, pay]⟩,
    cap, 0, 1 / 8, by norm_num, safe (by norm_num) 0⟩

end Endpoint

end Announcement

end Rati.LogicalInduction.Compact
