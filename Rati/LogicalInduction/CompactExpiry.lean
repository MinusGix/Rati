/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameWindow
import Rati.LogicalInduction.UniversalFixed

/-!
# Arbitrarily late expiry of a premium

One claim stays open. Every other claim goes to one half at its
own date. Each allowed row puts a fixed premium on one open claim
of its choice and a smaller, strictly positive premium on claim zero.
All prices and payoffs are between zero and one.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game.Expiry

open BooleanFrontier
open Barrier (Solvent)
open Universal (Centered)

variable {n j k : ℕ} {p : ℕ → ℚ} {a : Gamble ℕ ℚ} {c : ℚ}

abbrev State := ℕ × Bool

def worlds : WorldStream State where
  atDay t := {w | w.1 = 0 ∨ t < w.1}
  anti _ _ le _ hw := hw.imp_right (le.trans_lt ·)

def mid (_ : ℕ) : ℚ := 1 / 2

def pay (w : State) : ℕ → ℚ :=
  mid + Pi.single w.1 (if w.2 then 1 / 2 else -(1 / 2))

def stamp (j : ℕ) : ℚ := 1 / (j + 8 : ℚ)

def price (j : ℕ) : ℕ → ℚ :=
  mid + Pi.single 0 (stamp j) + Pi.single (j + 1) (1 / 8)

def menu (n : ℕ) := {p | ∃ j ≥ n, p = price j}

theorem live (n) : (worlds.atDay n).Nonempty := ⟨(0, false), Or.inl rfl⟩

theorem fits (le : n ≤ j) : price j ∈ menu n := ⟨j, le, rfl⟩

theorem stamp_pos (j) : 0 < stamp j := by unfold stamp; positivity

theorem stamp_le (j) : stamp j ≤ 1 / 8 := by
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 8)
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem bounded_pay (w i) : pay w i ∈ Set.Icc (0 : ℚ) 1 := by
  rcases w with ⟨l, b⟩
  by_cases h : i = l
  · subst i
    cases b <;> norm_num [pay, mid]
  norm_num [pay, mid, Pi.single_eq_of_ne h]

theorem settled (le : j + 1 ≤ n) (w) (hw : w ∈ worlds.atDay n) : pay w (j+1) = 1 / 2 := by
  have ne : j + 1 ≠ w.1 := by
    change w.1 = 0 ∨ n < w.1 at hw
    omega
  simp [pay, mid, Pi.single_eq_of_ne ne]

theorem marker (j) : price j 0 = 1 / 2 + stamp j := by
  simp [price, mid]

theorem premium (j) : price j (j+1) = 5 / 8 := by
  norm_num [price, mid, Pi.single_eq_of_ne (Nat.succ_ne_zero j)]

theorem flat (ne : j ≠ k) : price j (k+1) = 1 / 2 := by
  simp [price, mid, Pi.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr ne.symm)]

theorem bounded (fit : p ∈ menu n) (i) : p i ∈ Set.Icc (0 : ℚ) 1 := by
  obtain ⟨l, _, rfl⟩ := fit
  cases i with
  | zero =>
    rw [marker]
    constructor <;> linarith only [stamp_le l, stamp_pos l]
  | succ i =>
    rcases eq_or_ne l i with rfl | ne
    · rw [premium]; norm_num
    rw [flat ne]; norm_num

theorem marker_injective : Function.Injective fun j => price j 0 := by
  intro i k eq
  simpa [marker, stamp] using eq

theorem infinite_marker (n) : Set.Infinite ((fun q => q 0) '' menu n) := by
  have inj : Function.Injective fun j => price (n+j) 0 :=
    fun _ _ eq => Nat.add_left_cancel (marker_injective eq)
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨price (n + j), fits (Nat.le_add_right n j), rfl⟩

theorem mark (a : Gamble ℕ ℚ) (l : ℕ) (b : Bool) :
    value a (pay (l, b)) = value a mid + a.2 l * (if b then 1 / 2 else -(1 / 2)) := by
  change a.1 + Universal.value _ a.2 = a.1 + Universal.value mid a.2 + _
  rw [pay, Universal.value_add_left, Universal.value_single_left, add_assoc]

theorem price_mark (a : Gamble ℕ ℚ) (l : ℕ) :
    value a (price l) = value a mid + a.2 0 * stamp l + a.2 (l + 1) * (1 / 8) := by
  change a.1 + Universal.value _ a.2 = a.1 + Universal.value mid a.2 + _ + _
  simp only [price, Universal.value_add_left, Universal.value_single_left, add_assoc]

theorem range_mark (sol : Solvent worlds pay n a) (active : k = 0 ∨ n < k) :
    -(2 * value a mid) ≤ a.2 k ∧ a.2 k ≤ 2 * value a mid := by
  have up := sol (k, true) active
  have down := sol (k, false) active
  simp only [mark, ite_true, Bool.false_eq_true, ite_false] at up down
  constructor <;> linarith only [up, down]

theorem fair (n) : Centered (worlds.atDay n) pay mid 1 := by
  apply centered_iff.mpr
  rintro a sol ⟨l, b⟩ live
  obtain ⟨lo, hi⟩ := range_mark (n := n) sol (k := l) live
  cases b <;> simp only [mark, ite_true, Bool.false_eq_true, ite_false] <;> linarith only [lo, hi]

theorem interior (fit : p ∈ menu n) : Centered (worlds.atDay n) pay p 3 := by
  obtain ⟨l, le, rfl⟩ := fit
  apply centered_iff.mpr
  intro a sol w hw
  have hi := centered_iff.mp (fair n) a sol w hw
  obtain ⟨low, high⟩ := range_mark (n := n) sol (k := 0) (.inl rfl)
  have pos : 0 ≤ value a mid := by linarith only [low, high]
  have load := (mul_le_mul_of_nonpos_left (stamp_le l)
    (neg_nonpos.mpr (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) pos))).trans
      (mul_le_mul_of_nonneg_right low (stamp_pos l).le)
  have other := (range_mark (n := n) sol (k := l+1) (.inr (Nat.lt_succ_of_le le))).1
  rw [price_mark]
  linarith only [hi, load, other]

theorem safe : IsLogicalInductorStream worlds pay Set.univ (fun _ => mid) :=
  Universal.constant_iff.mpr ⟨fun i => (fair i).finiteUpside, 0, 1, fun i _ => fair i⟩

end Game.Expiry

end Rati.LogicalInduction.Compact
