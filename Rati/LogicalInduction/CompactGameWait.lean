/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameFinite

/-!
# Delayed opportunities in the price game

Buy a solvent position strictly below one. It must have quoted
value at least a fixed factor above one on some later date. That
date may depend on the price at which the position was bought.
If this can be repeated, the game cannot defend any positive stake.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

variable {b : Gamble Φ ℚ} {d ε : ℚ}

theorem Wins.turn (h : Wins W eval D n a) :
    Turn W eval D (Wins W eval D) n a :=
  h _ fun _ _ step => Turn.mono step fun _ _ next => Wins.play next

theorem Wins.more (h : Wins W eval D n a)
    (le : ∀ p ∈ D n, value a p ≤ value b p) : Wins W eval D n b := by
  apply Wins.play
  intro p fit
  obtain ⟨x, sol, cheap, hit⟩ := h.turn p fit
  exact ⟨x, sol, cheap.trans_le (le p fit), hit⟩

/-- To hold a position through a delay, halve the available
positive cash slack on every turn. -/
theorem Wins.wait (h : Wins W eval D m a) (sol : Solvent W eval n a)
    (le : n ≤ m) (pos : 0 < ε) : Wins W eval D n (a + (ε, 0)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k generalizing n ε with
  | zero =>
    exact h.more fun p _ => by rw [value_add, value_cash]; exact le_add_of_nonneg_right pos.le
  | succ k ih =>
    rw [Nat.add_succ, ← Nat.succ_add] at h
    apply Wins.play
    intro p _
    refine ⟨a + (ε / 2, 0), ?_, ?_, .inr
      (ih (sol.later (Nat.le_succ _)) (half_pos pos) h)⟩
    · intro w hw
      rw [value_add, value_cash]
      exact add_nonneg (sol w hw) (half_pos pos).le
    rw [value_add, value_add, value_cash, value_cash]
    linarith only [pos]

def Renews (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (d : ℚ) :=
  ∀ n, ∀ p ∈ D n, ∃ a, Solvent W eval n a ∧ value a p < 1 ∧
    ∃ m > n, ∀ r ∈ D m, d ≤ value a r

theorem Renews.invest (all : Renews W eval D d) (pos : 0 < c)
    (future : ∀ m > n, Wins W eval D m (c * d, 0)) :
    Wins W eval D n (c, 0) := by
  apply Wins.play
  intro p fit
  obtain ⟨a, sol, cheap, m, late, returns⟩ := all n p fit
  have win : Wins W eval D m (c • a) := (future m late).more fun r hr => by
    rw [value_cash, value_scale]
    exact mul_le_mul_of_nonneg_left (returns r hr) pos.le
  have ok : Solvent W eval n (c • a) := fun w hw => by
    rw [value_scale]
    exact mul_nonneg pos.le (sol w hw)
  have save : value (c • a) p < c := by
    rw [value_scale]
    exact mul_lt_of_lt_one_right pos cheap
  let e := (c - value (c • a) p) / 2
  have ep : 0 < e := half_pos (sub_pos.mpr save)
  refine ⟨c • a + (e, 0), ?_, ?_, .inr (win.wait (ok.later (Nat.le_succ n)) late ep)⟩
  · intro w hw
    rw [value_add, value_cash]
    exact add_nonneg (ok w hw) ep.le
  rw [value_add, value_cash, value_cash]
  unfold e
  linarith only [save]

theorem Renews.wins (all : Renews W eval D d) (high : 1 < d)
    (live : ∀ i, (W.atDay i).Nonempty) (pos : 0 < c) (n : ℕ) :
    Wins W eval D n (c, 0) := by
  obtain ⟨k, enough⟩ := pow_unbounded_of_one_lt (1 / c) high
  have big := (div_lt_iff₀' pos).mp enough
  clear enough
  induction k generalizing n c with
  | zero =>
    rw [pow_zero, mul_one] at big
    obtain ⟨w, hw⟩ := live n
    obtain ⟨x, lo, hi⟩ := exists_between big
    apply Wins.play
    intro p _
    exact ⟨(x, 0), fun _ _ => by rw [value_cash]; exact zero_le_one.trans lo.le,
      by rw [value_cash, value_cash]; exact hi, .inl ⟨w, hw, by rw [value_cash]; exact lo⟩⟩
  | succ k ih =>
    rw [pow_succ', ← mul_assoc] at big
    exact all.invest pos fun m _ => ih (mul_pos pos (zero_lt_one.trans high)) m big

theorem Renews.failure (all : Renews W eval D d) (high : 1 < d)
    (live : ∀ i, (W.atDay i).Nonempty) : ¬ Viable W eval D := by
  rintro ⟨_, _, n, c, pos, no⟩
  exact no (all.wins high live pos n)

end Game

end Rati.LogicalInduction.Compact
