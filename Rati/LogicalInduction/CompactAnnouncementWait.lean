/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCompress

/-!
# Waiting and defending at a constant price

Zero orders wait for a future opportunity without spending any
cash. A fixed quote defends a time interval if every solvent
position costs at least a fixed fraction of each live mark.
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

theorem next_zero (p : Φ → ℚ) (a : Gamble Φ ℚ) : next a p 0 = a := by
  simp [next, trade]

theorem Wins.wait (h : Wins W eval D m a) (sol : Solvent W eval n a) (le : n ≤ m) :
    Wins W eval D n a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ, ← Nat.succ_add] at h
    apply Wins.play
    refine ⟨_, .fixed 0, fun p => ?_, fun p _ => .inr ?_⟩
    · rwa [next_zero]
    rw [next_zero]
    exact ih (sol.later (Nat.le_succ n)) h

theorem defend_window (pos : 0 < c) (cheap : value a p ≤ c)
    (inside : ∀ i, n ≤ i → i < n + k → p ∈ D i ∧
      ∀ b, Solvent W eval i b → ∀ w ∈ W.atDay i, c * value b (eval w) ≤ value b p) :
    ¬ Within W eval D k n a := by
  induction k generalizing n a with
  | zero => exact fun h => (show False from h).elim
  | succ k ih =>
    intro hit
    rw [Within] at hit
    obtain ⟨fit, bound⟩ := inside n le_rfl (by omega)
    obtain ⟨L, _, sol, win⟩ := hit
    have cost := (self_financing a p (L p)).le.trans cheap
    rcases win p fit with ⟨w, hw, high⟩ | later
    · exact high.not_ge (le_of_mul_le_mul_left (by
        rw [mul_one]
        exact (bound _ (sol p) w hw).trans cost) pos)
    exact ih cost (fun i le lt => inside i (by omega) (by omega)) later

theorem defend_forever (pos : 0 < c) (cheap : value a p ≤ c)
    (inside : ∀ i ≥ n, p ∈ D i ∧
      ∀ b, Solvent W eval i b → ∀ w ∈ W.atDay i, c * value b (eval w) ≤ value b p) :
    ¬ Wins W eval D n a := by
  intro h
  apply h (fun i b => n ≤ i → value b p ≤ c → False) _ le_rfl cheap
  rintro i b ⟨L, _, sol, hit⟩ le paid
  obtain ⟨fit, bound⟩ := inside i le
  have cost := (self_financing b p (L p)).le.trans paid
  rcases hit p fit with ⟨w, hw, high⟩ | later
  · exact high.not_ge (le_of_mul_le_mul_left (by
      rw [mul_one]
      exact (bound _ (sol p) w hw).trans cost) pos)
  exact later (le.trans (Nat.le_succ _)) cost

theorem start_later (h : ¬ Wins W eval D n (c, 0)) (cp : 0 < c) (le : n ≤ m) :
    ¬ Wins W eval D m (c, 0) :=
  fun win => h (win.wait (fun _ _ => by simpa using cp.le) le)

end Announcement

end Rati.LogicalInduction.Compact
