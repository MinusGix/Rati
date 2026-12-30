/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementAccounts

/-!
# Choosing a row to defend the next book

At the first active date all account slots are bought with cash.
Later the market protects the existing accounts and one fresh
slot. The cash reserved for future entries strictly decreases
by more than the cost of opening the new account.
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

open Barrier (balance deposit weight share book Active account pool)
open Game.Replay (Request request)
open Function (update)

variable {f g : Family Φ}

open Game (carry carry_value save spare)

def Pass (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (f : Family Φ) (c : ℚ) (n : ℕ) (P : Market Φ ℚ) :=
  P n ∈ D n ∧ Safe W eval D n (carry c n (pool W eval f P n))

theorem initial (live : (W.atDay m).Nonempty)
    (cap : FiniteUpside (W.atDay m) eval Set.univ) (cp : 0 < c)
    (safe : ¬ Wins W eval D m (c, 0)) (ok : ∀ j, Legal (f j)) (H : Market Φ ℚ) :
    ∃ p, Pass W eval D (Game.delay m f) c m (update H m p) := by
  let u (i : ℕ) : Gamble Φ ℚ := (weight i, 0)
  let v (i : ℕ) (p) := account W eval (Game.delay m f) (update H m p) i m
  have sol (i) (_ : i ∈ range (m+1)) : Solvent W eval m (u i) :=
    fun _ _ => by unfold u; rw [value_cash]; exact (Barrier.positive _).le
  have cover (i) (hi : i ∈ range (m+1)) : Covers W eval m (u i) (v i) :=
    first_account ok H (Nat.le_of_lt_succ (mem_range.mp hi))
  have room (w : World) (_ : w ∈ W.atDay m) :
      c * ((∑ i ∈ range (m+1), value (u i) (eval w)) + save m + (1/2 - save m)) ≤
        value (c, 0) (eval w) := by
    simp only [u, value_cash]
    apply mul_le_of_le_one_right cp.le
    linarith only [Barrier.allocation m]
  obtain ⟨p, fit, good⟩ := protect_pool live cap cp safe sol cover
    ⟨_, sub_pos.mpr (Game.save_start m), room⟩
  exact ⟨p, by rw [Function.update_self]; exact fit, good⟩

theorem step (live : (W.atDay (n + 1)).Nonempty)
    (cap : FiniteUpside (W.atDay (n + 1)) eval Set.univ) (cp : 0 < c)
    (past : Pass W eval D f c n H) (ok : ∀ j, Legal (f j)) :
    ∃ p, Pass W eval D f c (n + 1) (update H (n + 1) p) := by
  let u (i) := if i = n + 1 then (weight i, 0) else account W eval f H i n
  let v (i) (p) := account W eval f (update H (n + 1) p) i (n + 1)
  have sol (i) (_ : i ∈ range (n + 1 + 1)) : Solvent W eval (n + 1) (u i) := by
    unfold u
    split
    · exact fun _ _ => by rw [value_cash]; exact (Barrier.positive _).le
    exact (Barrier.solvent W eval f H i n).later (Nat.le_succ _)
  have cover (i) (hi : i ∈ range (n + 1 + 1)) : Covers W eval (n + 1) (u i) (v i) := by
    rcases (Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with rfl | early
    · simp only [u, v, ite_true]
      exact entry ok H (n + 1)
    rw [show u i = account W eval f H i n from ite_eq_right early.ne]
    exact continue_account ok H (Nat.le_of_lt_succ early)
  have room (w : World) (_ : w ∈ W.atDay (n + 1)) :
      c * ((∑ i ∈ range (n + 1 + 1), value (u i) (eval w)) + save (n + 1) +
        (save n - (weight (n + 1) + save (n + 1)))) ≤
          value (carry c n (pool W eval f H n)) (eval w) := by
    have old : ∑ i ∈ range (n + 1), value (u i) (eval w) =
        value (pool W eval f H n) (eval w) := by
      rw [pool, value_sum]
      exact sum_congr rfl fun i hi => by simp only [u, ite_eq_right (mem_range.mp hi).ne]
    rw [sum_range_succ, old, show u (n + 1) = (weight (n + 1), 0) from ite_eq_left rfl,
      value_cash, carry_value]
    exact le_of_eq (by ring)
  obtain ⟨p, fit, good⟩ := protect_pool live cap cp past.2.2 sol cover
    ⟨_, sub_pos.mpr (spare n), room⟩
  exact ⟨p, by rw [Function.update_self]; exact fit, good⟩

end Announcement

end Rati.LogicalInduction.Compact
