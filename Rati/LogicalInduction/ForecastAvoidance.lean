/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastDiagonal

/-!
# Safety for any countable list of desks

The initial funding needed to recover a martingale may depend on the
actual path. Try every sufficiently large integer bound in parallel.
In particular some disclosure paths satisfy the polynomial-time logical
induction criterion, while every efficiently predictable path fails it.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

abbrev Family := ℕ → Desk

def accounts (D : Family) : ArrayRule :=
  fun k e => capital coin (recover (D e) (k+1))

theorem accounts_valid (D : Family) : Valid (accounts D) where
  fair _ _ := capital_game coin_interior (recover_proper _ _)
  initial _ _ := capital_nil ..

def resist (D : Family) : Path := follow (cheaper (accounts D))

theorem avoids_family (D : Family) (e : ℕ) :
    ¬ ExploitsStream (live (resist D)) payoff (fair (resist D)) (run (D e) (resist D)) := by
  intro he
  obtain ⟨⟨b, hb⟩, hu⟩ := book_iff.mp he
  obtain ⟨i, hi⟩ := exists_nat_gt b
  let k := max e i
  have a : b ≤ (k:ℚ) + 1 := by
    have : (i:ℚ) ≤ k := Nat.cast_le.mpr (le_max_right ..)
    linarith
  apply (accounts_valid D).avoids (le_max_left e i)
  intro M
  obtain ⟨n, hn⟩ := hu (((k:ℚ)+1)*M - (k+1))
  change ∃ n, M < capital coin (recover (D e) (k+1)) (past (resist D) n)
  refine ⟨n, lt_of_mul_lt_mul_left ?_ (by positivity : (0:ℚ) ≤ k+1)⟩
  rw [book_capital (fun j => (hb j).trans (add_le_add_left a _))]
  linarith

theorem exists_safe : ∃ x, Safe x := by
  let s := {F : Desk // Fast F}
  have : Nonempty s := ⟨⟨_, Fast.const []⟩⟩
  obtain ⟨E, hE⟩ := exists_surjective_nat s
  let D : Family := fun i => (E i).val
  refine ⟨resist D, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨i, hi⟩ := hE ⟨F, hF⟩
  have eq : D i = F := congrArg Subtype.val hi
  simpa only [eq] using avoids_family D i

theorem exists_random : ∃ x, Random x := exists_safe.imp fun _ => criterion.mp

/-- A correct next-bit policy doubles its capital at every step. -/
theorem perfect {g : Word → Bool} {x : Path} (h : ∀ n, g (past x n) = x n) (n : ℕ) :
    capital coin (fun w => bit (g w)) (past x n) = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [past_succ, capital_snoc, ih, h, pow_succ]
    cases x n <;> norm_num [bit, coin, mass]

theorem pow_wins (a : Rule) (x : Path) (h : ∀ n, a (past x n) = 2 ^ n) : Wins a x := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, ?_⟩
  rw [h]
  exact hn.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)))

theorem predictable_unsafe {g : Word → Bool} {x : Path} (hg : Fast g)
    (h : ∀ n, g (past x n) = x n) : ¬ Safe x := by
  intro safe
  have good : Proper (fun w => bit (g w)) := fun w => by cases e : g w <;> simp [bit, e]
  exact safe_iff_prediction.mp safe _ (fast_bit.comp hg) good (pow_wins _ _ (perfect h))

end Rati.LogicalInduction.Forecast
