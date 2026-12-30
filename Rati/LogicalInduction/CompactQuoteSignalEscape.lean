/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactQuoteSignalRate

/-!
# Defense with no limiting price

On the menu (N to the power minus N, N), for positive integers
N, every ordinary trader can be protected. There is no finite
limit row pricing the known law. Any improvement of the first
price towards zero eventually forces the second over any bound.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Signal

open Announcement Announcement.Laws Announcement.Coverage
open BooleanFrontier
open Announcement.Mixtures (gain)
open Universal (FiniteUpside)

variable {x y t u : ℚ} {p : Bool → ℚ} {a : Gamble Bool ℚ} {q : Portfolio Bool ℚ}

def escape : Set (Bool → ℚ) :=
  {p | ∃ n : ℕ, 1 ≤ n ∧ p = row ((n:ℚ)^n)⁻¹ n}

theorem sub : escape ⊆ separate := by
  rintro _ ⟨n, le, rfl⟩
  have one : (1:ℚ) ≤ n := by exact_mod_cast le
  have pos := one_le_pow₀ (n := n) one
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le pos),
    (inv_le_one_of_one_le₀ pos), one⟩

theorem fast : Rate escape := by
  intro k ε ep
  obtain ⟨m, big⟩ := exists_nat_gt (1 / ε)
  let n := m + k + 1
  have le : 1 ≤ n := Nat.succ_pos _
  have one : (1:ℚ) ≤ n := by exact_mod_cast le
  have pos := zero_lt_one.trans_le one
  have lt : 1 / ε < n := big.trans_le (by exact_mod_cast (show m ≤ n by unfold n; omega))
  refine ⟨_, ⟨n, le, rfl⟩, ?_⟩
  change ((n:ℚ)^n)⁻¹ * (n:ℚ)^k ≤ ε
  rw [inv_mul_eq_div]
  apply le_trans (b := 1 / (n:ℚ))
  · rw [div_le_div_iff₀ (pow_pos pos _) pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ one (by unfold n; omega)
  exact ((div_lt_iff₀ pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ ep).mp lt)).le

theorem safe : Panel.Joint worlds pay (fun _ => escape) := (rate_iff sub).mpr fast

theorem forces_large (fit : p ∈ escape) {m : ℕ} (le : p true ≤ m) :
    1 ≤ p false * (m:ℚ)^m := by
  obtain ⟨n, one, rfl⟩ := fit
  change (n:ℚ) ≤ m at le
  have hi : (1:ℚ) ≤ n := by exact_mod_cast one
  have pos := zero_lt_one.trans_le hi
  change 1 ≤ ((n:ℚ)^n)⁻¹ * (m:ℚ)^m
  rw [le_inv_mul_iff₀ (pow_pos pos _), mul_one]
  exact (pow_le_pow_right₀ hi (show n ≤ m by exact_mod_cast le)).trans
    (pow_le_pow_left₀ pos.le le _)

theorem no_limit (lim : p ∈ Game.numeric escape) : p false ≠ 0 := by
  intro eq
  obtain ⟨m, high⟩ := exists_nat_gt (|p true| + 1)
  have pos : 0 < (m:ℚ)^m := pow_pos ((show 0 < |p true| + 1 by positivity).trans high) _
  let ε := min 1 ((1/2) / (m:ℚ)^m)
  have ep : 0 < ε := lt_min one_pos (div_pos (by norm_num) pos)
  obtain ⟨r, fit, near⟩ := lim univ ε ep
  have right := (abs_le.mp ((near true (mem_univ _)).trans (min_le_left ..))).1
  have le : r true ≤ m := by linarith only [high, right, le_abs_self (p true)]
  have left := near false (mem_univ _)
  rw [eq, zero_sub, abs_neg] at left
  have small := (le_div_iff₀ pos).mp
    ((le_abs_self _).trans (left.trans (min_le_right ..)))
  linarith only [small, forces_large fit le]

end Signal

end Rati.LogicalInduction.Compact
