/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactQuoteSignalSeparation

/-!
# Exact test in the two-price model

The price of the known zero claim must be able to defeat
every polynomial in the other price. Different powers can
use different rows and no convergent sequence is required.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Signal

open Announcement Announcement.Laws Announcement.Coverage
open BooleanFrontier
open Announcement.Mixtures (gain)
open Universal (FiniteUpside)

variable {x y t u : ℚ} {p : Bool → ℚ} {a : Gamble Bool ℚ} {q : Portfolio Bool ℚ}

variable {A : Set (Bool → ℚ)} {k : ℕ}

def Rate (A : Set (Bool → ℚ)) :=
  ∀ k : ℕ, ∀ ε : ℚ, 0 < ε → ∃ p ∈ A, p false * p true ^ k ≤ ε

theorem price_power (k : ℕ) : Scalar Bool (fun p => p true ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using Scalar.const (Φ := Bool) 1
  | succ _ ih =>
    simp only [pow_succ]
    exact ih.mul (.price true)

theorem rate_of_prices (sub : A ⊆ separate) (ok : Prices Set.univ pay A) : Rate A := by
  intro k ε ep
  let q : Portfolio Bool ℚ := Finsupp.single false 1
  have known : Known Set.univ pay q := known_iff.mpr (by simp [q])
  obtain ⟨p, hp, fit⟩ := ok {q} (by simpa) _ (price_power k) ε ep
  obtain ⟨pos, _, le⟩ := sub hp
  have h := fit q (mem_singleton_self q) 0 trivial
  have nn := pow_nonneg (zero_le_one.trans le) k
  simp only [q, Universal.value_single, pay, row, Bool.false_eq_true, ite_false, one_mul,
    zero_sub, abs_mul, abs_of_nonneg nn, abs_neg, abs_of_pos pos] at h
  exact ⟨p, hp, (mul_comm ..).trans_le h⟩

theorem cost_bound (fit : p ∈ separate) (F : Finset Bool) : height F p ≤ 4 * p true := by
  have hi : height F p ≤ height univ p := by
    simpa only [pow_one] using grow (subset_univ F) (le_refl 1) p
  apply hi.trans
  rw [height, Fintype.sum_bool, abs_of_pos fit.1, abs_of_nonneg (zero_le_one.trans fit.2.2)]
  linarith only [fit.2.1, fit.2.2]

theorem rate_iff (sub : A ⊆ separate) :
    Panel.Joint worlds pay (fun _ => A) ↔ Rate A := by
  rw [worlds, Laws.stationary rigid]
  refine ⟨rate_of_prices sub, fun ok => Laws.prices_iff.mpr ?_⟩
  intro T laws F k
  let C := 1 + ∑ q ∈ T, |q false|
  have pos : 0 < C := by unfold C; positivity
  have cp : 0 < 4^k * C := by positivity
  obtain ⟨p, fit, close⟩ := ok k _ (one_div_pos.mpr cp)
  have small := (le_div_iff₀ cp).mp close
  refine ⟨p, fit, fun q hq w _ => ?_⟩
  have a := sub fit
  have coef : |q false| ≤ C :=
    (single_le_sum (fun r _ => abs_nonneg (r false)) hq).trans (le_add_of_nonneg_left zero_le_one)
  have eq : |Universal.value (pay w) q - Universal.value p q| = |q false| * p false := by
    rw [actual, amount, known_iff.mp (laws q hq), zero_mul, zero_mul, zero_add, zero_sub,
      abs_neg, abs_mul, abs_of_pos a.1]
  rw [eq]
  have pp : 0 ≤ p false := a.1.le
  have big : 0 ≤ p true := zero_le_one.trans a.2.2
  have lim := pow_le_pow_left₀ (zero_le_one.trans (Laws.one F p)) (cost_bound a F) k
  rw [mul_pow] at lim
  apply (mul_le_mul lim (mul_le_mul_of_nonneg_right coef pp)
    (mul_nonneg (abs_nonneg _) pp) (by positivity)).trans
  exact (show 4^k * p true ^ k * (C * p false) = p false * p true ^ k * (4^k * C)
    by ring).trans_le small

end Signal

end Rati.LogicalInduction.Compact
