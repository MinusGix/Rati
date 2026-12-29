/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchMarket
import Rati.LogicalInduction.UniversalCapital

/-!
# Turning a predictor into a market

Run the predictor on its own answers for `n + 1` steps and quote the midpoint
of the resulting interval. One mistake costs at most a unit of variation.
If the next bit was right, both forecasts continue the same hypothetical
path, and their difference costs at most `2⁻⁽ⁿ⁺¹⁾`. The construction has a
finite lookahead in the *model* and sees no future observations.
-/

namespace Rati.LogicalInduction.Branching

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {m n : ℕ}

variable {f : Rule Bool} {d : ℕ}

/-- Quote the midpoint after simulating a further `n + 1` bits. -/
def forecast (R : Type*) [Field R] (f : Rule Bool) : Rule (Unit → R) :=
  fun x n => payoff (center R (rollout f x n) (n + (n+1)))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem forecast_online (online : Online f) : Online (forecast R f) := by
  intro x y n h
  unfold forecast
  rw [rollout_online online x y n h]

theorem forecast_inside (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : Rule Bool) (x : Path) (i : ℕ) :
    |forecast R f x i () - center R x i| ≤ 3 * radius R i / 4 := by
  let y := rollout f x i
  rw [← center_online R y x i (rollout_agrees f x i)]
  exact inside (by omega : i < i + (i+1)) (possible R y _)

theorem forecast_depth (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : Rule Bool) (x : Path) (i : ℕ) :
    Centered ((stream R x).atDay i) payoff (forecast R f x i) 7 :=
  interior_depth (forecast_inside R f x i)

theorem forecast_close (online : Online f) (hit : f x n = x n) :
    |forecast R f x (n + 1) () - forecast R f x n ()| ≤
      2 * radius R n * (1 / 2 : R) ^ (n + 1) := by
  let y := rollout f x n
  have same := rollout_correct online hit
  unfold forecast payoff
  rw [← same]
  have eq : radius R (n + (n+1)) = radius R n * (1/4 : R)^(n+1) := by
    unfold radius
    rw [pow_add, mul_assoc]
  have le : (1/4 : R)^(n+1) ≤ (1/2 : R)^(n+1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ radius R (n + (n+1)) :=
      (stream R y).anti (by omega : n + (n+1) ≤ (n+1) + (n+1+1)) (possible R y _)
    _ ≤ _ := by
      rw [eq, mul_assoc]
      have pos := radius_pos R n
      have h := mul_le_mul_of_nonneg_left le pos.le
      exact h.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- A charge for the actual error plus one for the truncation of the simulated path. -/
theorem forecast_tick (online : Online f) {q : Portfolio Unit R}
    (width : Spread ((stream R x).atDay n) payoff q 1) :
    |tick (forecast R f x) n q| ≤
      (if f x n = x n then 0 else 1) + (1 / 2 : R) ^ (n + 1) := by
  have movement : |forecast R f x (n+1) () - forecast R f x n ()| ≤
      2 * radius R n * ((if f x n = x n then 0 else 1) + (1/2 : R)^(n+1)) := by
    split
    · next hit => rw [zero_add]; exact forecast_close online hit
    have inside₁ : |forecast R f x n () - center R x n| ≤ radius R n :=
      mem (radius_pos R _).le (forecast_depth R f x n)
    have inside₂ : |forecast R f x (n+1) () - center R x n| ≤ radius R n :=
      (stream R x).anti (Nat.le_succ n) (mem (radius_pos R _).le (forecast_depth R f x (n+1)))
    apply le_trans (abs_sub_le _ (center R x n) _)
    rw [abs_sub_comm (center R x n)]
    have pos := radius_pos R n
    rw [mul_add, mul_one]
    exact le_trans (by linarith : _ ≤ 2 * radius R n) (le_add_of_nonneg_right (by positivity))
  exact (tree R x).tick_le (P := forecast R f x) (by split <;> positivity) movement width

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem error_sum (R : Type*) [Field R] (f : Rule Bool) (x : Path) (n : ℕ) :
    (∑ i ∈ Finset.range n, if f x i = x i then (0 : R) else 1) = errors f x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, errors_succ, Nat.cast_add]
    split <;> simp

theorem variation_of_errors (online : Online f) (bound : ∀ n, errors f x n ≤ d) :
    VariationAt (stream R x) payoff (forecast R f x) 0 (d + 1) := by
  intro n _ _ H width
  have eq : Finset.Ico 0 n = Finset.range n := by ext; simp
  rw [eq] at width ⊢
  apply le_trans (Finset.sum_le_sum (fun i hi => forecast_tick online (width i hi)))
  rw [Finset.sum_add_distrib, error_sum]
  apply add_le_add (by exact_mod_cast bound n)
  cases n with
  | zero => simp
  | succ n => rw [Rati.Math.sum_half_pow_succ]; exact sub_le_self _ (by positivity)

/-- Explicit finite wealth for every horizon, in terms of the number of
mistakes and independent of their dates. -/
theorem wealth_of_errors (online : Online f) (bound : ∀ n, errors f x n ≤ d) :
    WealthAt (stream R x) payoff (forecast R f x) 0 (8 * 2 ^ (16 * (d + 1)) - 1) := by
  have size : 2 * ((7 + 1) * ((d : R) + 1)) ≤ ((16 * (d+1) : ℕ) : R) := by
    push_cast
    exact le_of_eq (by ring)
  have h := uniform_wealth (variation_of_errors (R := R) online bound)
    (fun i _ => forecast_depth R f x i) (by norm_num) (by omega) size
  simpa only [show (1:R) + 7 = 8 by norm_num] using h

theorem safe_of_errors (online : Online f) (bound : ∀ n, errors f x n ≤ d) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (forecast R f x) :=
  (wealth_of_errors online bound).protects
    (fun i => finiteUpside_of_initial (tree R x).bounded i)

end Rati.LogicalInduction.Branching
