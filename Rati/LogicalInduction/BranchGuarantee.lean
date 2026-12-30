/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchLookahead
import Rati.LogicalInduction.BranchUpper

/-!
# A sharp guarantee for computable forecasts

The predictor does not need to know the number of mistakes it will make.
The *same* finite simulation gives a path-specific guarantee for every
mistake count. Extra simulation can make the factor above the extremal
wealth guarantee arbitrarily small.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}
  {k d : ℕ} {f : Rule Bool}

private def funds (R : Type*) [Field R] (k d : ℕ) (f : Rule Bool) : Rule R :=
  fun x n => (6 * (1 + (1/4 : R)^(n+k))) * 5 ^ (d - errors f x n)

private theorem enough (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (k d : ℕ) (f : Rule Bool) (x : Path) (n : ℕ) : 6 ≤ funds R k d f x n := by
  have one : (1 : R) ≤ 1 + (1/4 : R)^(n+k) := le_add_of_nonneg_right (by positivity)
  exact le_trans (by linarith : (6 : R) ≤ 6 * (1 + (1/4 : R)^(n+k)))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

private theorem correct_bound {t : R} (nn : 0 ≤ t) (small : t ≤ 1) (sixth : 1 / 6 ≤ p)
    (le : v ≤ p + t / 12) :
    (6 * (1 + t/4)) * v ≤ (6 * (1+t)) * p := by
  have l := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 6 * (1 + t/4))
  linarith only [l, mul_le_mul_of_nonneg_left small nn,
    mul_le_mul_of_nonneg_left sixth nn, nn]

private theorem carry_funds (online : Online f) (bound : ∀ i, errors f x i ≤ d)
    (k n : ℕ) (b : Bool) :
    funds R k d f x (n+1) * frac x n (ahead R f k x (n+1) ()) b ≤
      funds R k d f x n * frac x n (ahead R f k x n ()) b := by
  have cheap := odds_today R f k x n b
  unfold funds
  rw [show n+1+k = n+k+1 by omega, pow_succ, errors_succ]
  by_cases hit : f x n = x n
  · rw [ite_eq_left hit, Nat.add_zero, mul_right_comm, mul_right_comm _ (5 ^ _)]
    rw [show (1/4 : R)^(n+k)*(1/4) = (1/4 : R)^(n+k)/4 by ring]
    exact mul_le_mul_of_nonneg_right (correct_bound (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) cheap (correction online hit k b))
      (by positivity)
  have lim := bound (n+1)
  rw [errors_succ, ite_eq_right hit] at lim
  rw [ite_eq_right hit, show d - errors f x n = d - (errors f x n + 1) + 1 by omega, pow_succ]
  have g := mul_le_mul_of_nonneg_left (odds_tomorrow R f k x n b)
    (show 0 ≤ 6 * (1 + (1/4 : R)^(n+k) * (1/4)) * 5 ^ (d - (errors f x n + 1)) by positivity)
  have l := mul_le_mul_of_nonneg_left cheap
    (show 0 ≤ 6 * (1 + (1/4 : R)^(n+k)) * (5 ^ (d - (errors f x n + 1)) * 5) by positivity)
  linarith only [g, l, show 0 ≤ (1/4 : R)^(n+k) * 5 ^ (d - (errors f x n + 1)) by positivity]

private def cover (R : Type*) [Field R] (f : Rule Bool) (k d : ℕ) : Rule (Bool → R) :=
  fun x n b => funds R k d f x n * frac x n (ahead R f k x n ()) b

private theorem enough_reserves (online : Online f) (bound : ∀ i, errors f x i ≤ d)
    (k : ℕ) : Reserves {x} (cover R f k d) (6 * (1 + (1/4 : R)^k) * 5^d) := by
  constructor
  · intro y z n same
    unfold cover funds frac
    rw [errors_online online y z n same, ahead_online online k y z n same,
      center_online R y z n same]
  · rintro y rfl n b
    exact le_trans (by norm_num : (1 : R) ≤ 6 * (1/6))
      (mul_le_mul (enough R k d f y n) (odds_today R f k y n b)
        (by norm_num) (by linarith [enough R k d f y n]))
  · rintro y rfl n b
    unfold cover
    rw [pull_frac]
    exact carry_funds online bound k n b
  · rintro y _
    rw [total, cover, cover, ← mul_add, frac_sum, mul_one]
    simp [funds]


/-- One rule works for all path-specific bounds. Its gross wealth cap
is within a factor `1 + 4⁻ᵏ` of the best universal one. -/
theorem ahead_wealth (online : Online f) (bound : ∀ i, errors f x i ≤ d) (k : ℕ) :
    WealthAt (stream R x) payoff (ahead R f k x) 0
      (6 * (1 + (1/4 : R)^k) * 5^d - 1) := by
  have cert := enough_reserves (R := R) online bound k
  have eq : post (cover R f k d) x = ahead R f k x := by
    funext n i
    cases i
    have h := cert.split (Set.mem_singleton x) n true
    have sum : total (cover R f k d x n) = funds R k d f x n := by
      rw [total, cover, cover, ← mul_add, frac_sum, mul_one]
    rw [sum] at h
    have pos : 0 < funds R k d f x n := lt_of_lt_of_le (by norm_num) (enough R k d f x n)
    have le := mul_left_cancel₀ pos.ne' (show funds R k d f x n * _ =
      funds R k d f x n * frac x n (ahead R f k x n ()) true from h)
    simp only [frac, ↓reduceIte] at le
    have hr := radius_pos R n
    field_simp at le
    linarith
  rw [← eq]
  exact cert.wealth (Set.mem_singleton x)

/-- The basic forecast, with no extra simulation. -/
theorem forecast_wealth (online : Online f) (bound : ∀ i, errors f x i ≤ d) :
    WealthAt (stream R x) payoff (forecast R f x) 0 (12 * 5 ^ d - 1) := by
  have h := ahead_wealth (R := R) online bound 0
  rw [show 6 * (1 + (1/4 : R)^0) = 12 by norm_num] at h
  exact h

end Rati.LogicalInduction.Branching.Odds
