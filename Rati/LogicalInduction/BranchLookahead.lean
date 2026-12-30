/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchReserves

/-!
# What a finite simulation costs

On day `n` simulate the predictor for `n + k + 1` further bits, and post
the center of the resulting interval. With every additional simulated
bit, the possible correction for a correct prediction falls by four.
All simulated prices are at least a sixth of the interval width from
either endpoint, even for the most one-sided continuations.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}
  {m k d : ℕ} {f : Rule Bool}

/-- More simulation, without access to any additional observations. -/
def ahead (R : Type*) [Field R] (f : Rule Bool) (k : ℕ) : Rule (Unit → R) :=
  fun x n => payoff (center R (rollout f x n) (n + (n+k+1)))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ahead_online (online : Online f) (k) : Online (ahead R f k) := by
  intro x y n h
  unfold ahead
  rw [rollout_online online x y n h]

theorem centers (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (y : Path) (h : n ≤ m) :
    |center R y m - center R y n| ≤ 2 * (radius R n - radius R m) / 3 := by
  induction h with
  | refl => simp
  | @step j _ ih =>
    refine (abs_sub_le _ (center R y j) _).trans ?_
    rw [offset, radius_succ]
    linarith

theorem sixth (same : Same y x n) (later : n ≤ m) (b : Bool) :
    1/6 ≤ frac x n (center R y m) b ∧ frac x n (center R y m) b ≤ 5/6 := by
  have hr := radius_pos R n
  have h := abs_le.mp (centers R y later)
  unfold frac
  rw [← center_online R y x n same, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  split <;> constructor <;> linarith [h.1, h.2, radius_pos R m]

theorem odds_today (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : Rule Bool) (k : ℕ) (x : Path) (n : ℕ) (b : Bool) :
    1/6 ≤ frac x n (ahead R f k x n ()) b :=
  (sixth (R := R) (rollout_agrees f x n) (Nat.le_add_right n (n+k+1)) b).1

theorem odds_tomorrow (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : Rule Bool) (k : ℕ) (x : Path) (n : ℕ) (b : Bool) :
    frac x n (ahead R f k x (n+1) ()) b ≤ 5/6 :=
  (sixth (R := R) ((rollout_agrees f x (n+1)).mono (Nat.le_succ n))
    (by omega : n ≤ n+1 + (n+1+k+1)) b).2

/-- Correction in endpoint units, when the first simulated bit is right. -/
theorem correction (online : Online f) (hit : f x n = x n) (k : ℕ) (b : Bool) :
    frac x n (ahead R f k x (n+1) ()) b ≤
    frac x n (ahead R f k x n ()) b + (1/4 : R)^(n+k) / 12 := by
  have hr := radius_pos R n
  let y := rollout f x n
  have near := centers R y (show n + (n+k+1) ≤ n+1 + (n+1+k+1) by omega)
  have eq : radius R (n + (n+k+1)) = radius R n * (1/4 : R)^(n+k) / 4 := by
    unfold radius
    rw [pow_add, pow_succ]
    ring
  rw [eq] at near
  have h := abs_le.mp near
  unfold ahead payoff frac
  rw [← rollout_correct online hit]
  unfold y at h
  have pos := radius_pos R (n+1 + (n+1+k+1))
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
  split <;> linarith [h.1, h.2]

end Rati.LogicalInduction.Branching.Odds
