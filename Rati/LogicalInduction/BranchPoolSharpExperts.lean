/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchStanding

/-!
# Two interior experts with unequal overnight losses

Each expert quotes two thirds of a radius on its preferred side.
On the all-false path the left expert never changes its price, and the
right expert retains a quarter of its balance every night. For both,
the left endpoint inequality is tight.
-/

namespace Rati.LogicalInduction.Branching.Pool.Sharp

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p G : R}

/-- Every new bit selects the left subinterval. -/
def down : Path := fun _ => false

/-- The two online rules are mirror images on every history. -/
def expert (R : Type*) [Field R] (b : Bool) : Rule (Unit → R) := fun x n _ =>
  center R x n + (if b then 2/3 else -(2/3)) * radius R n

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem expert_online (R : Type*) [Field R] (b : Bool) : Online (expert R b) := by
  intro x y n same
  funext u
  unfold expert
  rw [center_online R x y n same]

theorem expert_inside (b : Bool) (x : Path) (n : ℕ) :
    |expert R b x n () - center R x n| < radius R n := by
  have pos := radius_pos R n
  cases b <;> simp only [expert, Bool.false_eq_true, ↓reduceIte, abs_lt] <;>
    constructor <;> linarith

theorem repair_expert (b : Bool) (x : Path) : repair x (expert R b x) = expert R b x := by
  funext i
  exact ite_eq_left (expert_inside b x i)

theorem frac_expert (b : Bool) (x : Path) (n : ℕ) (d : Bool) :
    frac x n (expert R b x n ()) d = if b = d then 5/6 else 1/6 := by
  have pos := radius_pos R n
  cases b <;> cases d <;> simp only [expert, frac, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte] <;> field_simp <;> ring

/-- The left quote is static on this history. -/
theorem left_price (n : ℕ) : expert R false down n () = 1/6 := by
  induction n with
  | zero => norm_num [expert, center, radius]
  | succ n ih =>
    simp only [expert, center, down, radius_succ, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    linarith

/-- The right quote, one night later and measured in today's coordinates. -/
theorem frac_right_next (n : ℕ) (d : Bool) :
    frac down n (expert R true down (n + 1) ()) d = if d then 1/3 else 2/3 := by
  have pos := radius_pos R n
  cases d <;> simp only [expert, frac, center, down, radius_succ, Bool.false_eq_true,
    ↓reduceIte] <;> field_simp <;> ring

theorem rate_expert (b : Bool) (n : ℕ) :
    rates down (expert R b down) n = if b then 1/4 else 1 := by
  unfold rates retained
  cases b
  · rw [left_price (n+1), ← left_price n, frac_expert, frac_expert]
    norm_num
  rw [frac_right_next, frac_right_next, frac_expert, frac_expert]
  norm_num

theorem balance_expert (b : Bool) (n : ℕ) :
    balance (rates down (expert R b down)) n = if b then (1/4)^n else 1 := by
  cases b <;> simp [balance, rate_expert]

/-- Prior share of the correct expert is `p`. -/
def prior (p : R) (b : Bool) : R := if b then 1 - p else p

theorem prior_nonneg (lo : 0 ≤ p) (hi : p ≤ 1) (b : Bool) : 0 ≤ prior p b := by
  cases b
  · exact lo
  exact sub_nonneg.mpr hi

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem prior_sum (p : R) : ∑ b, prior p b = 1 := by simp [prior]

theorem market_online (p : R) : Online (market (expert R) (prior p)) :=
  online (expert_online R) (prior p)

/-- The actual learning rule evaluated on the chosen path. -/
abbrev learner (p : R) : Market Unit R := market (expert R) (prior p) down

/-- Right expert's remaining share of the initial balance. -/
def residual (p : R) (n : ℕ) : R := (1 - p) * (1/4)^n

/-- Total balance used in the weighted average. -/
def total (p : R) (n : ℕ) : R := p + residual p n

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem residual_succ (p : R) (n : ℕ) : residual p (n+1) = residual p n / 4 := by
  unfold residual
  rw [pow_succ]
  ring

theorem residual_nonneg (hi : p ≤ 1) (n : ℕ) : 0 ≤ residual p n :=
  mul_nonneg (sub_nonneg.mpr hi) (pow_nonneg (by norm_num) n)

theorem total_pos (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) : 0 < total p n := by
  rcases lo.eq_or_lt with eq | pos
  · subst p
    simp only [total, residual, zero_add, sub_zero, one_mul]
    positivity
  exact add_pos_of_pos_of_nonneg pos (residual_nonneg hi n)

theorem quote (p : R) (n : ℕ) :
    learner p n () =
      (p * expert R false down n () + residual p n * expert R true down n ()) / total p n := by
  simp only [learner, market, aggregate, pool, Fintype.sum_bool, repair_expert, balance_expert,
    prior, residual, total, Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [add_comm, add_comm _ p]

end Rati.LogicalInduction.Branching.Pool.Sharp
