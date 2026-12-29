/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPoolSharpExperts

/-!
# Exact balances and terminal wealth of the two-expert pool

Both experts spend their full available reserve at the left endpoint
on the same night. Their pooled balance therefore cannot shrink any
more slowly than the sum of their individual balances.
-/

namespace Rati.LogicalInduction.Branching.Pool.Sharp

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p G : R}

private theorem weighted_frac (lo : 0 ≤ p) (hi : p ≤ 1) (n m : ℕ) (d : Bool) :
    total p n * frac down m (learner p n ()) d =
      p * frac down m (expert R false down n ()) d +
      residual p n * frac down m (expert R true down n ()) d := by
  have pos := total_pos lo hi n
  have rad := radius_pos R m
  rw [quote]
  cases d <;> simp only [frac, Bool.false_eq_true, ↓reduceIte] <;>
    field_simp <;> unfold total <;> ring

theorem reserve (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) (d : Bool) :
    total p n * frac down n (learner p n ()) d =
      if d then (p + 5 * residual p n) / 6 else (5 * p + residual p n) / 6 := by
  rw [weighted_frac lo hi, frac_expert, frac_expert]
  cases d <;> norm_num <;> ring

theorem interior (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) (d : Bool) :
    0 < frac down n (learner p n ()) d := by
  have pos := total_pos lo hi n
  apply pos_of_mul_pos_right _ pos.le
  rw [reserve lo hi]
  unfold total at pos
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    linarith [residual_nonneg hi n]

theorem valid (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) :
    learner p n () ∈ (stream R down).atDay n := by
  have a := interior lo hi n true
  have b := interior lo hi n false
  have pos : 0 < 2 * radius R n := mul_pos zero_lt_two (radius_pos R n)
  simp only [frac, Bool.false_eq_true, ↓reduceIte, lt_div_iff₀ pos] at a b
  change |learner p n () - center R down n| ≤ radius R n
  rw [abs_le]
  constructor <;> linarith

/-- At the left endpoint the old reserve exactly pays for the new quote. -/
theorem tight (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) :
    total p (n+1) * frac down n (learner p (n+1) ()) false =
      total p n * frac down n (learner p n ()) false := by
  rw [weighted_frac lo hi, reserve lo hi, frac_right_next, left_price (n+1),
    ← left_price (R := R) n, frac_expert, residual_succ]
  norm_num
  ring

/-- The learner's own best balance exactly equals the sum of the two
discounted prior shares, including at degenerate priors. -/
theorem balance_learner (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) :
    balance (rates down (learner p)) n = total p n := by
  induction n with
  | zero => simp [total, residual]
  | succ n ih =>
    have old := congrArg (total p n * ·) (frac_sum down n (learner p n ()))
    have new := congrArg (total p (n+1) * ·) (frac_sum down n (learner p (n+1) ()))
    have le : total p (n+1) ≤ total p n := by
      unfold total
      rw [residual_succ]
      linarith [residual_nonneg hi n]
    have pos (d) := frac_pos_of_later (Nat.lt_succ_self n) (valid lo hi (n+1)) d
    rw [balance_succ, ih, rates, retained, mul_min_of_nonneg _ _ (total_pos lo hi n).le,
      ← mul_div_assoc, ← mul_div_assoc, ← tight lo hi, mul_div_cancel_right₀ _ (pos false).ne']
    apply min_eq_left
    rw [le_div_iff₀ (pos true)]
    linarith only [le, old, new, tight lo hi n]

theorem standing_learner (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) :
    standing down (learner p) n =
      min (5 * p + residual p n) (p + 5 * residual p n) / 6 := by
  rw [standing, balance_learner lo hi, mul_min_of_nonneg _ _ (total_pos lo hi n).le,
    reserve lo hi, reserve lo hi]
  simp only [Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv]
  exact (min_mul_of_nonneg _ _ (by positivity)).symm

/-- The least gross wealth bound at this horizon. -/
theorem gross_learner (lo : 0 ≤ p) (hi : p ≤ 1) (n : ℕ) (G : R) :
    GrossAt (stream R down) payoff (learner p) n G ↔
      6 / min (5 * p + residual p n) (p + 5 * residual p n) ≤ G := by
  rw [gross_iff (interior lo hi) (valid lo hi), standing_learner lo hi,
    one_div, inv_div]

end Rati.LogicalInduction.Branching.Pool.Sharp
