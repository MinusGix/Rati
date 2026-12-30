/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Learning acquisition value from one observed route

Condition on the two potential utilities of each source block. For each
block, reveal just one of them using a fresh fair coin. A center fixed
before the toss may depend on earlier training and on the visible offer.

The distribution below averages over assignments, with no sampling
hypothesis about the source or target workloads. The final bound compares
the paired and one-route learners on any target in the same leaf, even
when its distribution differs. It bounds the possible *value* of paying
for the other route, independently of the error of the numerical forecast.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionFeedback

/-- All unbiased deterministic readouts of a fair choice between the two
utilities, with any visible side information held fixed. -/
theorem unbiased_iff (onBuy onPass : ℚ → ℚ) :
    (∀ b p, (onBuy b + onPass p) / 2 = b - p) ↔
      ∃! c : ℚ, (∀ b, onBuy b = 2 * (b - c)) ∧ (∀ p, onPass p = 2 * (c - p)) := by
  constructor
  · intro h
    refine ⟨onPass 0 / 2, ⟨fun b => ?_, fun p => ?_⟩, fun c hc => ?_⟩
    · linarith [h b 0]
    · linarith [h 0 0, h 0 p]
    · linarith [hc.2 0]
  · rintro ⟨c, ⟨hb, hp⟩, _⟩ b p
    rw [hb, hp]
    ring

structure Trial where
  buy : ℚ
  pass : ℚ
  center : ℚ

def Trial.gain (r : Trial) := r.buy - r.pass
def Trial.noise (r : Trial) := r.buy + r.pass - 2 * r.center
def Trial.onBuy (r : Trial) := 2 * (r.buy - r.center)
def Trial.onPass (r : Trial) := 2 * (r.center - r.pass)

theorem Trial.toss (r : Trial) :
    r.onBuy = r.gain + r.noise ∧ r.onPass = r.gain - r.noise := by
  unfold onBuy onPass gain noise
  constructor <;> ring

/-- Shifting both payoffs together can introduce arbitrary noise while
leaving the comparison fixed. -/
theorem fixed_contrast (c g n : ℚ) :
    ∃ r : Trial, r.center = c ∧ r.gain = g ∧ r.noise = n := by
  refine ⟨⟨c + (n + g) / 2, c + (n - g) / 2, c⟩, rfl, ?_, ?_⟩ <;>
    simp only [Trial.gain, Trial.noise] <;> ring

/-- Expected score given a starting numerator and independent fair assignments. -/
def avg : List Trial → ℚ → (ℚ → ℚ) → ℚ
  | [], x, f => f x
  | r :: rs, x, f => (avg rs (x + r.onBuy) f + avg rs (x + r.onPass) f) / 2

def total : List Trial → ℚ
  | [] => 0
  | r :: rs => r.gain + total rs

def extra : List Trial → ℚ
  | [] => 0
  | r :: rs => r.noise ^ 2 + extra rs

/-- A split of the source data can be used to count positive sums. -/
theorem avg_append (xs ys : List Trial) (x : ℚ) (f : ℚ → ℚ) :
    avg (xs ++ ys) x f = avg xs x (fun z => avg ys z f) := by
  induction xs generalizing x with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append, avg, ih]

theorem mean (xs : List Trial) (x : ℚ) :
    avg xs x id = x + total xs := by
  induction xs generalizing x with
  | nil => simp [avg, total]
  | cons r rs ih =>
    rw [avg, ih, ih, total, r.toss.1, r.toss.2]
    ring

/-- Use the reciprocal of the total weight for `k`. The squared error on
any target is exactly that of the paired update plus a variance term. -/
theorem risk (xs : List Trial) (x k target : ℚ) :
    avg xs x (fun z => (k * z - target)^2) =
      (k * (x + total xs) - target)^2 + k^2 * extra xs := by
  induction xs generalizing x with
  | nil => simp [avg, total, extra]
  | cons r rs ih =>
    rw [avg, ih, ih, total, extra, r.toss.1, r.toss.2]
    ring

/-- Pair each assignment with its opposite. The two numerators sum to
the sum of the starting values plus twice the paired update. -/
theorem reflect_le (xs : List Trial) (x y : ℚ) (f g : ℚ → ℚ) (b : ℚ)
    (h : ∀ u v, u + v = x + y + 2 * total xs → f u + g v ≤ b) :
    avg xs x f + avg xs y g ≤ b := by
  induction xs generalizing x y with
  | nil => exact h x y (by simp [total])
  | cons r rs ih =>
    have hp := ih (x + r.onBuy) (y + r.onPass) (fun u v huv => h u v (by
      rw [total]
      linarith [r.toss.1, r.toss.2]))
    have hn := ih (x + r.onPass) (y + r.onBuy) (fun u v huv => h u v (by
      rw [total]
      linarith [r.toss.1, r.toss.2]))
    rw [avg, avg]
    linarith

/-- Commit to Pass on a tie. Dividing by a positive sample weight
does not affect the decision. -/
def takeBuy (x : ℚ) : ℚ := if 0 < x then 1 else 0

theorem expected_gain (xs : List Trial) (x d : ℚ) :
    avg xs x (fun z => takeBuy z * d) = avg xs x takeBuy * d := by
  induction xs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    rw [avg, ih, ih, avg]
    ring

/-- At least one member of every reflected pair agrees with the paired
decision. The half is sharp even when the paired choice breaks a tie. -/
theorem agreement (xs : List Trial) (x : ℚ) :
    |takeBuy (x + total xs) - avg xs x takeBuy| ≤ 1/2 := by
  have upper := reflect_le xs x x takeBuy takeBuy (2 * takeBuy (x + total xs) + 1)
    (fun u v huv => by unfold takeBuy; split_ifs <;> linarith)
  have lower := reflect_le xs x x (fun z => -takeBuy z) (fun z => -takeBuy z)
    (1 - 2 * takeBuy (x + total xs))
    (fun u v huv => by unfold takeBuy; split_ifs <;> linarith)
  have neg (ys : List Trial) (y : ℚ) :
      avg ys y (fun z => -takeBuy z) = -avg ys y takeBuy := by
    induction ys generalizing y with
    | nil => rfl
    | cons r rs ih =>
      rw [avg, ih, ih, avg]
      ring
  rw [neg] at lower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `d` can be the total target gain of a whole leaf. Paying for all
counterfactuals can improve its expected utility by at most half |d|. -/
theorem value_bound (xs : List Trial) (x d : ℚ) :
    |takeBuy (x + total xs) * d - avg xs x (fun z => takeBuy z * d)| ≤ |d| / 2 := by
  rw [expected_gain, ← sub_mul, abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (agreement xs x) (abs_nonneg d)) ?_
  exact le_of_eq (by ring)

/-- The purchase probability is a genuine probability even at a tie. -/
theorem prob_bounds (xs : List Trial) (x : ℚ) :
    0 ≤ avg xs x takeBuy ∧ avg xs x takeBuy ≤ 1 := by
  induction xs generalizing x with
  | nil => simp only [avg, takeBuy]; split <;> constructor <;> norm_num
  | cons r rs ih =>
    have a := ih (x + r.onBuy)
    have b := ih (x + r.onPass)
    rw [avg]
    constructor <;> linarith

/-- Best possible improvement over probability p, given only the sign of
the paired numerator and the aggregate target gain d of the leaf. -/
def auditCeiling (numerator p d : ℚ) : ℚ :=
  ((takeBuy numerator + takeBuy d) / 2 - p) * d

/-- Retain fair trials on any list xs fixed before the assignments.
Put the realized gains from all paired files into x. The sum x + total xs
then does not depend on which files were paired. No independence assumption
about source and target gains is needed. -/
theorem partial_audit (xs : List Trial) (x p d fee : ℚ) :
    avg xs x (fun z => takeBuy z * d) - p * d - fee ≤
      auditCeiling (x + total xs) p d - fee := by
  rw [expected_gain, ← sub_mul]
  have h := abs_le.mp (agreement xs x)
  have b := prob_bounds xs x
  refine sub_le_sub ?_ le_rfl
  unfold auditCeiling
  by_cases pos : 0 < d
  · apply mul_le_mul_of_nonneg_right _ pos.le
    simp only [takeBuy, ite_eq_left pos] at h ⊢
    split_ifs at h ⊢ <;> linarith
  · apply mul_le_mul_of_nonpos_right _ (le_of_not_gt pos)
    simp only [takeBuy, ite_eq_right pos] at h ⊢
    split_ifs at h ⊢ <;> linarith

end Rati.Bridge.AcquisitionFeedback
