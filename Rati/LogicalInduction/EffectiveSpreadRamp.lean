/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpread
import Rati.LogicalInduction.EffectiveMovingGateStep

/-!
# Two continuous tests for a rational spread

Each ramp uses only one price denominator to set its width. A positive
gap between the threshold and the spread is at least the reciprocal
of the product of all three denominators. The ramp using the larger
price denominator must therefore have reached its lower plateau.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Ramp

variable {Φ : Type*}

/-- The extra factor of two keeps the entire transition strictly above
zero, including when the denominator parameter is zero. -/
def width (k m : ℕ) : ℚ :=
  1 / (((Signal.limit k).den * (2 * (m + 1) ^ 2) : ℕ) : ℚ)

theorem width_pos (k m : ℕ) : 0 < width k m := by
  have := (Signal.limit k).den_pos
  unfold width
  positivity

private theorem unit_fraction {d : ℚ} (pos : 0 < d) : 1 / (d.den : ℚ) ≤ d := by
  have one : 1 ≤ d.num := Rat.num_pos.mpr pos
  exact (div_le_div_of_nonneg_right (by exact_mod_cast one : (1 : ℚ) ≤ d.num)
    (Nat.cast_nonneg d.den)).trans_eq d.num_div_den

theorem width_lt (k m : ℕ) : width k m < Signal.limit k := by
  have pd := (Signal.limit k).den_pos
  have sq : 0 < (m + 1) ^ 2 := by positivity
  have big : 1 < 2 * (m + 1) ^ 2 := by omega
  have lt : (Signal.limit k).den < (Signal.limit k).den * (2 * (m + 1) ^ 2) := by
    simpa using Nat.mul_lt_mul_of_pos_left big pd
  refine lt_of_lt_of_le ?_ (unit_fraction (Moving.Gate.limit_unit k).1)
  exact one_div_lt_one_div_of_lt (by exact_mod_cast pd) (by exact_mod_cast lt)

/-- Increase linearly from `-(k+1)` to one over the final interval of
length `width k m` below the threshold. -/
def order (k m : ℕ) (d : ℚ) : ℚ :=
  1 - ((k : ℚ) + 2) * ctsIndGt (width k m) (Signal.limit k) d

theorem high (k m : ℕ) {d : ℚ} (le : Signal.limit k ≤ d) : order k m d = 1 := by
  rw [order, ctsIndGt_eq_zero_of_le (width_pos k m) le, mul_zero, sub_zero]

theorem low (k m : ℕ) {d : ℚ} (le : d + width k m ≤ Signal.limit k) :
    order k m d = -((k : ℚ) + 1) := by
  rw [order, ctsIndGt_eq_one_of_ge (width_pos k m) le]
  ring

theorem bounds (k m : ℕ) (d : ℚ) : -((k : ℚ) + 1) ≤ order k m d ∧ order k m d ≤ 1 := by
  have nn : 0 ≤ (k : ℚ) + 2 := by positivity
  unfold order
  constructor
  · linarith only [mul_le_of_le_one_right nn (ctsIndGt_le_one (width k m) (Signal.limit k) d)]
  exact sub_le_self _ (mul_nonneg nn (ctsIndGt_nonneg ..))

theorem neg (k m : ℕ) {d : ℚ} (lt : d < 0) : order k m d ≤ 0 := by
  rw [low k m (by linarith only [lt, width_lt k m])]
  exact neg_nonpos.mpr (by positivity)

private theorem den_sub_le (b q : ℚ) : (b - q).den ≤ b.den * q.den := by
  rw [sub_eq_add_neg, Rat.den_add, Rat.neg_den]
  exact Nat.div_le_self ..

theorem low_of_den (k m : ℕ) (b q : ℚ) (lt : b - q < Signal.limit k)
    (hb : b.den ≤ m) (hq : q.den ≤ m) : order k m (b - q) = -((k : ℚ) + 1) := by
  have den : (Signal.limit k - (b - q)).den ≤ (Signal.limit k).den * (2 * (m + 1) ^ 2) := by
    apply (den_sub_le _ _).trans
    apply Nat.mul_le_mul_left
    apply (den_sub_le _ _).trans
    rw [sq]
    exact (Nat.mul_le_mul (Nat.le_succ_of_le hb) (Nat.le_succ_of_le hq)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have gap : width k m ≤ Signal.limit k - (b - q) := by
    refine le_trans ?_ (unit_fraction (sub_pos.mpr lt))
    exact one_div_le_one_div_of_le (by exact_mod_cast (Signal.limit k - (b - q)).den_pos)
      (by exact_mod_cast den)
  exact low k m (by linarith only [gap])

theorem separated (k : ℕ) (b q : ℚ) (lt : b - q < Signal.limit k) :
    order k b.den (b - q) = -((k : ℚ) + 1) ∨
      order k q.den (b - q) = -((k : ℚ) + 1) := by
  rcases le_total b.den q.den with h | h
  · exact .inr (low_of_den k q.den b q lt h le_rfl)
  exact .inl (low_of_den k b.den b q lt le_rfl h)

def feature (n : ℕ) (j : Φ) (k m : ℕ) : ExpressibleFeature (Option Φ) ℚ :=
  .sub (.const 1) (.mul (.const ((k : ℚ) + 2)) (.ctsIndGtFeature (width k m)
    (.const (Signal.limit k)) (.sub (.price n none) (.price n (some j)))))

theorem rank (n : ℕ) (j : Φ) (k m : ℕ) : (feature n j k m).rank ≤ n := by
  simp [feature, ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature]

theorem value (n : ℕ) (j : Φ) (k m : ℕ) (P : Market (Option Φ) ℚ) :
    (feature n j k m).eval P = order k m (P n none - P n (some j)) := by
  simp only [feature, ExpressibleFeature.eval_sub, ExpressibleFeature.eval,
    ExpressibleFeature.eval_ctsIndGtFeature, order]

end Rati.LogicalInduction.Universal.Effective.Spread.Ramp
