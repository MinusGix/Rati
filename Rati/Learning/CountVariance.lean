/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountBlocks

/-!
# Variance matching with a pilot sample

An unbiased score may take values outside the unit interval.
A pair of independent inputs suffices to estimate the variance
missing from a proposed count statistic. A separate pilot uses
these pairs to set the amplitude of independent random signs.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

variable {A : Type*} [Fintype A] {a b k : ℕ} (P : ProbDist A ℝ) (f : A → ℝ)

def spread (P : ProbDist A ℝ) (f : A → ℝ) :=
  P.expect (fun i => f i ^ 2) - (P.expect f) ^ 2

theorem spread_eq : spread P f = P.expect (fun i => (f i - P.expect f) ^ 2) := by
  rw [centered_second, sub_self, zero_pow (by decide), add_zero]
  rfl

/-- The variance to add to b times an average of a independent scores. -/
def gap (a b : ℕ) :=
  b * coinVar (P.expect f) - (b:ℝ) ^ 2 / a * spread P f

def pilot (f : A → ℝ) (a b : ℕ) (z : A × A) :=
  b * (f z.1 - f z.1 * f z.2) - (b:ℝ) ^ 2 / a * (f z.1 ^ 2 - f z.1 * f z.2)

theorem pair_law {B : Type*} [Fintype B] (Q : ProbDist B ℝ) (g : A × B → ℝ) :
    (P.prod Q).expect g = P.expect (fun i => Q.expect (fun j => g (i,j))) := by
  simp only [expect, Fintype.sum_prod_type, ProbDist.prod_apply, Finset.mul_sum, mul_assoc]

theorem pilot_mean (a b : ℕ) : (P.prod P).expect (pilot f a b) = gap P f a b := by
  rw [pair_law]
  simp only [pilot, expect_sub, expect_const, expect_const_mul, expect_mul_const,
    gap, coinVar, spread]
  ring

def base (f : A → ℝ) (b : ℕ) (w : Fin a → A) :=
  b * sampleAverage f w

theorem base_mean (ha : 0 < a) :
    (P.iid a).expect (base f b) = b * P.expect f := by
  unfold base
  rw [expect_const_mul, expect_sampleAverage _ _ ha]

theorem base_second (ha : 0 < a) :
    (P.iid a).expect (fun w => base f b w ^ 2) =
      (b * P.expect f) ^ 2 + (b:ℝ) ^ 2 / a * spread P f := by
  have he := P.variance_sampleAverage f ha
  rw [centered_second, expect_sampleAverage _ _ ha, sub_self, zero_pow (by decide),
    add_zero] at he
  simp only [base, mul_pow, expect_const_mul, spread]
  rw [show (P.iid a).expect (fun w => sampleAverage f w ^ 2) =
    ((P.expect fun i => f i ^ 2) - (P.expect f) ^ 2) / a + (P.expect f) ^ 2
    from sub_eq_iff_eq_add.mp he]
  ring

def signs : ProbDist Bool ℝ := uniform

def adjust (f : A → ℝ) (b : ℕ) (d : ℝ) (z : (Fin a → A) × Bool) :=
  base f b z.1 + if z.2 then √d else -√d

theorem adjust_mean (ha : 0 < a) (d : ℝ) :
    ((P.iid a).prod signs).expect (adjust f b d) = b * P.expect f := by
  rw [pair_law, ← base_mean P f ha]
  refine congrArg (P.iid a).expect (funext fun i => ?_)
  simp only [expect, Fintype.sum_bool, signs, uniform_apply, Fintype.card_bool, Nat.cast_ofNat,
    adjust, Bool.false_eq_true, ↓reduceIte]
  ring

theorem adjust_second (ha : 0 < a) (d : ℝ) :
    ((P.iid a).prod signs).expect (fun z => adjust f b d z ^ 2) =
      (b * P.expect f) ^ 2 + (b:ℝ)^2 / a * spread P f + max d 0 := by
  rw [pair_law, ← base_second P f ha, ← (P.iid a).expect_const (max d 0), ← expect_add]
  refine congrArg (P.iid a).expect (funext fun i => ?_)
  simp only [expect, Fintype.sum_bool, signs, uniform_apply, Fintype.card_bool, Nat.cast_ofNat,
    adjust, Bool.false_eq_true, ↓reduceIte]
  have he : √d ^ 2 = max d 0 := by
    rcases le_total d 0 with h|h
    · rw [sqrt_eq_zero_of_nonpos h, max_eq_right h]
      norm_num
    rw [sq_sqrt h, max_eq_left h]
  linarith only [he]

theorem count_second (Q : ProbDist Bool ℝ) (b : ℕ) :
    (Q.iid b).expect (fun w => count w ^ 2) = (b * Q true) ^ 2 + b * coinVar (Q true) := by
  have he := count_variance Q b
  rw [centered_second, count_mean, sub_self, zero_pow (by decide), add_zero] at he
  linarith only [he]

def magnitude {X : Type*} [Fintype X] (g : X → ℝ) := ∑ x, |g x|

theorem mag_pos : 0 ≤ magnitude f := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mag_le (i : A) : |f i| ≤ magnitude f :=
  Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem average_bound (hk : 0 < k) (w : Fin k → A) :
    |sampleAverage f w| ≤ magnitude f := by
  rw [sampleAverage, abs_mul, abs_of_pos (by positivity : 0 < (k:ℝ)⁻¹)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => mag_le f (w i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hs)
    (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans_eq (inv_mul_cancel_left₀ (by positivity) _)

theorem average_error (hk : 0 < k) :
    (P.iid k).expect (fun w => |P.expect f - sampleAverage f w|) ≤
      √(magnitude f ^ 2 / k) := by
  have he : P.expect (fun x => f x ^ 2) ≤ magnitude f ^ 2 := by
    refine (P.expect_mono (g := fun _ => magnitude f ^ 2) ?_).trans_eq (P.expect_const _)
    exact fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mag_le f x) _
  have hv := (P.iid k).expect_abs_le_sqrt (fun w => sampleAverage f w - P.expect f)
  rw [P.variance_sampleAverage f hk] at hv
  simp_rw [abs_sub_comm (P.expect f)]
  exact hv.trans (sqrt_le_sqrt (div_le_div_of_nonneg_right
    ((sub_le_self _ (sq_nonneg _)).trans he) (Nat.cast_nonneg _)))

def amplitude (f : A → ℝ) (a b : ℕ) :=
  max (b:ℝ) (magnitude (base (a := a) f b) + √(magnitude (pilot f a b)))

theorem adjusted_bound (hk : 0 < k) (w : Fin k → A × A) (z : (Fin a → A) × Bool) :
    |adjust f b (sampleAverage (pilot f a b) w) z| ≤ amplitude f a b := by
  refine le_trans ?_ (le_max_right _ _)
  refine (abs_add_le _ _).trans (add_le_add (mag_le (base f b) z.1) ?_)
  have hh := sqrt_le_sqrt ((le_abs_self _).trans (average_bound (pilot f a b) hk w))
  split
  · rwa [abs_of_nonneg (sqrt_nonneg _)]
  rwa [abs_neg, abs_of_nonneg (sqrt_nonneg _)]

end Rati.Learning.CountSimulation
