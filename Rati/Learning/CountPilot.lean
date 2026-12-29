/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountVariance

/-!
# Total error averaged over the pilot sample

Variance can be added by independent randomization. A small
excess variance in the inputs is also allowed. It contributes
linearly to the bound and permits approaching the limiting
conversion rate from either side.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

variable {A : Type*} [Fintype A] {a b k n : ℕ} {v h δ : ℝ}
    (P : ProbDist A ℝ) (Q : ProbDist Bool ℝ) (f : A → ℝ)

/-- Pilot error in the conditional second moment of a block. -/
theorem error_pilot (ha : 0 < a) (hk : 0 < k) (hd : 0 ≤ δ)
    (hg : -(b * δ) ≤ gap P f a b) (hm : P.expect f = Q true) :
    ((P.prod P).iid k).expect (fun w =>
      |(Q.iid b).expect (fun j => count j ^ 2) -
        ((P.iid a).prod signs).expect (fun z =>
          adjust f b (sampleAverage (pilot f a b) w) z ^ 2)|) ≤
      √(magnitude (pilot f a b) ^ 2 / k) + b * δ := by
  refine le_trans ?_ (add_le_add_left (average_error (P.prod P) (pilot f a b) hk) _)
  apply expect_add_le
  intro w
  rw [adjust_second P f ha, count_second, ← hm, ← sub_sub, add_sub_add_left_eq_sub,
    pilot_mean]
  let d := sampleAverage (pilot f a b) w
  let g := gap P f a b
  change |g - max d 0| ≤ |g - d| + b * δ
  refine (abs_sub_le _ (max g 0) _).trans ?_
  rw [add_comm |g - d|]
  refine add_le_add ?_ (abs_max_sub_max_le_abs _ _ _)
  rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]
  have hu : 0 ≤ (b:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hd
  rw [neg_sub, sub_le_iff_le_add]
  exact max_le (le_add_of_nonneg_left hu) (by unfold g; linarith only [hg])

def correction (f : A → ℝ) (a b k : ℕ) (δ : ℝ) :=
  √(magnitude (pilot f a b) ^ 2 / k) + b * δ

def penalty (f : A → ℝ) (a b k n : ℕ) (δ v h : ℝ) :=
  3 * h / √((n * b:ℕ) * v) + n *
    (2 / h ^ 2 * correction f a b k δ + 16 / h ^ 3 * amplitude f a b ^ 3)

theorem pilot_test (ha : 0 < a) (hk : 0 < k) (hd : 0 ≤ δ)
    (hg : -(b * δ) ≤ gap P f a b) (hm : P.expect f = Q true)
    (hv : 0 < v) (hq : v ≤ coinVar (Q true)) (hn : 0 < n * b) (hh : 0 < h)
    {z : Word (n * b) → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    (Q.iid (n * b)).expect z ≤
      ((P.prod P).iid k).expect (fun w => (((P.iid a).prod signs).iid n).expect
        (fun y => (render (shuffle (n * b)) hh
          (∑ i, adjust f b (sampleAverage (pilot f a b) w) (y i))).expect z)) +
        penalty f a b k n δ v h := by
  have he (w : Fin k → A × A) :=
    compare_count ((P.iid a).prod signs) Q (adjust f b (sampleAverage (pilot f a b) w))
      ((adjust_mean P f ha _).trans (congrArg (fun u => (b:ℝ) * u) hm))
      (adjusted_bound f hk w) (le_max_left _ _) hv hq hn hh hz
  have hl := ((P.prod P).iid k).expect_mono he
  simp only [expect_const, expect_add, expect_const_mul] at hl
  refine hl.trans (add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (error_pilot P Q f ha hk hd hg hm)
        (by positivity : 0 ≤ 2 / h ^ 2)) _) (Nat.cast_nonneg _)) _) _)

end Rati.Learning.CountSimulation
