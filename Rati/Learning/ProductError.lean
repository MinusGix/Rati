/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductMoments
import Rati.Learning.SampleVariance

/-! # Absolute error from a sum of independent scores

Use each observation's own variance bound. Bias is measured
only after combining the scores, allowing cancellations.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Real

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)]

theorem expect_abs_le_sqrt (p : ProbDist A ℝ) (g : A → ℝ) :
    p.expect (fun x => |g x|) ≤ √(p.expect fun x => g x ^ 2) := by
  let h := fun x => |g x|
  have hn : 0 ≤ p.expect (fun x => (h x - p.expect h) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)
  rw [centered_second] at hn
  simp only [h, sq_abs, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hn
  exact (le_abs_self _).trans (abs_le_sqrt (sub_nonneg.mp hn))

theorem expect_abs_error (p : ProbDist A ℝ) (g : A → ℝ) {a v r : ℝ}
    (hv : p.expect (fun x => (g x - p.expect g) ^ 2) ≤ v)
    (hb : |p.expect g - a| ≤ r) :
    p.expect (fun x => |g x - a|) ≤ √v + r := by
  have hu := (p.expect_abs_le_sqrt (fun x => g x - p.expect g)).trans
    (Real.sqrt_le_sqrt hv)
  have he := p.expect_mono fun x => abs_sub_le (g x) (p.expect g) a
  rw [expect_add, expect_const] at he
  exact he.trans (add_le_add hu hb)

theorem expect_pi_sum (p : ∀ i, ProbDist (Y i) ℝ) (g : ∀ i, Y i → ℝ) :
    (pi p).expect (fun x => ∑ i, g i (x i)) = ∑ i, (p i).expect (g i) := by
  rw [expect_sum (pi p) (fun i x => g i (x i))]
  exact Finset.sum_congr rfl fun i _ => expect_pi_eval p i (g i)

theorem variance_pi_sum (p : ∀ i, ProbDist (Y i) ℝ) (g : ∀ i, Y i → ℝ) :
    (pi p).expect (fun x =>
      ((∑ i, g i (x i)) - (pi p).expect (fun w => ∑ i, g i (w i))) ^ 2) =
      ∑ i, (p i).expect (fun y => (g i y - (p i).expect (g i)) ^ 2) := by
  simp only [expect_pi_sum, ← Finset.sum_sub_distrib]
  exact expect_pi_sum_sq p (fun i y => g i y - (p i).expect (g i)) fun i => by
    rw [expect_sub, expect_const, sub_self]

theorem variance_iid_sum (p : ProbDist A ℝ) (g : A → ℝ) (n : ℕ) :
    (p.iid n).expect (fun x =>
      ((∑ i, g (x i)) - (p.iid n).expect (fun w => ∑ i, g (w i))) ^ 2) ≤
      n * p.expect (fun y => g y ^ 2) := by
  rw [iid, variance_pi_sum _ (fun _ => g), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, centered_second, sub_self, zero_pow (by decide), add_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)

end Rati.Learning.ProbDist
