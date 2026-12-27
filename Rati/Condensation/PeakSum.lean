/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PeakTest

/-!
# A finite small-interval bound for sums of independent letters

Apply a truncated exponential to the sum and average out one
letter at a time. The covariance pays a fixed amount on a
neighborhood of the mean, while its total is O(√n).
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function

variable {n : ℕ} {E : Type} {f : Fin n → E → ℝ} {A D a V : ℝ}

theorem linear_update (x : Fin n → E) (i : Fin n) (y : E) :
    linearScore f (update x i y) = linearScore f x - f i (x i) + f i y := by
  unfold linearScore
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => f j (x j)) (Finset.mem_univ i),
    update_self,add_sub_cancel_right]
  refine congrArg (· + f i y) (Finset.sum_congr rfl fun j l => ?_)
  rw [update_of_ne (Finset.mem_erase.mp l).1]

variable [Fintype E] {p : Fin n → Law E}

theorem peak_one_shift (t : ℝ) (b : ∀ i, Peak (p i) (f i) A D a V) (u : 0 < A) (i : Fin n) :
    (a * A * jump A D) * (tensor p).p.expect (fun x => kernel (linearScore f x + t)) ≤
      (tensor p).p.expect (fun x => f i (x i) * probe A (linearScore f x + t)) := by
  rw [← ProbDist.expect_const_mul,← avg_expect p i
    (fun x => f i (x i) * probe A (linearScore f x + t))]
  refine (tensor p).p.expect_mono fun x => ?_
  obtain ⟨v,w⟩ := (b i).bounds (x i)
  simp only [avg,linear_update,update_self]
  have k (y : E) : linearScore f x - f i (x i) + f i y + t =
      linearScore f x - f i (x i) + t + f i y := by ring
  simp only [k]
  exact (b i).gain u (by linarith only [w]) (by linarith only [v])

theorem peak_one (b : ∀ i, Peak (p i) (f i) A D a V) (u : 0 < A) (i : Fin n) :
    (a * A * jump A D) * (tensor p).p.expect (fun x => kernel (linearScore f x)) ≤
      (tensor p).p.expect (fun x => f i (x i) * probe A (linearScore f x)) := by
  simpa only [add_zero] using peak_one_shift 0 b u i

theorem peak_sum_shift (t : ℝ) (b : ∀ i, Peak (p i) (f i) A D a V) (u : 0 < A) :
    n * ((a * A * jump A D) * (tensor p).p.expect (fun x => kernel (linearScore f x + t))) ≤
      (tensor p).p.expect (fun x => linearScore f x * probe A (linearScore f x + t)) := by
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => peak_one_shift t b u i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  refine t.trans_eq ?_
  simp only [linearScore,Finset.sum_mul,expect_partial]

theorem peak_sum (b : ∀ i, Peak (p i) (f i) A D a V) (u : 0 < A) :
    n * ((a * A * jump A D) * (tensor p).p.expect (fun x => kernel (linearScore f x))) ≤
      (tensor p).p.expect (fun x => linearScore f x * probe A (linearScore f x)) := by
  simpa only [add_zero] using peak_sum_shift 0 b u

theorem peak_rms (b : ∀ i, Peak (p i) (f i) A D a V) :
    RMS (tensor p).p (linearScore f) (√n * (1 + √V)) := by
  refine ⟨by positivity,?_⟩
  simp only [sq,linear_pair (p := p) (f := f) (fun i => (b i).mean) f]
  have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (b i).variance)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  simp only [sq] at k
  refine k.trans ?_
  rw [← sq,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rcases le_total 0 V with h|h
  · nlinarith only [sq_sqrt h,sqrt_nonneg V]
  exact h.trans (sq_nonneg _)

def peakFactor (A D a V : ℝ) :=
  (1 + √V) * exp ((1 + A)/2) / (a * A * jump A D)

theorem peakFactor_pos (u : 0 < A) (v : 0 < a) (D V : ℝ) : 0 < peakFactor A D a V :=
  div_pos (by positivity) (mul_pos (mul_pos v u) (jump_pos D u))

theorem peak_small_shift (t : ℝ) (b : ∀ i, Peak (p i) (f i) A D a V)
    (u : 0 < A) (v : 0 < a) (h : 0 < n) :
    √n * (tensor p).p.expect (fun x => kernel (linearScore f x + t)) ≤ peakFactor A D a V := by
  have j : RMS (tensor p).p (fun x => probe A (linearScore f x + t)) (exp ((1 + A)/2)) :=
    ⟨(exp_pos _).le,((tensor p).p.expect_mono (fun x => probe_sq A (linearScore f x + t))).trans_eq
      ((tensor p).p.expect_const _)⟩
  have k := (peak_sum_shift t b u).trans ((peak_rms b).mul_le j)
  apply (le_div_iff₀ (mul_pos (mul_pos v u) (jump_pos D u))).mpr
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr (Nat.cast_pos.mpr h))
  rw [← mul_assoc,← mul_assoc (√n) (√n),mul_self_sqrt (Nat.cast_nonneg _)]
  linarith only [k]

theorem peak_small (b : ∀ i, Peak (p i) (f i) A D a V) (u : 0 < A) (v : 0 < a) (h : 0 < n) :
    √n * (tensor p).p.expect (fun x => kernel (linearScore f x)) ≤ peakFactor A D a V := by
  simpa only [add_zero] using peak_small_shift 0 b u v h

end Rati.Condensation.Law.Marginal
