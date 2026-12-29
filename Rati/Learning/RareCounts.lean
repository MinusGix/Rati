/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountDifferences

/-!
# Repacking rare successes

Replace one coin of probability t with a group of b independent
coins of probability t/b. In one half of a sample the other half
provides the smoothing needed to make this replacement cheaply.
The error is at most 8t for the entire sample.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.Rare
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {P Q R : ProbDist Bool ℝ} {n m b : ℕ} {F : ℝ → ℝ} {d t : ℝ}

theorem toss (P : ProbDist Bool ℝ) (F : ℝ → ℝ) (x : ℝ) :
    P.expect (fun i => F (x + hit i)) = F x + P true * diff F x := by
  simp [hit, expect, complement, diff]
  ring

theorem avg_succ (P : ProbDist Bool ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    avg P (n+1) F x = (1 - P true) * avg P n F x + P true * avg P n F (x+1) := by
  unfold avg count
  rw [sum_succ]
  simp [expect, hit, complement]
  ring

theorem linear_lower (Q : ProbDist Bool ℝ) (hd : 0 ≤ d)
    (hf : ∀ x, |diff (diff F) x| ≤ d) (b : ℕ) (x : ℝ) :
    F x + (b * Q true) * diff F x ≤ avg Q b F x + (b * Q true)^2 * d := by
  induction b generalizing x with
  | zero => simp [avg,count]
  | succ b ih =>
    have ha := mul_le_mul_of_nonneg_left (ih x) (sub_nonneg.mpr (Q.le_one true))
    have hb := mul_le_mul_of_nonneg_left (ih (x+1)) (Q.nonneg true)
    have hc := mul_le_mul_of_nonneg_left (abs_le.mp (hf x)).1
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg (Q true)))
    have he : F (x+1) = diff F x + F x := by rw [diff,sub_add_cancel]
    rw [diff] at hc
    rw [he] at hb
    rw [avg_succ, Nat.cast_succ]
    linarith only [ha,hb,hc,mul_nonneg (sq_nonneg (Q true)) hd,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg (Q true))) hd]

theorem replace (P Q : ProbDist Bool ℝ) (hm : P true = b * Q true)
    (hd : 0 ≤ d) (hf : ∀ x, |diff (diff F) x| ≤ d) (n : ℕ) (x : ℝ) :
    avg P n F x ≤ avg Q (n*b) F x + n * ((P true)^2 * d) := by
  have he (y : ℝ) : P.expect (fun i => F (y + hit i)) ≤
      (Q.iid b).expect (fun w => F (y + count w)) + (P true)^2 * d := by
    rw [toss, hm]
    exact linear_lower Q hd hf b y
  unfold avg
  simp_rw [count_blocks (n := n) (b := b)]
  rw [block_law Q (fun w => F (x + ∑ i, count (w i)))]
  exact replace_sum he n x

theorem half (hm : P true = b * Q true)
    (hu : n * P true ≤ 2 * (m * coinVar (R true))) (hp : 0 < m)
    (hf : ∀ x, |F x| ≤ 1) (x : ℝ) :
    avg P (n+n) (avg R (m+m) F) x ≤
      avg Q ((n+n)*b) (avg R (m+m) F) x + 4 * P true := by
  obtain ⟨d,hd,ha,hb⟩ := curvature R hp hf
  refine (replace P Q hm hd hb _ _).trans (add_le_add_right ?_ _)
  rw [Nat.cast_add]
  have he : (n:ℝ) * P true * d ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hu hd, ha]
  linarith only [mul_le_mul_of_nonneg_right he (P.nonneg true)]

/-- Any count test on two equal even halves, including tests
which inspect the order after shuffling. -/
theorem repack_test (hm : P true = b * Q true) (hb : 0 < b)
    (ht : P true ≤ 1 / 2) (hn : 0 < n) (hf : ∀ x, |F x| ≤ 1) (x : ℝ) :
    avg P ((n+n)+(n+n)) F x ≤ avg Q (((n+n)+(n+n))*b) F x + 8 * P true := by
  have hu : n * P true ≤ 2 * (n * coinVar (P true)) := by
    unfold coinVar
    linarith only [mul_le_mul_of_nonneg_left ht
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (P.nonneg true))]
  have hq : Q true ≤ 1 / 2 :=
    (le_mul_of_one_le_left (Q.nonneg _) (by exact_mod_cast hb : (1 : ℝ) ≤ b)).trans
      (hm.symm.le.trans ht)
  have hv : n * P true ≤ 2 * ((↑(n*b : ℕ) : ℝ) * coinVar (Q true)) := by
    rw [hm, Nat.cast_mul,coinVar]
    linarith only [mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) b))
        (Q.nonneg true))]
  have h₁ := half hm hu hn hf x
  have h₂ := half hm hv (Nat.mul_pos hn hb) hf x
  rw [← add_mul] at h₂
  rw [avg_swap Q P] at h₁
  rw [avg_add P, add_mul (n+n) (n+n), avg_add Q]
  linarith only [h₁,h₂]

/-- Keep the total number of successes and shuffle. Even when
the expected number is small the error vanishes with t. -/
theorem repack {Θ : Type*} {K U : Channel Θ Bool ℝ}
    (hm : ∀ x, U x true = b * K x true) (hb : 0 < b)
    (ht : ∀ x, U x true ≤ t) (hl : t ≤ 1 / 2) (hn : 0 < n) :
    (K.iid (((n+n)+(n+n))*b)).Simulates (U.iid ((n+n)+(n+n))) (8*t) := by
  let m := (n+n)+(n+n)
  let G : Channel (Word (m*b)) (Word m) ℝ :=
    ⟨fun w => blend (shuffle m) (count w)⟩
  refine ⟨G,fun x => tv_test fun z hz => ?_⟩
  let F := lookup z
  have he := repack_test (hm x) hb ((ht x).trans hl) hn (lookup_bound hz) 0
  simp only [avg,zero_add] at he
  change ((U x).iid m).expect z ≤ (((K x).iid (m*b)).bind G.kernel).expect z + _
  rw [shuffle_test,expect_bind]
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left (ht x) (by norm_num : (0:ℝ) ≤ 8)) _)

end Rati.Learning.SampleConversion.Rare
