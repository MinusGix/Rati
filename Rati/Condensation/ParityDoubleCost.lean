/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDoubleGain
import Rati.Condensation.RationalEntropy

/-!
# What concentrated announcements cost each reader
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

open Weak Priority Rati.Condensation.Bracket
variable (n : Noise) {r q : ℝ}

/-- One biased coin per reader for the whole word. -/
def boost (r : ℝ) := (1+0.75*r)*(2*r)

theorem boost_mem (hr : r ∈ Ioc (0 : ℝ) 0.15) :
    2*r < boost r ∧ boost r < 1 := by
  unfold boost
  constructor
  · linarith only [sq_pos_of_pos hr.1]
  linarith only [hr.2,mul_le_mul_of_nonneg_right hr.2 hr.1.le]

private theorem binary_double {x : ℝ} (hi : 2 * x ≤ 1) :
    binEntropy (2*x) ≤ 2*binEntropy x - 2*x*log 2 := by
  have a := concaveOn_negMulLog.2 (mem_Ici.mpr (sub_nonneg.mpr hi)) (mem_Ici.mpr zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,negMulLog_one] at a
  rw [show 1/2*(1-2*x)+1/2*1 = 1-x by ring] at a
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_mul 2 x,
    show negMulLog 2 = -2 * log 2 by rw [negMulLog]]
  linarith only [a]

private theorem scale_binary {x k : ℝ} (lo : 0 ≤ x) (hi : k * x ≤ 1) (hk : 1 ≤ k) :
    binEntropy (k*x) ≤ k * binEntropy x := by
  have p := zero_lt_one.trans_le hk
  have h := strictConcave_binEntropy.concaveOn.2
    (show k*x ∈ Icc (0 : ℝ) 1 from ⟨mul_nonneg p.le lo,hi⟩)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (inv_nonneg.mpr p.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ hk)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,inv_mul_cancel_left₀ p.ne',binEntropy_zero] at h
  exact (inv_mul_le_iff₀ p).mp h

private theorem side_double (hr : r ∈ Ioc (0 : ℝ) 0.15) :
    side n.p (boost r) ≤ 2 * side n.p r - r * log 2 + 0.75*r*binEntropy r := by
  have h := boost_mem hr
  have u : n.p ∈ Icc (0 : ℝ) 1 := ⟨n.pos.le,by linarith only [n.small]⟩
  have v : 1-n.p ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [n.small],by linarith only [n.pos]⟩
  have two {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : a*(2*r) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1 (by linarith only [hr.1]),(mul_le_of_le_one_left
      (by linarith only [hr.1]) ha.2).trans (h.1.trans h.2).le⟩
  have base {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
      binEntropy (a*(2*r)) ≤ 2*binEntropy (a*r) - 2*(a*r)*log 2 := by
    rw [mul_left_comm]
    exact binary_double (by rw [mul_left_comm]; exact (two ha).2)
  have more {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
      binEntropy (a*boost r) ≤ (1+0.75*r)*binEntropy (a*(2*r)) := by
    rw [boost,mul_left_comm]
    apply scale_binary (two ha).1 _ (by linarith only [hr.1])
    rw [mul_left_comm]
    exact (mul_le_of_le_one_left (show 0 ≤ boost r by linarith only [h.1,hr.1]) ha.2).trans h.2.le
  have m := strictConcave_binEntropy.concaveOn.2 (two u) (two v)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at m
  rw [show 1/2*(n.p*(2*r))+1/2*((1-n.p)*(2*r)) = r by ring] at m
  unfold side
  linarith only [base u,base v,more u,more v,mul_le_mul_of_nonneg_left m hr.1.le]

private theorem binary_high {q v : ℚ} (h : q ∈ Ioo (0 : ℚ) 1 ∧ (binary q).hi < v) :
    binEntropy q < (v : ℝ) :=
  (binary_spec h.1).2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr h.2)

private theorem small_prices (lo : 0.158 ≤ n.p) (hr : r ∈ Ioc (0 : ℝ) 0.148) :
    0.75*binEntropy r + binEntropy ((1-n.p)*r) < log 2 := by
  have a := binary_high (q := 0.148) (v := 0.42) (by decide +kernel)
  have b := binary_high (q := 0.125) (v := 0.377) (by decide +kernel)
  norm_num at a b
  have u : binEntropy r < 0.42 := by
    refine lt_of_le_of_lt (binEntropy_strictMonoOn.monotoneOn
      ⟨hr.1.le,by linarith only [hr.2]⟩ ⟨by norm_num,by norm_num⟩ hr.2) ?_
    norm_num
    exact a
  have z : (1-n.p)*r ≤ 0.125 := by
    linarith only [hr.2,mul_le_mul_of_nonneg_right lo hr.1.le]
  have v : binEntropy ((1-n.p)*r) < 0.377 := by
    refine lt_of_le_of_lt (binEntropy_strictMonoOn.monotoneOn
      ⟨mul_nonneg (by linarith only [n.small]) hr.1.le,by linarith only [z]⟩
      ⟨by norm_num,by norm_num⟩ z) ?_
    norm_num
    exact b
  linarith only [u,v,ln_two.1]

/-- The entropy saving from concentrating the flags absorbs both
the higher probability and the advantage of priority. -/
theorem side_boost (lo : 0.158 ≤ n.p) (hr : r ∈ Ioc (0 : ℝ) 0.148) (le : q ≤ r) :
    side n.p (boost r) < 2 * Priority.left n.p q r := by
  have a := side_double n ⟨hr.1,by linarith only [hr.2]⟩
  have h := mul_lt_mul_of_pos_left (small_prices n lo hr) hr.1
  have p := binEntropy_nonneg (mul_nonneg (show 0 ≤ 1-n.p by linarith only [n.small]) hr.1.le)
    (by linarith only [hr.2,mul_pos n.pos hr.1])
  unfold side at a
  unfold side Priority.left
  linarith only [a,h,mul_le_mul_of_nonneg_right le p]

theorem joint_boost (lo : 0.158 ≤ n.p) (hr : r ∈ Ioc (0 : ℝ) 0.15) (lt : q < r) :
    information n + joint n.p (boost r) (boost r) < 2 * joint n.p q r := by
  have h := boost_mem hr
  have u := h.1.trans h.2
  have v : r < 1 := by linarith only [hr.2]
  have f := joint_double n (by unfold corr; linarith only [lo]) hr
  have g := joint_strict_left n v (lt.trans v).le v.le lt
  have i := joint_strict_left n h.2 u.le h.2.le h.1
  have j := joint_strict_right n u u.le h.2.le h.1
  linarith only [f,g,i,j]

/-- Concentration increases the expected number of correct guesses
even against the more accurate of the two one-pair predictions. -/
theorem boost_gain (hr : r ∈ Ioc (0 : ℝ) 0.15) (le : q ≤ r) (small : r ≤ corr n) :
    (1-n.p)*boost r*(2-boost r) > 2*(r+(1-2*n.p)*q-(1-n.p)*q*r) := by
  have e : 0 < 1 - 6*r - 2.25*r^2 := by
    linarith only [hr.2,mul_le_mul_of_nonneg_right hr.2 hr.1.le]
  have g : 4*r-2*r^2 < boost r*(2-boost r) := by
    unfold boost
    linarith only [mul_pos (sq_pos_of_pos hr.1) e]
  have u : 0 ≤ 1-2*n.p-(1-n.p)*r := by
    unfold corr at small
    linarith only [small,mul_pos n.pos hr.1]
  linarith only [mul_le_mul_of_nonneg_right le u,
    mul_lt_mul_of_pos_left g (show 0 < 1-n.p by linarith only [n.small])]

end Rati.Condensation.NoisyParity.Words.Double
