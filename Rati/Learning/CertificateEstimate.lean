/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryWitness
import Rati.Learning.SampleVariance

/-!
# How much to trust an unseen label

Observe m readings on known false inputs. Suppose every label
possible on false has probability at least d. Estimate whether
a label is impossible by giving each unseen label a common
discounted weight. Average under the law given a true input.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {Y : Type*} [Fintype Y] (P : ProbDist Y ℝ) {m : ℕ} {d : ℝ}

def Floor (P : ProbDist Y ℝ) (d : ℝ) := ∀ i, 0 < P i → d ≤ P i

def weight (d : ℝ) (m : ℕ) := 1 / (1 + √((1-d)^m))

def risk (d : ℝ) (m : ℕ) := (1-weight d m)^2

theorem weight_mem (d : ℝ) (m : ℕ) : weight d m ∈ Icc (0:ℝ) 1 := by
  unfold weight
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one
    (le_add_of_nonneg_right (sqrt_nonneg _)) |>.trans_eq (one_div_one)⟩

theorem balanced (hd : d ≤ 1) (m : ℕ) :
    weight d m ^ 2 * (1-d)^m = risk d m := by
  have h₀ := pow_nonneg (sub_nonneg.mpr hd) m
  have he : 1-weight d m = weight d m * √((1-d)^m) := by
    unfold weight
    field_simp
    ring
  rw [risk,he,mul_pow,Real.sq_sqrt h₀]

open Classical in
def absent (w : Fin m → Y) (i : Y) : ℝ := ∏ j, if w j = i then 0 else 1

def score (d : ℝ) (w : Fin m → Y) (i : Y) := weight d m * absent w i

omit [Fintype Y] in
theorem indicator (w : Fin m → Y) (i : Y) :
    absent w i = 0 ∨ absent w i = 1 := by
  classical
  by_cases h : ∃ j, w j = i
  · obtain ⟨j,hj⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]))
  push Not at h
  exact Or.inr (by simp [absent,h])

theorem miss (m : ℕ) (i : Y) :
    (P.iid m).expect (fun w => absent w i) = (1-P i)^m := by
  classical
  let f (x : Y) : ℝ := if x = i then 0 else 1
  have hm : P.expect f = 1-P i := by
    have e : f = fun x => 1 - (if x = i then (1:ℝ) else 0) := by
      funext x
      by_cases h : x = i <;> simp [h,f]
    rw [e,expect_sub,expect_const]
    simp [expect]
  change (P.iid m).expect (fun w => ∏ j, f (w j)) = _
  rw [iid,expect_pi_prod _ (fun _ => f)]
  simp [hm]

open Classical in
def isNull (P : ProbDist Y ℝ) (i : Y) : ℝ := if P i = 0 then 1 else 0

theorem cert_mem (K : Channel Bool Y ℝ) : certified K true ∈ Icc (0:ℝ) 1 := by
  refine ⟨certified_nonneg K true,?_⟩
  rw [certified,← (K true).sum_eq_one]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  exact (K true).nonneg _

theorem local_risk (hd : d ≤ 1) (h : Floor P d) (m : ℕ) (i : Y) :
    (P.iid m).expect (fun w => (score d w i - isNull P i)^2) ≤ risk d m := by
  have hs : (P.iid m).expect (fun w => score d w i ^ 2) =
      weight d m ^ 2 * (1-P i)^m := by
    rw [← miss,← expect_const_mul]
    apply expect_congr
    intro w
    rw [score,mul_pow]
    rcases indicator w i with he|he <;> simp [he]
  rcases (P.nonneg i).eq_or_lt with he|hp
  · rw [centered_second _ (fun w => score d w i),hs]
    have hm : (P.iid m).expect (fun w => score d w i) = weight d m := by
      simp only [score,expect_const_mul,miss,← he,sub_zero,one_pow,mul_one]
    simp only [hm,isNull,← he,ite_true,sub_zero,one_pow,mul_one,sub_self,zero_add,risk]
    exact le_of_eq (by ring)
  simp only [isNull,ite_eq_right hp.ne',sub_zero,hs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (P.le_one i))
    (sub_le_sub_left (h i hp) 1) m) (sq_nonneg _)).trans_eq (balanced hd m)

theorem swap {X : Type*} [Fintype X] (Q : ProbDist X ℝ) (f : Y → X → ℝ) :
    P.expect (fun y => Q.expect (f y)) = Q.expect (fun x => P.expect (fun y => f y x)) := by
  simp only [expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_bound (f g : Y → ℝ) :
    (P.expect f - P.expect g)^2 ≤ P.expect (fun i => (f i-g i)^2) := by
  let u (i : Y) := f i-g i
  have h : 0 ≤ P.expect (fun i => (u i-P.expect u)^2) :=
    (P.expect_const 0).symm.le.trans (P.expect_mono fun _ => sq_nonneg _)
  rw [centered_second,sub_self] at h
  rw [← expect_sub]
  exact sub_nonneg.mp (by simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using h)

def estimate (d : ℝ) (Q : ProbDist Y ℝ) (w : Fin m → Y) := Q.expect (score d w)

/-- One rule works for every finite set of labels, with no
factor for the size of the set. -/
theorem upper (K : Channel Bool Y ℝ) (hd : d ≤ 1) (h : Floor (K false) d) (m : ℕ) :
    ((K false).iid m).expect (fun w => (estimate d (K true) w - certified K true)^2)
      ≤ risk d m := by
  have he : certified K true = (K true).expect (isNull (K false)) := by
    simp [certified,isNull,expect]
  rw [he]
  refine (((K false).iid m).expect_mono fun w =>
    average_bound (K true) (score d w) (isNull (K false))).trans ?_
  rw [swap _ _ (fun w i => (score d w i-isNull (K false) i)^2)]
  exact ((K true).expect_mono fun i => local_risk _ hd h m i).trans_eq ((K true).expect_const _)

end Rati.Learning.SampleConversion.BinarySource.Calibration
