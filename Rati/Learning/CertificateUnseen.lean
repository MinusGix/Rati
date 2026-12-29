/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateSamples

/-!
# Probability of labels missing from the false-input sample

The total true-input mass of unseen labels exceeds the target
almost surely. In expectation the excess is at most the miss
probability of a single rare label times the remaining mass.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ) {m n : ℕ} {d : ℝ}

def unseen (Q : ProbDist Y ℝ) (w : Fin m → Y) := Q.expect (absent w)

theorem exact_mean :
    (K true).expect (isNull (K false)) = certified K true := by
  simp [certified,isNull,expect]

theorem unseen_range {w : Fin m → Y} (h : (K false).iid m w ≠ 0) :
    unseen (K true) w ∈ Icc (certified K true) 1 := by
  classical
  refine ⟨?_,((K true).expect_mono (g:=fun _ => 1) (fun i => ?_)).trans_eq
    ((K true).expect_const 1)⟩
  · rw [← exact_mean]
    apply expect_mono
    intro i
    by_cases hi : K false i = 0
    · have hh (j : Fin m) : w j ≠ i := by
        intro he
        apply h
        rw [iid_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [he,hi])
      simp [isNull,hi,absent,hh]
    simp only [isNull,ite_eq_right hi]
    rcases indicator w i with he|he <;> simp [he]
  rcases indicator w i with he|he <;> simp [he]

theorem unseen_mean (h : Floor (K false) d) (m : ℕ) :
    ((K false).iid m).expect (unseen (K true)) ≤
      certified K true + (1-d)^m * (1-certified K true) := by
  unfold unseen
  rw [swap,← exact_mean]
  let z := isNull (K false)
  have e : (K true).expect (fun i => z i + (1-d)^m*(1-z i)) =
      (K true).expect z + (1-d)^m*(1-(K true).expect z) := by
    rw [expect_add,expect_const_mul,expect_sub,expect_const]
  refine le_trans ?_ e.le
  apply expect_mono
  intro i
  rw [miss]
  rcases ((K false).nonneg i).eq_or_lt with he|hp
  · simp [z,isNull,← he]
  simpa [z,isNull,hp.ne'] using pow_le_pow_left₀ (sub_nonneg.mpr ((K false).le_one i))
    (sub_le_sub_left (h i hp) 1) m

theorem conditional (Q : ProbDist Y ℝ) (w : Fin m → Y) (d a : ℝ) (hn : 0 < n) :
    (Q.iid n).expect (fun v => (empirical d w v - a)^2) =
      (weight d m * unseen Q w - a)^2 +
        (1/(n:ℝ)) * weight d m ^ 2 * unseen Q w * (1-unseen Q w) := by
  have he := Q.variance_sampleAverage (score d w) hn
  rw [centered_second,expect_sampleAverage _ _ hn,sub_self] at he
  have hm : Q.expect (score d w) = weight d m * unseen Q w :=
    Q.expect_const_mul _ _
  have hs : Q.expect (fun i => score d w i ^ 2) = weight d m ^ 2 * unseen Q w := by
    rw [unseen,← expect_const_mul]
    apply expect_congr
    intro i
    rw [score,mul_pow]
    rcases indicator w i with h|h <;> simp [h]
  rw [hs,hm] at he
  unfold empirical
  rw [centered_second,expect_sampleAverage _ _ hn,hm]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at he
  rw [he]
  ring

end Rati.Learning.SampleConversion.BinarySource.Calibration
