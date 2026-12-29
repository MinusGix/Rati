/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateMinimax

/-!
# Calibrating from labeled data on both inputs

Average the same discounted indicator over n independent
positive examples. This costs at most a quarter divided by n,
in addition to the exact cost for the negative examples.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {Y : Type*} [Fintype Y] {d : ℝ} {m n : ℕ}

def empirical (d : ℝ) (w : Fin m → Y) (v : Fin n → Y) :=
  sampleAverage (score d w) v

def sampleLoss (K : Channel Bool Y ℝ) (f : (Fin m → Y) → (Fin n → Y) → ℝ) :=
  ((K false).iid m).expect fun w =>
    ((K true).iid n).expect fun v => (f w v-certified K true)^2

theorem score_variance (Q : ProbDist Y ℝ) (d : ℝ) (w : Fin m → Y) :
    Q.expect (fun i => score d w i ^ 2) - (Q.expect (score d w))^2 ≤ weight d m ^ 2 / 4 := by
  have he : Q.expect (fun i => score d w i ^ 2) = weight d m * Q.expect (score d w) := by
    rw [← expect_const_mul]
    apply expect_congr
    intro i
    rcases indicator w i with h|h <;> simp [score,h,sq]
  rw [he]
  linarith only [sq_nonneg (weight d m / 2 - Q.expect (score d w))]

theorem sample_upper (K : Channel Bool Y ℝ) (hd : d ≤ 1) (h : Floor (K false) d)
    (m : ℕ) (hn : 0 < n) :
    sampleLoss K (empirical d (m:=m) (n:=n)) ≤ risk d m + weight d m ^ 2 / (4*n) := by
  refine le_trans ?_ (add_le_add_left (upper K hd h m) _)
  let P := (K false).iid m
  let Q := K true
  rw [← P.expect_const (weight d m ^ 2 / (4*n)),← expect_add]
  apply expect_mono
  intro w
  have he := Q.variance_sampleAverage (score d w) hn
  rw [centered_second,expect_sampleAverage _ _ hn,sub_self] at he
  have hb := div_le_div_of_nonneg_right (score_variance Q d w) (Nat.cast_nonneg (α:=ℝ) n)
  unfold empirical estimate
  rw [centered_second,expect_sampleAverage _ _ hn,← div_div]
  change (Q.iid n).expect (fun v => sampleAverage (score d w) v ^ 2) -
    (Q.expect (score d w))^2 + _ ≤ _
  linarith only [he,hb]

theorem sample_lower [Nontrivial Y] (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (f : (Fin m → Y) → (Fin n → Y) → ℝ) :
    ∃ K, Floor (K false) d ∧ risk d m ≤ sampleLoss K f := by
  obtain ⟨K,h,hk⟩ := lower hd (fun (Q : ProbDist Y ℝ) w => (Q.iid n).expect (f w))
  refine ⟨K,h,hk.trans ?_⟩
  apply expect_mono
  intro w
  have hm := average_bound ((K true).iid n) (f w) (fun _ => certified K true)
  rwa [expect_const] at hm

end Rati.Learning.SampleConversion.BinarySource.Calibration
