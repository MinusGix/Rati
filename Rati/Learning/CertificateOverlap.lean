/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateCorrection
import Rati.Learning.CertificateOracle
import Rati.Learning.CertificatePlateau

/-!
# Matching the known positive law with a corrected estimate

The correction gives a second sufficient condition for attaining
the exact negative-sample risk on a two-label instrument. It can
hold where the discounted fraction alone ceases to suffice.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
open Set Real Filter Topology ProbDist CountSimulation

variable {m n : ℕ} {b d : ℝ}

theorem flip_count (v : Word n) : count (flipWord v) = n - count v := by
  have he (i) : hit (!v i) = 1-hit (v i) := by cases v i <;> simp [hit]
  simp [count,flipWord,he,Finset.sum_sub_distrib]

theorem count_pos {v : Word n} (h : v ≠ fixed false n) : 1 ≤ count v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : v i = true := Bool.eq_true_of_not_eq_false hi
  rw [count_eq,Nat.one_le_cast,ones]
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩⟩

theorem squares (hn : 0 < n)
    (h : b ^ 2 ≤ 2 * ((1 - 2 * b) / n) ^ 2 * (n - 1)) (v : Word n) :
    corrected b v ^ 2 + corrected b (flipWord v) ^ 2 ≤ (1 - b) ^ 2 := by
  let u := flipWord v
  have h₀ : ((1-2*b)/n)*(n:ℝ) = 1-2*b := div_mul_cancel₀ _ (by positivity)
  have h₁ : linear b u = 1-linear b v := by
    unfold u linear
    rw [flip_count,mul_sub,h₀]
    ring
  have h₂ : linear b (fixed false n) = b := by simp [linear,count,hit,fixed]
  change corrected b v ^ 2 + corrected b u ^ 2 ≤ _
  by_cases hv : v = fixed false n
  · rw [corrected,ite_eq_left hv]
    have he : u = fixed true n := by unfold u; rw [hv]; rfl
    rw [corrected,ite_eq_right (show u ≠ fixed false n from he.symm ▸ separate hn),h₁,hv,h₂]
    simp
  rw [corrected,ite_eq_right hv]
  by_cases hu : u = fixed false n
  · rw [corrected,ite_eq_left hu]
    have he : linear b v = 1-b := by linarith only [h₁,congrArg (linear b) hu,h₂]
    simp [he]
  rw [corrected,ite_eq_right hu,h₁]
  have ht := count_pos hv
  have hx : 1 ≤ n-count v := (count_pos hu).trans_eq (flip_count v)
  have hp : (n:ℝ)-1 ≤ count v*(n-count v) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx)]
  have hz := mul_le_mul_of_nonneg_left hp (sq_nonneg ((1-2*b)/(n:ℝ)))
  unfold linear
  linarith only [hz,h,congrArg (fun r : ℝ => r*((1-2*b)/n)*count v) h₀]

theorem corrected_upper {K : Channel Bool Bool ℝ} (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hm : 0 < m) (hn : 0 < n) (h : Floor (K false) d)
    (hb : b ∈ Ioc (0 : ℝ) 1) (he : (1 - d) ^ m * (1 - b) ^ 2 ≤ b ^ 2)
    (hs : 4 * (1 - b / 2) ^ n ≤ n * slack b n)
    (hc : b ^ 2 ≤ 2 * ((1 - 2 * b) / n) ^ 2 * (n - 1)) :
    sampleLoss K (use (corrected b) (m:=m) (n:=n)) ≤ b ^ 2 := by
  refine bound hm h (fun Q => small_error Q hn hb.1 hs hb.2) fun p hp v => ?_
  have h₁ := pow_le_pow_left₀ (hd.1.le.trans hp.1) hp.2 m
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 1-p by linarith only [hd.1,hp.2])
    (sub_le_sub_left hp.1 1) m
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (squares hn hc v)
    (pow_nonneg (by linarith only [hd.2]) m)).trans he

end Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
