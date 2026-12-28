/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignStopping
import RatiSLTExamples.BandEstimator

/-!
# Approximation by a finite mesh of alternative speeds
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open BinaryEvidence Waiting SpeedBand Filter Set

variable {b c x δ : ℝ} {n m : ℕ}

theorem path_info (x b : ℝ) (n : ℕ) :
    Waiting.info (path x b) n = x ^ 2 * endpointStrength b n := by
  simp only [Waiting.info, path, mul_pow, ← Finset.sum_mul, endpointStrength, strength_cumulative]
  rw [mul_comm]

theorem endpoint_size (hb : 0 ≤ b) (n : ℕ) : endpointStrength b n ≤ n := by
  have he : endpointStrength 0 n = n := by
    simp [endpointStrength, strength, cumulative, decay]
  exact (endpoint_anti hb).trans_eq he

theorem log_le_endpoint (hb : b ≤ 1 / 2) (n : ℕ) : logSize n ≤ endpointStrength b n := by
  refine le_trans ?_ (endpoint_anti hb)
  rw [endpointStrength, strength_critical_cumulative]
  exact log_add_one_le_harmonic _

theorem mesh_exists (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (m : ℕ) :
    ∃ k : Fin (grid m + 1), b ≤ rate m k ∧ rate m k - b ≤ 1 / (m + 1 : ℝ) ^ 5 := by
  have hg : 0 < (grid m : ℝ) := by unfold grid; positivity
  have hm : ⌈b * grid m⌉₊ ≤ grid m :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left hg.le (by linarith))
  refine ⟨⟨_,Nat.lt_succ_of_le hm⟩, (le_div_iff₀ hg).mpr (Nat.le_ceil _), ?_⟩
  have he : (grid m : ℝ) = (m+1 : ℝ) ^ 5 := by simp [grid]
  rw [← he, sub_le_iff_le_add, rate, div_le_iff₀ hg, add_mul, div_mul_cancel₀ _ hg.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hb hg.le)).le.trans_eq (add_comm _ _)

theorem mesh_error (hbc : b ≤ c) (hgap : c - b ≤ 1 / (m + 1 : ℝ) ^ 5)
    (hn : 1 ≤ n) (hl : logSize n ≤ (m + 1 : ℝ) ^ 4) :
    Waiting.info (path x b - path x c) n ≤
      x ^ 2 * endpointStrength b n / (m + 1 : ℝ) ^ 2 := by
  have hs : uncertainty b c n ≤ 1 / (m + 1 : ℝ) := by
    have ht : Real.log n ≤ logSize n :=
      Real.log_le_log (by exact_mod_cast hn) (by norm_cast; omega)
    refine (mul_le_mul hgap (ht.trans hl)
      (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)).trans_eq ?_
    field_simp
  rw [← path_info, info_eq, info_eq, strength, strength, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw : ((1,c) : ℝ × ℝ) ∈ band b c := ⟨by norm_num, hbc, le_rfl⟩
  have he := relative_gap hw i
  change |decay c (i.val+1) * 1 - decay b (i.val+1) * 1| ≤ _ at he
  simp only [mul_one, abs_sub_comm (decay c _), cumulative] at he
  have hh : |(path x b - path x c) i| ≤ |path x b i| / (m + 1 : ℝ) := by
    rw [Pi.sub_apply, path, path, ← sub_mul, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (he.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _))) (abs_nonneg _)).trans_eq
        (by ring)
  simpa only [div_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem scale_candidate (hx : x ≠ 0) (m : ℕ) (k : Fin (grid m + 1)) :
    candidate (positive x) m k =
      (1 / (|x| * (m + 1 : ℝ))) • path x (rate m k) := by
  have he : sign (positive x) = x / |x| := by
    rcases hx.lt_or_gt with h|h
    · simp [positive,sign,h.not_gt,abs_of_neg h,h.ne]
    simp [positive,sign,h,abs_of_pos h,h.ne']
  funext i
  rw [candidate, he, Pi.smul_apply, smul_eq_mul, path, path]
  rw [div_mul_eq_div_div]
  ring

end Rati.SLT.DiscountProbe.Ages.SignTest
