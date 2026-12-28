/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignGrid

/-!
# Trading grid precision against the evidence threshold

At cumulative strength B, use the test indexed by the integer part
of √(B / (1 + log B / 2)). The learner itself uses no knowledge of B.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open BinaryEvidence Waiting SpeedBand

def penalty (B : ℝ) := 1 + Real.log B / 2

def overhead (B : ℝ) := Real.sqrt (B * penalty B)

variable {B δ : ℝ} {m n : ℕ}

theorem penalty_one (hB : 1 ≤ B) : 1 ≤ penalty B :=
  le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hB) (by norm_num))

theorem penalty_sqrt (hB : 1 ≤ B) : penalty B ≤ Real.sqrt B := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rwa [Real.log_sqrt hp.le, le_sub_iff_add_le, add_comm] at he

theorem scale_exists (hB : 1 ≤ B) (hn : B ≤ (n : ℝ)) :
    ∃ m : ℕ, m ≤ n ∧ B ≤ (m + 1 : ℝ) ^ 4 ∧
      B / (m + 1 : ℝ) ≤ overhead B ∧
      (m + 1 : ℝ) * penalty B ≤ 2 * overhead B ∧
      Real.log (m + 1 : ℝ) ≤ penalty B := by
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hu := penalty_one hB
  have hup := zero_lt_one.trans_le hu
  let t := Real.sqrt (B / penalty B)
  have hs : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩
  have ht : 1 ≤ t := Real.le_sqrt_of_sq_le (by
    rw [one_pow, le_div_iff₀ hup, one_mul]
    exact (penalty_sqrt hB).trans hs)
  have htp : 0 < t := zero_lt_one.trans_le ht
  have hts : t ≤ Real.sqrt B := Real.sqrt_le_sqrt (div_le_self hp.le hu)
  have he : t ^ 2 * penalty B = B := by
    unfold t
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hup.ne']
  have ho : overhead B = t * penalty B := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [mul_pow]
    linarith only [congrArg (· * penalty B) he]
  let m := ⌊t⌋₊
  have hm : (m : ℝ) ≤ t := Nat.floor_le htp.le
  have hl : t ≤ m + (1 : ℝ) := (Nat.lt_floor_add_one t).le
  have hh : (m + 1 : ℝ) ≤ 2*t := by linarith
  refine ⟨m, by exact_mod_cast hm.trans ((hts.trans hs).trans hn), ?_, ?_, ?_, ?_⟩
  · have hb : Real.sqrt B ≤ t^2 := by
      rw [show t ^ 2 = B / penalty B from Real.sq_sqrt (by positivity), le_div_iff₀ hup]
      exact (mul_le_mul_of_nonneg_left (penalty_sqrt hB) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hp.le)
    have hb' := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb.trans
      (pow_le_pow_left₀ htp.le hl 2)) 2
    rwa [Real.sq_sqrt hp.le, ← pow_mul, show 2 * 2 = 4 by rfl] at hb'
  · rw [div_le_iff₀ (by positivity : 0 < (m + 1 : ℝ)),ho]
    exact le_trans (le_of_eq (by linarith only [he] : B = t * penalty B * t))
      (mul_le_mul_of_nonneg_left hl (by positivity))
  · rw [ho, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh hup.le
  · refine (Real.log_le_log (by positivity)
      (hh.trans (mul_le_mul_of_nonneg_left hts (by norm_num)))).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hp.le]
    unfold penalty
    exact add_le_add_left (show Real.log 2 ≤ 1 by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]) _

theorem penalty_budget (hδ : 0 < δ) (hB : 1 ≤ B) (hm : Real.log (m + 1 : ℝ) ≤ penalty B) :
    -Real.log (budget δ m) ≤ (9 + |Real.log δ|) * penalty B := by
  let s := (m + 1 : ℝ)
  have hs : 1 ≤ s := by unfold s; simp
  have hp := zero_lt_one.trans_le hs
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht : Real.log (m + 2 : ℝ) ≤ Real.log 2 + Real.log s := by
    rw [← Real.log_mul (by norm_num) hp.ne']
    exact Real.log_le_log (by positivity) (by unfold s; linarith)
  have hg : Real.log (grid m + 1 : ℝ) ≤ Real.log 2 + 5 * Real.log s := by
    rw [show 5 * Real.log s = Real.log (s ^ 5) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by positivity)]
    have he : (grid m : ℝ) = s ^ 5 := by simp [grid,s]
    exact Real.log_le_log (by positivity) (by rw [he]; linarith only [one_le_pow₀ hs (n := 5)])
  rw [budget, Real.log_div (reserve_pos hδ m).ne' (by positivity), reserve,
    Real.log_div hδ.ne' (by positivity), Real.log_mul (by positivity) (by positivity)]
  have hu := penalty_one hB
  change Real.log s ≤ penalty B at hm
  change -(Real.log δ - (Real.log s + Real.log (m + 2 : ℝ)) - Real.log (grid m + 1 : ℝ)) ≤ _
  linarith only [hl,ht,hg,hu,hm,neg_le_abs (Real.log δ),le_mul_of_one_le_right
    (abs_nonneg (Real.log δ)) hu]

end Rati.SLT.DiscountProbe.Ages.SignTest
