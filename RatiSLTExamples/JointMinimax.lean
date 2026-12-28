/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedMinimax

/-!
# Learning the critical speed from the original integer summaries

Over the full critical band, any fixed lower bound on the absolute
signal yields a sharp inverse cubic log rate for squared speed error.
If the signal may vanish, the exact minimax risk is that of guessing
the midpoint without seeing the record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Set

variable {δ a b : ℝ} {n : ℕ} {w : ℝ × ℝ}

theorem zero_minimax (n : ℕ) (hab : a ≤ b) :
    (∀ est, ∃ w ∈ band a b, (b - a) ^ 2 / 4 ≤ speedMse n est w) ∧
    (∀ w ∈ band a b, speedMse n (fun _ => (a + b) / 2) w ≤ (b - a) ^ 2 / 4) := by
  constructor
  · intro est
    have he : experiment n (0,b) = experiment n (0,a) := by
      unfold experiment
      congr 1
      ext i
      simp [predictor]
    have ht : (b - a) ^ 2 / 4 ≤
        max (speedMse n est (0,b)) (speedMse n est (0,a)) := by
      refine le_trans ?_ (two_point_square_loss (experiment n (0,b))
        (experiment n (0,a)) b a est)
      rw [he, tvDist_self, sub_zero, mul_one]
    exact (le_max_iff.mp ht).elim (fun hs => ⟨(0,b), ⟨by norm_num, hab, le_rfl⟩, hs⟩)
      (fun hs => ⟨(0,a), ⟨by norm_num, le_rfl, hab⟩, hs⟩)
  · intro w hw
    rw [speedMse, ProbDist.expect_const]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2.1) (sub_nonneg.mpr hw.2.2)]

private theorem half_log {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    r / 2 ≤ Real.log (1 + r) := by
  have hp : 0 < 1 + r := by positivity
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hx
  have ht : (1 + r)⁻¹ ≤ 1 - r / 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith

variable (h : Valid (1 / 2) n)
include h

theorem Valid.logSize_ge : Real.log n ≤ logSize n :=
  Real.log_le_log h.np (by norm_cast; omega)

theorem Valid.critical_lower (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    1 / (4 * logSize n ^ 3) ≤ resolution δ 0 (1 / 2) n ^ 2 := by
  have hl := h.logSize_ge
  have hh := h.large
  have hp : 0 < logSize n := by linarith
  have hg : 1 ≤ Real.sqrt (logSize n) := Real.one_le_sqrt.mpr (by linarith)
  have hi := h.ip
  have he : info (1 / 2) n ≤ logSize n := by
    norm_num [info, width, load]
    linarith
  have hq : 1 / Real.sqrt (logSize n) ≤ speedNoise δ (1 / 2) n := by
    rw [speedNoise, div_le_div_iff₀ (by positivity) (by positivity)]
    exact (one_mul _).le.trans (mul_le_mul (by linarith [h.four]) (Real.sqrt_le_sqrt he)
      (by positivity) h.hp.le)
  have ht := (half_log (by positivity : 0 ≤ 1 / Real.sqrt (logSize n))
    (one_div_le_one_div_of_le zero_lt_one hg |>.trans (one_div_one.le))).trans
    (Real.log_le_log (by positivity) (add_le_add_right hq 1))
  have hr : 1 / Real.sqrt (logSize n) / 2 / logSize n ≤ resolution δ 0 (1 / 2) n := by
    refine le_min ?_ (div_le_div₀
      ((by positivity : 0 ≤ 1 / Real.sqrt (logSize n) / 2).trans ht) ht h.lp hl)
    rw [sub_zero, div_le_iff₀ hp]
    linarith only [one_div_le_one_div_of_le zero_lt_one hg, hl, hh]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hr 2)
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt hp.le]
  field_simp
  norm_num

theorem critical_speed (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    (∀ est, ∃ w ∈ visible δ 0 (1 / 2),
      1 / (131072 * logSize n ^ 3) ≤ speedMse n est w) ∧
    (∃ dec : Code n → ℝ, ∀ w ∈ visible δ 0 (1 / 2),
      speedMse n (dec ∘ pack n) w ≤ jointConst / (δ ^ 2 * logSize n ^ 3)) := by
  have hl : 4 ≤ logSize n := by linarith [h.logSize_ge, h.large]
  have hp : 0 < logSize n := by linarith
  constructor
  · intro est
    obtain ⟨w, hw, he⟩ := h.speed_lower (by norm_num : (0 : ℝ) ≤ 1 / 2) hδ hd est
    refine ⟨w, hw, le_trans ?_ he⟩
    convert div_le_div_of_nonneg_right (h.critical_lower hδ hd)
      (by norm_num : (0 : ℝ) ≤ 32768) using 1
    ring
  let S := visible δ 0 (1 / 2)
  have hc : IsCompact S := visible_compact _ _ _
  have hn : S.Nonempty := visible_nonempty (by norm_num) (by linarith)
  let D := fitOn hc hn n
  refine ⟨fun m => (D m).2, fun w hw => ?_⟩
  have he := fitOn_risk hc hn (fun _ hz => hz.1) h.one hl hw
  have hv (y : Fin n → Bool) : (logSize n * δ) ^ 2 * ((D (pack n y)).2 - w.2) ^ 2 ≤
      jointGap n w (D (pack n y)) ^ 2 := by
    have hm := fitOn_mem hc hn (pack n y)
    rw [← sq_abs ((D _).2 - w.2), ← mul_pow, mul_assoc]
    refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_min hw.2 hm.2) (abs_nonneg _)) hp.le).trans
        (le_max_right _ _)) 2
  have ht := (experiment n w).expect_mono hv
  rw [ProbDist.expect_const_mul] at ht
  refine le_trans ((le_div_iff₀' (by positivity)).mpr (ht.trans he)) ?_
  field_simp
  norm_num

end Rati.SLT.DiscountProbe.Ages.SpeedBand
