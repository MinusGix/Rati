/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FasterStrip

/-!
# Predictor distance on the faster strip
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open BinaryEvidence Set

variable {U : Type*} {f : U → ℝ} {x b α : ℝ} {n : ℕ}

theorem decay_sq_mono (ha : b ≤ α) (i : Fin n) :
    cumulative (decay α) n i ^ 2 ≤ cumulative (decay b) n i ^ 2 := by
  rw [cumulative,cumulative,decay_sq,decay_sq]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos i.val)
    (by linarith only [ha])

theorem spread_antitone (n : ℕ) (ha : b ≤ α) : spread α n ≤ spread b n :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (decay_sq_mono ha i) (sq_nonneg _)

theorem strength_antitone (n : ℕ) (ha : b ≤ α) :
    endpointStrength α n ≤ endpointStrength b n :=
  Finset.sum_le_sum (s := Finset.univ) fun i _ => decay_sq_mono (n := n) ha i

namespace Valid

variable (h : Valid b n)
include h

theorem faster_center_distance (hα : α ∈ fasterSlice b n)
    (hc : |center x b n α| ≤ 1) :
    strength (predictor n (center x b n α,α) - predictor n (x,b)) ≤ 1440 := by
  obtain ⟨hl,hu⟩ := faster_gap hα
  have hd := h.speed_pos.le.trans hl
  have he := scaled_distance (center x b n α) α n hd
  have hid : center x b n α * Real.exp (-(Real.log n * (α-b))) = x := by
    rw [center,mul_assoc,← Real.exp_add,show -(Real.log n * (b-α)) +
      -(Real.log n * (α-b)) = 0 by ring,Real.exp_zero,mul_one]
  rw [sub_sub_cancel,hid] at he
  have hg : |center x b n α * (α-b)| ≤ 2 * speedWidth b n := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_of_le_one_left hd hc).trans hu
  refine le_trans (le_of_eq ?_) (he.trans ((mul_le_mul
    ((spread_antitone n (sub_nonneg.mp hd)).trans h.spread_bound)
    (sq_le_sq.mpr (hg.trans (le_abs_self _))) (sq_nonneg _)
    (by have := h.ip; positivity)).trans_eq ?_))
  · exact Finset.sum_congr rfl fun i _ => sub_sq_comm _ _
  rw [speedWidth, mul_pow, div_pow, h.noise_sq]
  have := h.wp
  have := h.ip
  field_simp
  ring

theorem faster_distance (hx : |x| ≤ 1) {w : U × ℝ}
    (hw : w ∈ fasterStrip f x b n) (hc : |center x b n w.2| ≤ 1) :
    distanceSq (path x b) (curve f) n w ≤ 2 * 10 + 2 * 1440 := by
  refine (add_distance (predictor n (f w.1,w.2)) (predictor n (center x b n w.2,w.2))
    (predictor n (x,b))).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (mul_le_mul_of_nonneg_left (h.faster_center_distance hw.1 hc) (by norm_num)))
  rw [same_speed_distance]
  have ha := sub_nonneg.mp (h.speed_pos.le.trans (faster_gap hw.1).1)
  refine (mul_le_mul ((strength_antitone n ha).trans h.info_upper)
    (sq_le_sq.mpr ((hw.2.trans (h.thickness_small hx)).trans (le_abs_self _)))
    (sq_nonneg _) (by have := h.ip; positivity)).trans_eq ?_
  rw [h.noise_sq]
  have := h.ip
  field_simp

end Valid
end Rati.SLT.DiscountProbe.Ages.SpeedBand
