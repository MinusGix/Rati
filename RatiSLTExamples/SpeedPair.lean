/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandMinimax

/-!
# How accurately can one learn the speed at weak signals?

A fast, larger signal and a slow, smaller signal can coincide at age n.
Optimize the size of this shift under a lower bound δ on the absolute
signal. The resulting modulus is logarithmic in the inverse signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Set

def visible (δ a b : ℝ) := band a b ∩ {w | δ ≤ |w.1|}

def speedNoise (δ b : ℝ) (n : ℕ) := load b n / (δ * Real.sqrt (info b n))

def resolution (δ a b : ℝ) (n : ℕ) :=
  min (b - a) (Real.log (1 + speedNoise δ b n) / Real.log n)

variable {n : ℕ} {δ a b d : ℝ}

theorem scaled_distance (x b : ℝ) (n : ℕ) (hd : 0 ≤ d) :
    strength (predictor n (x * Real.exp (-(Real.log n * d)), b - d) -
      predictor n (x,b)) ≤ spread b n * (x * d) ^ 2 := by
  have he : strength (predictor n (x * Real.exp (-(Real.log n * d)), b - d) -
      predictor n (x,b)) = x ^ 2 * strength (predictor n (shift b d n) - predictor n (1,b)) := by
    rw [strength, strength, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, shift, predictor]
    ring
  rw [he, mul_pow, mul_left_comm (spread _ _)]
  exact mul_le_mul_of_nonneg_left (predictor_distance b n hd) (sq_nonneg x)

theorem small_shift {t Q : ℝ} (hq : 0 ≤ Q) (ht : 0 ≤ t)
    (hu : 64 * t ≤ Real.log (1 + Q)) :
    Real.exp t - 1 ≤ Q / 32 ∧ Real.exp t * t ≤ Q / 32 := by
  have hp := Real.exp_pos t
  have he := one_add_mul_le_pow
    (show -2 ≤ Real.exp (2 * t) - 1 by linarith [Real.exp_pos (2 * t)]) 32
  rw [add_sub_cancel, ← Real.exp_nat_mul] at he
  norm_num only [Nat.cast_ofNat] at he
  have hb : Real.exp (32 * (2 * t)) ≤ 1 + Q :=
    (Real.exp_le_exp.mpr (by linarith only [hu] : 32 * (2 * t) ≤ Real.log (1 + Q))).trans_eq
      (Real.exp_log (by positivity))
  have hc : Real.exp (2 * t) - 1 ≤ Q / 32 := by linarith only [he, hb]
  refine ⟨le_trans (sub_le_sub_right (Real.exp_le_exp.mpr
    (by linarith only [ht] : t ≤ 2 * t)) _) hc, le_trans ?_ hc⟩
  rw [two_mul, Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hp.le,
    Real.one_le_exp_iff.mpr ht]

namespace Valid

variable (h : Valid b n)
include h

theorem speedNoise_pos (hδ : 0 < δ) : 0 < speedNoise δ b n :=
  div_pos h.hp (mul_pos hδ (Real.sqrt_pos.mpr h.ip))

theorem resolution_nonneg (hab : a ≤ b) (hδ : 0 < δ) : 0 ≤ resolution δ a b n :=
  le_min (sub_nonneg.mpr hab) (div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_right (h.speedNoise_pos hδ).le)) h.lp.le)

theorem speed_pair (hab : a ≤ b) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ∃ w ∈ visible δ a b, ∃ v ∈ visible δ a b,
      w.2 - v.2 = resolution δ a b n / 64 ∧
      tvDist (law (predictor n w)) (law (predictor n v)) ≤ 1 / 2 := by
  let d := resolution δ a b n / 64
  let t := Real.log n * d
  have hi := h.ip
  have hw := h.wp
  have hp := h.hp
  have hr := h.resolution_nonneg hab hδ
  have hn : 0 ≤ d := by unfold d; positivity
  have hm : d ≤ b - a := by
    have hf : resolution δ a b n ≤ b - a := min_le_left _ _
    unfold d
    linarith only [hr, hf]
  have ht : 0 ≤ t := mul_nonneg h.lp.le hn
  have hu : 64 * t ≤ Real.log (1 + speedNoise δ b n) := by
    have hf : resolution δ a b n ≤ Real.log (1 + speedNoise δ b n) / Real.log n :=
      min_le_right _ _
    unfold t d
    linarith only [(le_div_iff₀ h.lp).mp hf]
  obtain ⟨he, hs⟩ := small_shift (h.speedNoise_pos hδ).le ht hu
  let x := δ * Real.exp t
  have hx : δ ≤ x := le_mul_of_one_le_right hδ.le (Real.one_le_exp_iff.mpr ht)
  have hx' : x ≤ 1 := by
    have hh : δ * speedNoise δ b n ≤ 5 := by
      rw [speedNoise, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h.load_small hδ.le]
    unfold x
    linarith only [mul_le_mul_of_nonneg_left he hδ.le, hh, hd]
  have hx₀ : x * Real.exp (-(Real.log n * d)) = δ := by
    change δ * Real.exp t * Real.exp (-t) = δ
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  refine ⟨(x,b), ⟨⟨⟨by dsimp; linarith, hx'⟩, hab, le_rfl⟩, hx.trans (le_abs_self _)⟩,
    (δ,b - d), ⟨⟨⟨by dsimp; linarith, by dsimp; linarith⟩, by dsimp; linarith only [hm],
      sub_le_self _ hn⟩, le_abs_self δ⟩,
    by dsimp; rw [sub_sub_cancel], distance_tv ?_⟩
  have hb : x * d ≤ 1 / (32 * width b n * Real.sqrt (info b n)) := by
    rw [le_div_iff₀ (by positivity)]
    unfold speedNoise at hs
    field_simp at hs
    have hz : t = width b n * load b n * d := by rw [h.product]
    rw [hz] at hs
    apply (mul_le_mul_iff_right₀ hp).mp
    unfold x
    rw [hz]
    linarith only [hs]
  have he' := scaled_distance x b n hn
  rw [hx₀] at he'
  refine he'.trans ((mul_le_mul h.spread_bound (pow_le_pow_left₀
    (mul_nonneg (hδ.le.trans hx) hn) hb 2) (sq_nonneg _) (by positivity)).trans ?_)
  rw [div_pow, mul_pow (32 * _), Real.sq_sqrt hi.le]
  field_simp
  norm_num

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
