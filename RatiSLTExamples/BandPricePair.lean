/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandDecision

/-!
# A hard pair centered at a specified price

Match the last observation and rescale both rewards so they fall on
opposite sides of t. Their separation is proportional to the smaller
of price-dependent ambiguity and the extrapolation error. The data
laws have overlap at least one half.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Set

variable {n : ℕ} {a b d t c : ℝ}

private theorem scaled_distance (b c : ℝ) (n : ℕ) (hd : 0 ≤ d) :
    strength (predictor n (c * (shift b d n).1, b - d) - predictor n (c,b)) ≤
      spread b n * (c * d) ^ 2 := by
  refine le_trans (b := strength (predictor n (shift b d n) - predictor n (1,b)) * c ^ 2)
    (le_of_eq ?_) ?_
  · rw [strength, strength, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, predictor, shift]
    ring
  · refine (mul_le_mul_of_nonneg_right (predictor_distance b n hd) (sq_nonneg c)).trans_eq ?_
    ring

private theorem center {q : ℝ} (ht : t ∈ Icc 0 (1 / 2)) (hq : q ∈ Icc 0 1) :
    ∃ c ∈ Icc t (2 * t), c + c * q = 2 * t := by
  have hp : 0 < 1 + q := by linarith [hq.1]
  refine ⟨2 * t / (1+q), ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hq.2 ht.1]
  · linarith only [mul_nonneg ht.1 hq.1]
  · linarith only [div_mul_cancel₀ (2 * t) hp.ne']

namespace Valid

variable (h : Valid b n)
include h

private theorem price_step (hab : a ≤ b) (ht : 0 < t) :
    ∃ d ∈ Icc 0 (b-a), Real.log n * d ≤ 1 ∧
      64 * t * (Real.log n * d) = penalty a b t n := by
  have hp := h.lp
  have he := h.penalty_nonneg hab ht.le
  have hl : penalty a b t n ≤ t * uncertainty a b n :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le)
  have hu : penalty a b t n ≤ t := (min_le_left _ _).trans
    (mul_le_of_le_one_right ht.le (min_le_left _ _))
  let d := penalty a b t n / (64 * t * Real.log n)
  have hd : 0 ≤ d := by unfold d; positivity
  have hh : 64 * t * (Real.log n * d) = penalty a b t n := by
    unfold d
    field_simp
  refine ⟨d, ⟨hd, ?_⟩, ?_, hh⟩
  · unfold uncertainty at hl
    apply (mul_le_mul_iff_right₀ (mul_pos ht hp)).mp
    linarith only [hh, he, hl]
  · apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [hh, he, hu]

private theorem scaled_small (ht : 0 < t) (hc : c ∈ Icc t (2 * t))
    (hd : 0 ≤ d) (he : 64 * t * (Real.log n * d) = penalty a b t n) :
    strength (predictor n (c * (shift b d n).1, b - d) - predictor n (c,b)) ≤ 1 := by
  have hi := h.ip
  have hw := h.wp
  have hh := h.hp
  have hu : c * d ≤ 1 / (32 * width b n * Real.sqrt (info b n)) := by
    have hx : 64 * t * (Real.log n * d) ≤ load b n * noise b n :=
      he.trans_le (min_le_right _ _)
    have hy : 32 * (c*d) * width b n ≤ noise b n := by
      apply (mul_le_mul_iff_right₀ hh).mp
      rw [← h.product] at hx
      linarith only [hx, mul_le_mul_of_nonneg_right hc.2
        (mul_nonneg hd (mul_pos hw hh).le)]
    rw [noise, le_div_iff₀ (Real.sqrt_pos.2 hi)] at hy
    rw [le_div_iff₀ (by positivity)]
    linarith only [hy]
  have hp := mul_nonneg (ht.le.trans hc.1) hd
  refine (scaled_distance _ _ _ hd).trans ((mul_le_mul h.spread_bound
    (pow_le_pow_left₀ hp hu 2) (sq_nonneg _) (by positivity)).trans ?_)
  rw [div_pow, mul_pow (32 * _), Real.sq_sqrt hi.le]
  field_simp
  norm_num

theorem price_pair (hab : a ≤ b) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    ∃ w ∈ band a b, ∃ v ∈ band a b,
      t + penalty a b t n / 256 ≤ w.1 ∧ v.1 ≤ t - penalty a b t n / 256 ∧
      0 ≤ v.1 ∧ strength (predictor n v - predictor n w) ≤ 1 := by
  obtain ⟨d, hd, hu, he⟩ := h.price_step hab ht
  let q := (shift b d n).1
  have hp := mul_nonneg h.lp.le hd.1
  have hq : q ∈ Icc 0 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)⟩
  obtain ⟨c, hc, hc'⟩ := center ⟨ht.le, ht'⟩ hq
  have hx := ht.le.trans hc.1
  have hy := mul_nonneg hx hq.1
  have hg : penalty a b t n / 128 ≤ c - c * q := by
    have hm : Real.log n * d / 2 ≤ 1 - q := exp_loss hp hu
    linarith only [he, mul_le_mul hc.1 hm (by positivity) hx]
  refine ⟨(c,b), ⟨⟨by dsimp; linarith, by dsimp; linarith [hc.2]⟩, hab, le_rfl⟩,
    (c*q, b-d), ⟨⟨by dsimp; linarith, ?_⟩, by dsimp; linarith [hd.2],
      sub_le_self _ hd.1⟩, by dsimp; linarith only [hg, hc'], by dsimp; linarith only [hg, hc'],
    hy, h.scaled_small ht hc hd.1 he⟩
  exact (mul_le_of_le_one_right hx hq.2).trans (by linarith [hc.2])

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
