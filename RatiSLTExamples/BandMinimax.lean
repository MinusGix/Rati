/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandPair

/-!
# Uniform minimax squared error with interval knowledge of the speed

The cost of not knowing the speed is the smaller of two quantities,
the squared uncertainty on the log-age scale and the error from
extrapolating two noisy counts. Add the usual inverse information.
The same finite bounds cover a single speed and intervals shrinking
to either endpoint. Constants are independent of both endpoints.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Set

variable {n : ℕ} {a b : ℝ}

theorem distance_tv {w v : ℝ × ℝ}
    (hd : strength (predictor n v - predictor n w) ≤ 1) :
    tvDist (law (predictor n w)) (law (predictor n v)) ≤ 1 / 2 := by
  have hp := pinsker_ineq (law (predictor n w)) (law (predictor n v))
    (fun _ _ => (law_pos _ _).ne')
  nlinarith only [hp, kl_global (predictor n w) (predictor n v), hd]

namespace Valid

variable (h : Valid b n)
include h

theorem info_one : 1 ≤ info b n :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast h.one) h.gap)
    (by linarith [h.two])

theorem same_speed {x y : ℝ} (hs : (x - y) ^ 2 ≤ 1 / info b n / 16) :
    strength (predictor n (y,b) - predictor n (x,b)) ≤ 1 := by
  have he : strength (predictor n (y,b) - predictor n (x,b)) =
      endpointStrength b n * (x - y) ^ 2 := by
    rw [endpointStrength, strength, strength, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, predictor, cumulative]
    ring
  have hp := h.ip
  rw [he]
  refine (mul_le_mul h.info_upper hs (sq_nonneg _) (by positivity)).trans ?_
  field_simp
  norm_num

theorem noise_pair (hab : a ≤ b) :
    ∃ w ∈ band a b, ∃ v ∈ band a b,
      1 / info b n / 16 ≤ (w.1 - v.1) ^ 2 ∧
      strength (predictor n v - predictor n w) ≤ 1 := by
  let u := 1 / (4 * Real.sqrt (info b n))
  have hp := h.ip
  have hu : 0 ≤ u := by unfold u; positivity
  have ht : u ≤ 1 := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.one_le_sqrt.mpr h.info_one]
  have hs : u ^ 2 = 1 / info b n / 16 := by
    unfold u
    rw [div_pow, mul_pow, Real.sq_sqrt hp.le]
    field_simp
    ring
  refine ⟨(1,b), ⟨by norm_num, hab, le_rfl⟩, (1-u,b),
    ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, hab, le_rfl⟩, ?_, ?_⟩
  · simp only [sub_sub_cancel, hs, le_refl]
  exact h.same_speed (by simp [hs])

/-- The hard pair is chosen before the decision rule. -/
theorem hard_pair (hab : a ≤ b) :
    ∃ w ∈ band a b, ∃ v ∈ band a b,
      rate a b n / 8192 ≤ (w.1 - v.1) ^ 2 ∧
      tvDist (law (predictor n w)) (law (predictor n v)) ≤ 1 / 2 := by
  rcases le_total (min (uncertainty a b n ^ 2) (load b n ^ 2 / info b n))
      (1 / info b n) with he | he
  · obtain ⟨w, hw, v, hv, hs, hd⟩ := h.noise_pair hab
    exact ⟨w, hw, v, hv, by unfold rate; linarith only [he, hs, sq_nonneg (w.1 - v.1)],
      distance_tv hd⟩
  exact ⟨(1,b), ⟨by norm_num, hab, le_rfl⟩, _, h.shift_mem hab,
    by dsimp [rate]; linarith only [he, h.shift_gap hab], distance_tv (h.shift_distance hab)⟩

theorem minimax (ha : 0 ≤ a) (hab : a ≤ b) :
    (∀ est, ∃ w ∈ band a b, rate a b n / 65536 ≤ mse n est w) ∧
    (∀ w ∈ band a b, mse n (rule a b n) w ≤ upperConst * rate a b n) := by
  refine ⟨fun est => ?_, fun _ => h.rule_upper ha⟩
  obtain ⟨w, hw, v, hv, hg, ht⟩ := h.hard_pair hab
  have he : rate a b n / 65536 ≤ max (mse n est w) (mse n est v) := by
    refine le_trans ?_ (two_point_square_loss (law (predictor n w)) (law (predictor n v))
      w.1 v.1 est)
    linarith only [hg, mul_le_mul_of_nonneg_left ht (sq_nonneg (w.1 - v.1))]
  exact (le_max_iff.mp he).elim (fun ht => ⟨w, hw, ht⟩) (fun ht => ⟨v, hv, ht⟩)

theorem randomized_lower (hab : a ≤ b) {A : Type*} [Fintype A]
    (decoder : Channel (Fin n → Bool) A ℝ) (report : A → ℝ) :
    ∃ w ∈ band a b, rate a b n / 65536 ≤
      (law (predictor n w)).expect fun y => (decoder y).expect fun j => (report j - w.1) ^ 2 := by
  obtain ⟨w, hw, v, hv, hg, ht⟩ := h.hard_pair hab
  have hm := two_point_square_loss_rand (law (predictor n w)) (law (predictor n v))
    w.1 v.1 decoder report
  have hl : rate a b n / 65536 ≤ (w.1 - v.1) ^ 2 / 4 *
      (1 - tvDist (law (predictor n w)) (law (predictor n v))) := by
    linarith only [hg, mul_le_mul_of_nonneg_left ht (sq_nonneg (w.1 - v.1))]
  exact (le_max_iff.mp (hl.trans hm)).elim (fun ht => ⟨w, hw, ht⟩) (fun ht => ⟨v, hv, ht⟩)

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
