/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandPricePair
import RatiSLTExamples.BandRegret

/-!
# Matching minimax regret for signed and squared decisions

The price t may vary with n in [0,1/2]. A decision rule returns the
probability of taking the action, so both lower bounds include all
randomized rules. Deterministic rules suffice for the upper bounds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryDecision BinaryRegression Set

variable {n : ℕ} {a b t : ℝ}

theorem penalty_le (a b : ℝ) (n : ℕ) (ht : 0 ≤ t) : penalty a b t n ≤ t :=
  (min_le_left _ _).trans (mul_le_of_le_one_right ht (min_le_left _ _))

namespace Valid

variable (h : Valid b n)
include h

theorem noise_le : noise b n ≤ 1 := by
  rw [noise, one_div]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h.info_one)

/-- Use the larger of noise and speed ambiguity to cross the threshold.
Clip the noise scale at t when both rewards must be nonnegative. -/
theorem crossing (hab : a ≤ b) (ht : t ∈ Icc 0 (1 / 2)) {s : ℝ} (hs : s ∈ Icc 0 (noise b n)) :
    ∃ w ∈ band a b, ∃ v ∈ band a b,
      t + (s + penalty a b t n) / 512 ≤ w.1 ∧
      v.1 ≤ t - (s + penalty a b t n) / 512 ∧ (s ≤ t → 0 ≤ v.1) ∧
      tvDist (law (predictor n w)) (law (predictor n v)) ≤ 1 / 2 := by
  rcases le_or_gt (penalty a b t n) s with he | he
  · have hu := hs.2.trans h.noise_le
    refine ⟨(t + s / 8,b), ⟨⟨?_, ?_⟩, hab, le_rfl⟩,
      (t - s / 8,b), ⟨⟨?_, ?_⟩, hab, le_rfl⟩, ?_, ?_, ?_, distance_tv (h.same_speed ?_)⟩
    all_goals try dsimp only
    all_goals try linarith only [hu, ht.1, ht.2, hs.1, he]
    · intro hl
      linarith only [hl, hs.1]
    · rw [← h.noise_sq]
      linarith only [pow_le_pow_left₀ hs.1 hs.2 2]
  have hp := (hs.1.trans_lt he).trans_le (penalty_le a b n ht.1)
  obtain ⟨w, hw, v, hv, hg, hl, hm, hd⟩ := h.price_pair hab hp ht.2
  exact ⟨w, hw, v, hv, by linarith only [hg, he], by linarith only [hl, he],
    fun _ => hm, distance_tv hd⟩

theorem signed_lower (hab : a ≤ b) (ht : t ∈ Icc 0 (1 / 2))
    {r : (Fin n → Bool) → ℝ} (hr : ∀ y, r y ∈ Icc (0 : ℝ) 1) :
    ∃ w ∈ band a b, margin a b t n / 2048 ≤ signedRisk t n r w := by
  obtain ⟨w, hw, v, hv, hp, hm, _, hl⟩ := h.crossing hab ht ⟨h.noise_pos.le, le_rfl⟩
  have hd := h.margin_pos hab ht.1
  change t + margin a b t n / 512 ≤ w.1 at hp
  change v.1 ≤ t - margin a b t n / 512 at hm
  have he := two_point (law (predictor n w)) (law (predictor n v)) hr
    (by positivity : 0 ≤ margin a b t n / 512)
    (by linarith only [hp] : margin a b t n / 512 ≤ w.1 - t)
    (by linarith only [hm] : v.1 - t ≤ -(margin a b t n / 512))
  have hu : margin a b t n / 2048 ≤ max (signedRisk t n r w) (signedRisk t n r v) := by
    refine le_trans ?_ he
    linarith only [mul_le_mul_of_nonneg_left hl hd.le]
  exact (le_max_iff.mp hu).elim (fun he => ⟨w, hw, he⟩) (fun he => ⟨v, hv, he⟩)

theorem safety_lower (hab : a ≤ b) (ht : t ∈ Icc 0 (1 / 2))
    {r : (Fin n → Bool) → ℝ} (hr : ∀ y, r y ∈ Icc (0 : ℝ) 1) :
    ∃ w ∈ band a b, safetyRate a b t n / 2048 ≤ safetyRisk t n r w := by
  have hs := le_min ht.1 h.noise_pos.le
  obtain ⟨w, hw, v, hv, hp, hm, hx, hl⟩ := h.crossing hab ht ⟨hs, min_le_right _ _⟩
  have hx' := hx (min_le_left _ _)
  have hn := h.penalty_nonneg hab ht.1
  have hu : min t (margin a b t n) ≤ min t (noise b n) + penalty a b t n := by
    rcases le_total t (noise b n) with ht' | ht'
    · rw [min_eq_left ht']
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hn)
    · rw [min_eq_right ht']
      exact min_le_right _ _
  have hc := le_min ht.1 (h.margin_pos hab ht.1).le
  have hd : 0 ≤ safetyRate a b t n := mul_nonneg ht.1 hc
  have hg : safetyRate a b t n / 512 ≤ w.1 ^ 2 - t ^ 2 := by
    unfold safetyRate
    linarith only [mul_le_mul_of_nonneg_left hp ht.1,
      mul_le_mul_of_nonneg_left hu ht.1, sq_nonneg (w.1 - t), mul_nonneg ht.1 hc]
  have hg' : v.1 ^ 2 - t ^ 2 ≤ -(safetyRate a b t n / 512) := by
    have hh : v.1 ≤ t := by linarith only [hm, hs, hn]
    unfold safetyRate
    linarith only [mul_le_mul_of_nonneg_left hm ht.1,
      mul_le_mul_of_nonneg_left hu ht.1, mul_le_mul_of_nonneg_left hh hx']
  have he := two_point (law (predictor n w)) (law (predictor n v)) hr
    (by positivity) hg hg'
  have ht' : safetyRate a b t n / 2048 ≤ max (safetyRisk t n r w) (safetyRisk t n r v) := by
    refine le_trans ?_ he
    linarith only [mul_le_mul_of_nonneg_left hl hd]
  exact (le_max_iff.mp ht').elim (fun he => ⟨w, hw, he⟩) (fun he => ⟨v, hv, he⟩)

theorem decision_rates (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ Icc 0 (1 / 2)) :
    (∀ r, (∀ y, r y ∈ Icc (0 : ℝ) 1) →
      (∃ w ∈ band a b, margin a b t n / 2048 ≤ signedRisk t n r w) ∧
      (∃ w ∈ band a b, safetyRate a b t n / 2048 ≤ safetyRisk t n r w)) ∧
    (∀ w ∈ band a b,
      signedRisk t n (decideAt .signed a b t n) w ≤ (1 + decisionConst) * margin a b t n ∧
      safetyRisk t n (takeSafe a b t n) w ≤ (2 + 3 * decisionConst) * safetyRate a b t n) := by
  have hu : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  exact ⟨fun _ hr => ⟨h.signed_lower hab ht hr, h.safety_lower hab ht hr⟩,
    fun _ hw => ⟨h.signed_upper ha hw hu, h.safety_upper ha hw hu⟩⟩

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
