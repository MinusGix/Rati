/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalEnclosure

/-!
# Volume of statistically close alternatives

Conditioning on speed leaves a signal interval controlled by the
terminal noise. Its center can be farther from the true signal by a
factor of order the load. This matters at zeros of the prior density.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Filter Set SectionVolume

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {b x : ℝ} {k q : ℕ} {f : U → ℝ} {M : ℝ → ℝ}

theorem local_volume_upper (hf : SignalMass μ f x k) (hν : SpeedEnvelope ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      R * rewardWidth b n ≤ ε →
      (μ.prod ν).real (sublevel f x b n R) ≤ R ^ (1 + k + q) * (C * stripScale b k M n) := by
  obtain ⟨ε,hε,A,hA,ha⟩ := hf.upper
  obtain ⟨B,hB,hu⟩ := hν.upper
  refine ⟨min (1/2) (ε/5),by positivity,3 * A * 5 ^ k * B,by positivity,?_⟩
  filter_upwards [eventually_valid hb,(speedWidth_zero hb).eventually hu] with n h hn R hr he
  obtain ⟨hl,hg⟩ := le_min_iff.mp he
  let T := Icc (b - R * speedWidth b n) (b + R * speedWidth b n)
  let r := 3 * R * noise b n
  let C := A * r * (5 * R * rewardWidth b n) ^ k
  have hp := zero_lt_one.trans_le hr
  have hi := h.noise_pos
  have hw := h.reward_pos
  have hC : 0 < C := by unfold C r; positivity
  have hs : (μ.prod ν).real (sublevel f x b n R) ≤ C * ν.real T := by
    refine SectionVolume.upper (sublevel_measurable hf.measurable x b n R)
      measurableSet_Icc hC.le ?_
    refine Eventually.of_forall fun α => ?_
    have hα (w : U) (hw : w ∈ fiber (sublevel f x b n R) α) :
        α ∈ T ∧ w ∈ signalBall f (center x b n α) r :=
      h.enclosed hx hx' hr hl hw
    by_cases ht : α ∈ T
    · refine ⟨?_,fun hh => (hh ht).elim⟩
      have hc := h.center_close hx hr hl ht
      have hu : |center x b n α - x| + r ≤ ε := hc.trans (by linarith only [hg])
      have hr' : 0 < r := by unfold r; positivity
      refine (measureReal_mono (μ := μ) (fun w hw => (hα w hw).2)).trans
        ((ha _ _ hr' hu).trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc k) (mul_pos hA hr').le
    have hx₀ : fiber (sublevel f x b n R) α = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => ht (hα w hw).1
    rw [hx₀,measureReal_empty]
    exact ⟨hC.le,fun _ => rfl⟩
  refine (hs.trans (mul_le_mul_of_nonneg_left (hn R hr) hC.le)).trans_eq ?_
  unfold C r stripScale
  simp only [mul_pow,pow_add,pow_one]
  ring

def degree (k q : ℕ) := 2 * (1 + k + 3 * q)

omit [IsFiniteMeasure ν] in
theorem SpeedEnvelope.volume_floor (hν : SpeedEnvelope ν b q M) (hb : b ∈ Icc 0 (1 / 2)) (k : ℕ) :
    ∀ᶠ n in atTop, rewardWidth b n ^ degree k q ≤ stripScale b k M n := by
  filter_upwards [eventually_valid hb,(speedWidth_zero hb).eventually hν.growth,
    (load_reward_zero hb).eventually (gt_mem_nhds zero_lt_one)] with n h hn hl
  have hs : rewardWidth b n ^ 2 ≤ noise b n := by
    have he : load b n * rewardWidth b n ≤ 1 := le_of_lt hl
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left h.noise_pos.le he)
    unfold rewardWidth
    ring
  rw [degree,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hs _).trans ?_
  rw [pow_add,pow_add,pow_one,pow_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.noise_pos.le h.noise_reward _) h.noise_pos.le)
    ((pow_le_pow_left₀ (pow_nonneg h.noise_pos.le 3) h.speed_cube q).trans hn)
    (pow_nonneg (pow_nonneg h.noise_pos.le _) _)
    (mul_nonneg h.noise_pos.le (pow_nonneg h.reward_pos.le _))

/-- Beyond the range controlled by the local volume estimate, the
polynomial bound already dominates the mass of the whole prior. -/
theorem extend_volume {δ r : ℕ → ℝ} {d D : ℕ} (hd : d ≤ D)
    (hfloor : ∀ᶠ n in atTop, δ n ^ D ≤ r n) (hpos : ∀ᶠ n in atTop, 0 < r n)
    (hl : ∃ ε > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      R * δ n ≤ ε → (μ.prod ν).real (sublevel f x b n R) ≤ R ^ d * (A * r n)) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      (μ.prod ν).real (sublevel f x b n R) ≤ R ^ D * (C * r n) := by
  obtain ⟨ε,hε,A,hA,h⟩ := hl
  let B := (μ.prod ν).real univ / ε ^ D
  have hB : 0 ≤ B := div_nonneg measureReal_nonneg (by positivity)
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h,hfloor,hpos] with n hn hh hp R hr
  have hr' := zero_lt_one.trans_le hr
  rcases le_total (R * δ n) ε with he|he
  · refine (hn R hr he).trans (mul_le_mul ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le) (by positivity) (by positivity))
    exact pow_le_pow_right₀ hr hd
  have ht := pow_le_pow_left₀ hε.le he D
  rw [mul_pow] at ht
  have hu : ε ^ D ≤ R ^ D * r n :=
    ht.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  refine (measureReal_mono (subset_univ _)).trans ?_
  rw [mul_left_comm]
  refine (le_trans (le_of_eq ?_) (mul_le_mul (le_max_right _ _) hu
    (by positivity) (hB.trans (le_max_right _ _))))
  exact (div_mul_cancel₀ _ (pow_ne_zero _ hε.ne')).symm

theorem volume_of_sublevel {r : ℕ → ℝ} {D : ℕ} (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
    (hu : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      (μ.prod ν).real (sublevel f x b n R) ≤ R ^ D * (C * r n)) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ, 1 ≤ s →
      (μ.prod ν).real {w | level x b n (f w.1,w.2) ≤ s} ≤
        s ^ D * (C * r n) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨magnification x ^ D * C,mul_pos (pow_pos (mag_pos _) _) hC,?_⟩
  filter_upwards [h,eventually_valid hb] with n hn hv s hs
  refine ((measureReal_mono (hv.level_sub hx' hs)).trans
    (hn _ (one_le_mul_of_one_le_of_one_le hs (mag_one x)))).trans_eq ?_
  rw [mul_pow]
  ring

theorem global_volume_upper (hf : SignalMass μ f x k) (hν : SpeedEnvelope ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      (μ.prod ν).real (sublevel f x b n R) ≤ R ^ degree k q * (C * stripScale b k M n) := by
  exact extend_volume (by unfold degree; omega) (hν.volume_floor hb k) (hν.scale_pos hb k)
    (local_volume_upper hf hν hx hx' hb)

theorem level_volume (hf : SignalMass μ f x k) (hν : SpeedEnvelope ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ, 1 ≤ s →
      (μ.prod ν).real {w | level x b n (f w.1,w.2) ≤ s} ≤
        s ^ degree k q * (C * stripScale b k M n) := by
  exact volume_of_sublevel hx' hb (global_volume_upper hf hν hx hx' hb)

end Rati.SLT.DiscountProbe.Ages.SpeedBand
