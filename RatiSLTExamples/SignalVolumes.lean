/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SectionVolume
import RatiSLTExamples.SignalStripDistance

/-!
# Local assumptions on the distribution of the observable pair

Near a nonzero signal, the induced density may vanish at an endpoint
to order k. Speed mass in a one-sided interval of width r is measured on
a scale M(r), with only a polynomial growth condition on wider bands.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Set Filter BinaryEvidence SectionVolume
open scoped Topology

variable {U : Type*} [MeasurableSpace U]

def signalBall (f : U → ℝ) (t r : ℝ) := {w | |f w - t| ≤ r}

structure SignalMass (μ : Measure U) (f : U → ℝ) (x : ℝ) (k : ℕ) : Prop where
  measurable : Measurable f
  bounded : ∀ᵐ w ∂μ, |f w| ≤ 1
  lower : ∃ c > (0 : ℝ), ∀ t : ℝ, |t| ≤ |x| → ∀ r ∈ Ioc (0 : ℝ) 1,
    c * r * (|x| - |t|) ^ k ≤ μ.real (signalBall f t r)
  upper : ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t r : ℝ, 0 < r → |t-x| + r ≤ ε →
    μ.real (signalBall f t r) ≤ C * r * (|t-x| + r) ^ k

structure SpeedEnvelope (ν : Measure ℝ) (b : ℝ) (q : ℕ) (M : ℝ → ℝ) : Prop where
  nonneg : ∀ᵐ α ∂ν, 0 ≤ α
  growth : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ q ≤ M r
  upper : ∃ C > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : ℝ, 1 ≤ s →
    ν.real (Icc (b-s*r) (b+s*r)) ≤ C * s ^ q * M r

/-- Prior mass at slightly slower speeds can witness the lower bound. -/
structure SpeedMass (ν : Measure ℝ) (b : ℝ) (q : ℕ) (M : ℝ → ℝ) : Prop
    extends SpeedEnvelope ν b q M where
  lower : ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c * M r ≤ ν.real (Icc (b-2*r) (b-r))

/-- A lower bound from slightly faster speeds, including when b is
the lower endpoint of the support. -/
structure FasterMass (ν : Measure ℝ) (b : ℝ) (q : ℕ) (M : ℝ → ℝ) : Prop
    extends SpeedEnvelope ν b q M where
  lower : ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    c * M r ≤ ν.real (Icc (b + r) (b + 2 * r))

def stripScale (b : ℝ) (k : ℕ) (M : ℝ → ℝ) (n : ℕ) :=
  noise b n * rewardWidth b n ^ k * M (speedWidth b n)

variable {μ : Measure U} {ν : Measure ℝ}
  {x b : ℝ} {f : U → ℝ} {k q : ℕ} {M : ℝ → ℝ}
  (hf : SignalMass μ f x k) (he : SpeedEnvelope ν b q M) (hν : SpeedMass ν b q M)
  (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))

include he hb in
theorem SpeedEnvelope.eventually_pos : ∀ᶠ n in atTop, 0 < M (speedWidth b n) := by
  filter_upwards [(speedWidth_zero hb).eventually he.growth, eventually_valid hb]
    with n hn hv using lt_of_lt_of_le (pow_pos hv.speed_pos _) hn

include he hb in
theorem SpeedEnvelope.scale_pos (k : ℕ) : ∀ᶠ n in atTop, 0 < stripScale b k M n := by
  filter_upwards [he.eventually_pos hb, eventually_valid hb] with n hn hv
  exact mul_pos (mul_pos hv.noise_pos (pow_pos hv.reward_pos _)) hn

include hf he hx hx' hb in
theorem prior_detection :
    ∀ᶠ n in atTop, Detection (μ.prod ν) (path x b) (curve f) (pair b n)
      (10 * info b n) (fun w => level x b n (f w.1,w.2)) := by
  filter_upwards [eventually_valid hb] with n h
  exact h.detection (α := Prod.snd) (f := fun w : U × ℝ => f w.1)
    hx hx' (hf.measurable.comp measurable_fst) measurable_snd
    ((Measure.quasiMeasurePreserving_fst.ae hf.bounded).and
      (Measure.quasiMeasurePreserving_snd.ae he.nonneg))

include hf hν hx hx' hb in
theorem strip_volume [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop,
      a * stripScale b k M n ≤ (μ.prod ν).real (strip f x b n) := by
  obtain ⟨c,hc,hl⟩ := hf.lower
  obtain ⟨d,hd,hm⟩ := hν.lower
  have hp := abs_pos.mpr hx'
  refine ⟨c * (|x| / 4) * (|x| / 2)^k * d,by positivity,?_⟩
  filter_upwards [eventually_valid hb, (speedWidth_zero hb).eventually hm, hν.eventually_pos hb,
    (rewardWidth_zero hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n h hn he hr
  have hs : 2 * rewardWidth b n ≤ 1 := by linarith only [show rewardWidth b n < 1 / 2 from hr]
  let L := c * thickness x b n * (|x| / 2 * rewardWidth b n)^k
  have ht := h.thickness_pos hx'
  have hw := h.reward_pos
  have hL : 0 < L := by unfold L; positivity
  have h₁ : L * ν.real (speedSlice b n) ≤ (μ.prod ν).real (strip f x b n) := by
    refine SectionVolume.lower (measurable_strip hf.measurable _ _ _) measurableSet_Icc hL.le ?_
    intro α hα
    change α ∈ speedSlice b n at hα
    have ha := h.center_shift (x := x) hα hs
    have hu : |center x b n α| ≤ |x| := by
      linarith only [ha,mul_pos (half_pos hp) hw]
    have hh : signalBall f (center x b n α) (thickness x b n) ⊆
        fiber (strip f x b n) α := fun _ hy => ⟨hα,hy⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha k)
      (mul_pos hc ht).le).trans ((hl _ hu _
        ⟨ht,(h.thickness_small hx).trans h.noise_small⟩).trans (measureReal_mono hh))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hn hL.le).trans h₁)
  unfold L thickness stripScale
  rw [mul_pow]
  ring

end Rati.SLT.DiscountProbe.Ages.SpeedBand
