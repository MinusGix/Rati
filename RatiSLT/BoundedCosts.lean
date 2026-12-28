/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RatioFloor

/-! # Arithmetic means of bounded decisions

A positive fractional moment controls convergence of the arithmetic
mean. If every moment below one has the predicted order, the leading
logarithm of the arithmetic mean agrees with the predicted logarithm,
even when the orders themselves are different.
-/

noncomputable section
namespace Rati.SLT
open Rati.Learning SingularLearningTheory MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {B p s : ℝ}

theorem HasLogMomentRate.bounded_mean (h : HasLogMomentRate P Y r p)
    (hB : 0 < B) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Y n ω ≤ B)
    (hs : 0 < s) (hs' : s ≤ p) (hs₁ : s ≤ 1) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n in atTop, Integrable (Y n) P ∧
      a * r n ≤ (∫ ω, Y n ω ∂P) ∧ (∫ ω, Y n ω ∂P) ≤ b * r n ^ s := by
  obtain ⟨M, hM, hu⟩ := h.rpow_upper (s := s) (by rwa [abs_of_pos hs])
  have hi : ∀ᶠ n in atTop, Integrable (Y n) P := by
    filter_upwards [hb, h.positive, h.measured] with n hn hp hm
    refine (integrable_const B).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hn, hp] with ω hω hω'
    rwa [Real.norm_eq_abs, abs_of_pos hω']
  obtain ⟨a, ha, hl⟩ := h.rpow_lower 1 (by simpa only [Real.rpow_one])
  simp only [Real.rpow_one] at hl
  refine ⟨a, ha, B ^ (1 - s) * M, by positivity, ?_⟩
  filter_upwards [hi, hl, hb, h.positive, hu] with n hin hn hb' hp hm
  refine ⟨hin, hn, (integral_mono_ae hin (hm.1.const_mul (B ^ (1 - s))) ?_).trans ?_⟩
  · filter_upwards [hb', hp] with ω hω hω'
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hω'.le hω (sub_nonneg.mpr hs₁)) (Real.rpow_nonneg hω'.le s))
    rw [← Real.rpow_add hω', sub_add_cancel, Real.rpow_one]
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm.2 (by positivity)

theorem HasLogMomentRate.mean_zero_iff (h : HasLogMomentRate P Y r p)
    (hB : 0 < B) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Y n ω ≤ B) :
    Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 0) ↔ Tendsto r atTop (𝓝 0) := by
  have hs := lt_min h.moment.pos zero_lt_one
  obtain ⟨a, ha, b, _, he⟩ := h.bounded_mean hB hb hs (min_le_left _ _) (min_le_right _ _)
  constructor
  · intro ht
    have hu := ht.div_const a
    rw [zero_div] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (h.scale.mono fun _ h' => h'.le) ?_
    filter_upwards [he] with n hn
    rw [le_div_iff₀ ha, mul_comm]
    exact hn.2.1
  · intro ht
    have hu := (ht.rpow_const (Or.inr hs.le)).const_mul b
    rw [Real.zero_rpow hs.ne', mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_
      (he.mono fun _ h' => h'.2.2)
    filter_upwards [he, h.scale] with n hn hr
    exact (mul_pos ha hr).le.trans hn.2.1

/-- Agreement on the log scale without an ordinary first-moment estimate.
This can still distinguish different powers of a logarithm when the
reference rate is purely logarithmic. -/
theorem mean_log_ratio (h : ∀ p ∈ Set.Ioo (0 : ℝ) 1, HasLogMomentRate P Y r p)
    (hB : 0 < B) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Y n ω ≤ B)
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (∫ ω, Y n ω ∂P) / Real.log (r n)) atTop (𝓝 1) := by
  have h₀ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have hr' := h₀.scale.and (hr.eventually (gt_mem_nhds zero_lt_one))
  have hpow {a : ℝ} (ha : 0 < a) : Tendsto (fun n => r n ^ a) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using hr.rpow_const (Or.inr ha.le)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt zero_lt_one hx)
    obtain ⟨hs₀, hxs⟩ := max_lt_iff.mp hs
    obtain ⟨a, ha, b, _, he⟩ := (h s ⟨hs₀, hs'⟩).bounded_mean hB hb hs₀ le_rfl hs'.le
    have ht := (hpow (sub_pos.mpr hxs)).const_mul b
    rw [mul_zero] at ht
    filter_upwards [he, hr', ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hnr hu
    have hp := (mul_pos ha hnr.1).trans_le hn.2.1
    rw [lt_div_iff_of_neg (Real.log_neg hnr.1 hnr.2), ← Real.log_rpow hnr.1,
      Real.log_lt_log_iff hp (Real.rpow_pos_of_pos hnr.1 _)]
    rw [Real.rpow_sub hnr.1, ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hnr.1 _)] at hu
    exact hn.2.2.trans_lt hu
  · intro x hx
    obtain ⟨a, ha, _, _, he⟩ := h₀.bounded_mean hB hb (by norm_num : (0 : ℝ) < 1 / 2)
      le_rfl (by norm_num)
    filter_upwards [he, hr', (hpow (sub_pos.mpr hx)).eventually (gt_mem_nhds ha)] with n hn hnr hu
    have hp := (mul_pos ha hnr.1).trans_le hn.2.1
    rw [div_lt_iff_of_neg (Real.log_neg hnr.1 hnr.2), ← Real.log_rpow hnr.1,
      Real.log_lt_log_iff (Real.rpow_pos_of_pos hnr.1 _) hp]
    rw [Real.rpow_sub hnr.1, Real.rpow_one, div_lt_iff₀ hnr.1] at hu
    exact hu.trans_le hn.2.1

theorem posteriorMean_bounded {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {S : Set W} {g F : W → ℝ}
    (hS : MeasurableSet S) (hB : 0 ≤ B) (hf : ∀ w ∈ S, 0 ≤ F w)
    (hg : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) : posteriorMean μ S g F ∈ Set.Icc 0 B := by
  have hn := setIntegral_nonneg (μ := μ) hS hf
  have h₀ : 0 ≤ ∫ w in S, g w * F w ∂μ :=
    setIntegral_nonneg hS fun w hw => mul_nonneg (hg w hw).1 (hf w hw)
  refine ⟨div_nonneg h₀ hn, ?_⟩
  unfold posteriorMean
  rcases hn.eq_or_lt with he | he
  · simpa only [← he, div_zero] using hB
  by_cases hi : IntegrableOn (fun w => g w * F w) S μ
  · have hj : IntegrableOn F S μ :=
      of_not_not fun hn' => he.ne' (integral_undef hn')
    rw [div_le_iff₀ he, ← integral_const_mul]
    exact setIntegral_mono_on hi (hj.const_mul _) hS fun w hw =>
      mul_le_mul_of_nonneg_right (hg w hw).2 (hf w hw)
  · rw [integral_undef hi, zero_div]
    exact hB

variable {X : Type*} [Fintype X] {d : ℕ} {M : (Fin d → ℝ) → ProbDist X ℝ}
  {Xs : ℕ → Ω → X} {μ : Measure (Fin d → ℝ)} {S : Set (Fin d → ℝ)}
  {g : (Fin d → ℝ) → ℝ}

omit [MeasurableSpace Ω] in
theorem samplePosteriorCost_bounded (hS : MeasurableSet S) (hB : 0 ≤ B)
    (hg : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (n : ℕ) (ω : Ω) :
    samplePosteriorCost μ S g M Xs n ω ∈ Set.Icc 0 B :=
  posteriorMean_bounded (F := fun w => ∏ i ∈ Finset.range n, M w (Xs i ω)) hS hB
    (fun w _ => Finset.prod_nonneg fun _ _ => (M w).nonneg _) hg

variable [MeasurableSpace X] [MeasurableSingletonClass X] {w₀ : Fin d → ℝ}
  {Q : ProbDist X ℝ} {l m l' m' : ℝ}

/-- At the ordinary temperature in a compact model, the leading log
of the decision rate survives dataset averaging for bounded costs. -/
theorem compact_mixture_log_mean
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hopt : ∀ w ∈ S, MixtureOptimal Q (M w₀) (M w))
    (hM : ∀ x, Continuous fun w => M w x)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : IsCompact S) (hg : Measurable g) (hB : 0 < B)
    (hg₀ : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤)
    (hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (∫ ω, samplePosteriorCost μ S g M Xs n ω ∂P) /
      Real.log ((n : ℝ) ^ (l - l') * Real.log n ^ (m' - m))) atTop (𝓝 1) := by
  refine mean_log_ratio ?_ hB ?_ hr
  · intro q hq
    have ht := compact_mixture_moments hiid h₀ hsupp hopt hM h h' hS hg
      (fun w hw => (hg₀ w hw).1) hf hf' zero_lt_one hq.1 (by simpa using hq.2)
    simp only [one_mul] at ht
    refine ht.congr ?_ EventuallyEq.rfl
    filter_upwards [samplePosteriorCost_ae (μ := μ) (g := g) hiid hS.measurableSet
      h₀ hsupp] with n hn
    exact hn.symm
  · exact Eventually.of_forall fun n => ae_of_all _ fun ω =>
      (samplePosteriorCost_bounded hS.measurableSet hB.le hg₀ n ω).2

end Rati.SLT
