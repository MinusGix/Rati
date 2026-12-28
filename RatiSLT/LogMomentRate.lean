/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExponentialMoment

/-! # Logarithmic errors with exponential tails

A single bound controls both large and small values of a positive statistic.
It passes to ratios computed from the same data. The expected log and
sufficiently small positive and inverse moments all have the predicted scale.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y Z : ℕ → Ω → ℝ} {r s : ℕ → ℝ} {p : ℝ}

structure HasLogMomentRate (P : Measure Ω) (Y : ℕ → Ω → ℝ) (r : ℕ → ℝ) (p : ℝ) : Prop where
  scale : ∀ᶠ n in atTop, 0 < r n
  positive : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 < Y n ω
  measured : ∀ᶠ n in atTop, AEMeasurable (Y n) P
  moment : BoundedExpMoment P (fun n ω => |Real.log (Y n ω) - Real.log (r n)|) p

namespace HasLogMomentRate

theorem congr (h : HasLogMomentRate P Y r p)
    (he : ∀ᶠ n in atTop, Y n =ᵐ[P] Z n) (hr : r =ᶠ[atTop] s) :
    HasLogMomentRate P Z s p := by
  have hm := (h.measured.and he).mono fun _ hn => hn.1.congr hn.2
  refine ⟨?_, ?_, hm, h.moment.of_le (C := 0) h.moment.pos ?_ ?_⟩
  · filter_upwards [h.scale, hr] with n hn hs using hs ▸ hn
  · filter_upwards [h.positive, he] with n hn he'
    exact hn.mp (he'.mono fun _ e hω => e ▸ hω)
  · filter_upwards [hm] with n hn
    exact ((Real.measurable_log.comp_aemeasurable hn).sub aemeasurable_const).abs
  · filter_upwards [he, hr] with n hn he'
    filter_upwards [hn] with ω hω
    simp [he', hω]

theorem div (hy : HasLogMomentRate P Y r p) (hz : HasLogMomentRate P Z s p) :
    HasLogMomentRate P (fun n ω => Y n ω / Z n ω) (fun n => r n / s n) (p / 2) := by
  have hm : ∀ᶠ n in atTop, AEMeasurable (fun ω => Y n ω / Z n ω) P :=
    (hy.measured.and hz.measured).mono fun _ hn => hn.1.div hn.2
  refine ⟨(hy.scale.and hz.scale).mono fun _ hn => div_pos hn.1 hn.2, ?_, hm,
    hy.moment.of_pair hz.moment ?_ ?_⟩
  · filter_upwards [hy.positive, hz.positive] with n hn hm
    exact (hn.and hm).mono fun _ hω => div_pos hω.1 hω.2
  · filter_upwards [hm] with n hn
    exact ((Real.measurable_log.comp_aemeasurable hn).sub aemeasurable_const).abs
  · filter_upwards [hy.scale, hz.scale, hy.positive, hz.positive] with n hr hs hn hm
    filter_upwards [hn, hm] with ω hy' hz'
    rw [Real.log_div hy'.ne' hz'.ne', Real.log_div hr.ne' hs.ne', sub_sub_sub_comm]
    exact abs_sub _ _

theorem mean_abs_log (h : HasLogMomentRate P Y r p) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      Integrable (fun ω => |Real.log (Y n ω) - Real.log (r n)|) P ∧
      (∫ ω, |Real.log (Y n ω) - Real.log (r n)| ∂P) ≤ M := by
  refine h.moment.first ?_ (Eventually.of_forall fun _ => ae_of_all _ fun _ => abs_nonneg _)
  filter_upwards [h.measured] with n hn
  exact ((Real.measurable_log.comp_aemeasurable hn).sub aemeasurable_const).abs

variable [IsProbabilityMeasure P]

theorem tail (h : HasLogMomentRate P Y r p) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ,
      P {ω | ¬ (Real.exp (-t) * r n ≤ Y n ω ∧ Y n ω ≤ Real.exp t * r n)} ≤
        ENNReal.ofReal (M / Real.exp (p * t)) := by
  obtain ⟨M, hM, ht⟩ := h.moment.tail
  refine ⟨M, hM, ?_⟩
  filter_upwards [h.scale, h.positive, ht] with n hr hy hn
  intro t
  refine le_trans (measure_mono_ae ?_) (hn t)
  filter_upwards [hy] with ω hω
  intro hbad
  refine le_of_not_gt fun he => hbad ?_
  obtain ⟨hl, hu⟩ := abs_le.mp he.le
  rw [← le_div_iff₀ hr, ← div_le_iff₀ hr, ← Real.exp_log (div_pos hω hr),
    Real.log_div hω.ne' hr.ne']
  exact ⟨Real.exp_le_exp.mpr hl, Real.exp_le_exp.mpr hu⟩

theorem rate (h : HasLogMomentRate P Y r p) : HasRateInProbability P Y r := by
  obtain ⟨M, hM, ht⟩ := h.tail
  intro ε hε
  let t := Real.log (M / ε) / p
  refine ⟨Real.exp (-t), Real.exp_pos _, Real.exp t, Real.exp_pos _, ?_⟩
  filter_upwards [ht] with n hn
  have hp := h.moment.pos
  simpa only [t, mul_div_cancel₀ _ hp.ne', Real.exp_log (div_pos hM hε),
    div_div_cancel₀ hM.ne'] using hn t

theorem expected_log (h : HasLogMomentRate P Y r p) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, Integrable (fun ω => Real.log (Y n ω)) P ∧
      |(∫ ω, Real.log (Y n ω) ∂P) - Real.log (r n)| ≤ M := by
  obtain ⟨M, hM, ht⟩ := h.mean_abs_log
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, h.measured] with n hn hm
  have hi : Integrable (fun ω => Real.log (Y n ω) - Real.log (r n)) P := by
    refine hn.1.mono' ((Real.measurable_log.comp_aemeasurable hm).sub
      aemeasurable_const).aestronglyMeasurable ?_
    simp [Real.norm_eq_abs]
  have hj : Integrable (fun ω => Real.log (Y n ω)) P := by
    simpa only [Pi.add_def, sub_add_cancel] using hi.add (integrable_const (Real.log (r n)))
  refine ⟨hj, ?_⟩
  have he := (abs_integral_le_integral_abs (f := fun ω => Real.log (Y n ω) -
    Real.log (r n))).trans hn.2
  rw [integral_sub hj (integrable_const _)] at he
  simpa using he

/-- No restriction on the exponent for the lower bound. Integrability
excludes the convention that a divergent Bochner integral is zero. -/
theorem rpow_lower (h : HasLogMomentRate P Y r p) (s : ℝ)
    (hi : ∀ᶠ n in atTop, Integrable (fun ω => Y n ω ^ s) P) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * r n ^ s ≤ ∫ ω, Y n ω ^ s ∂P := by
  obtain ⟨M, hM, ht⟩ := h.expected_log
  let c := Real.exp (-(|s| * M))
  refine ⟨c, Real.exp_pos _, ?_⟩
  filter_upwards [ht, h.scale, h.positive, hi] with n hn hr hy hi'
  have hc : 0 < c * r n ^ s := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _)
  let b := Real.log (c * r n ^ s)
  have hb : b ≤ s * ∫ ω, Real.log (Y n ω) ∂P := by
    have hu := (neg_le_abs (s * ((∫ ω, Real.log (Y n ω) ∂P) - Real.log (r n)))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hn.2 (abs_nonneg _)))
    unfold b c
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_exp,
      Real.log_rpow hr]
    linarith
  have hu := integral_mono_ae ((hn.1.const_mul s).add (integrable_const (1 - b)))
    (hi'.div_const (c * r n ^ s)) (by
      filter_upwards [hy] with ω hω
      have ha := Real.rpow_pos_of_pos hω s
      have he := Real.log_le_sub_one_of_pos (div_pos ha hc)
      rw [Real.log_div ha.ne' hc.ne', Real.log_rpow hω] at he
      simp only [Pi.add_apply, b]
      linarith)
  rw [integral_div] at hu
  rw [← one_le_div hc]
  refine le_trans ?_ hu
  simp only [Pi.add_apply, integral_add (hn.1.const_mul s) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith

omit [IsProbabilityMeasure P] in
/-- All moments in the interval, including the two endpoints and
negative powers, have uniform upper bounds on the natural scale. -/
theorem rpow_upper (h : HasLogMomentRate P Y r p) {s : ℝ} (hs : |s| ≤ p) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, Integrable (fun ω => Y n ω ^ s) P ∧
      (∫ ω, Y n ω ^ s ∂P) ≤ M * r n ^ s := by
  obtain ⟨M, hM, ht⟩ := h.moment.bound
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, h.measured, h.scale, h.positive] with n hn hm hr hy
  have hr' := Real.rpow_pos_of_pos hr s
  have hj := hn.1.mul_const (r n ^ s)
  have hu : ∀ᵐ ω ∂P, Y n ω ^ s ≤
      Real.exp (p * |Real.log (Y n ω) - Real.log (r n)|) * r n ^ s := by
    filter_upwards [hy] with ω hω
    rw [Real.rpow_def_of_pos hω, Real.rpow_def_of_pos hr, ← Real.exp_add, Real.exp_le_exp]
    have he := (le_abs_self (s * (Real.log (Y n ω) - Real.log (r n)))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _)))
    linarith
  have hi : Integrable (fun ω => Y n ω ^ s) P := by
    refine hj.mono' (hm.pow_const s).aestronglyMeasurable ?_
    filter_upwards [hy, hu] with ω hω hle
    rwa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hω _)]
  refine ⟨hi, (integral_mono_ae hi hj hu).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hn.2 hr'.le

theorem rpow_order_of_le (h : HasLogMomentRate P Y r p) {s M : ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (fun ω => Y n ω ^ s) P)
    (hu : ∀ᶠ n in atTop, (∫ ω, Y n ω ^ s ∂P) ≤ M * r n ^ s) :
    (fun n => ∫ ω, Y n ω ^ s ∂P) =Θ[atTop] (fun n => r n ^ s) := by
  obtain ⟨c, hc, hl⟩ := h.rpow_lower s hi
  have he : ∀ᶠ n in atTop, 0 < r n ^ s ∧ 0 < ∫ ω, Y n ω ^ s ∂P := by
    filter_upwards [hl, h.scale] with n hn hr
    have hp := Real.rpow_pos_of_pos hr s
    exact ⟨hp, (mul_pos hc hp).trans_le hn⟩
  constructor
  · refine IsBigO.of_bound M ?_
    filter_upwards [he, hu] with n hp hn
    simpa only [Real.norm_eq_abs, abs_of_pos hp.1, abs_of_pos hp.2] using hn
  · refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [he, hl] with n hp hn
    rw [Real.norm_eq_abs, abs_of_pos hp.1, Real.norm_eq_abs, abs_of_pos hp.2,
      le_inv_mul_iff₀ hc]
    exact hn

theorem rpow_order (h : HasLogMomentRate P Y r p) {s : ℝ} (hs : |s| ≤ p) :
    (fun n => ∫ ω, Y n ω ^ s ∂P) =Θ[atTop] (fun n => r n ^ s) := by
  obtain ⟨_, _, ht⟩ := h.rpow_upper hs
  exact h.rpow_order_of_le (ht.mono fun _ hn => hn.1) (ht.mono fun _ hn => hn.2)

theorem mean_order_of_le (h : HasLogMomentRate P Y r p) {M : ℝ}
    (hi : ∀ᶠ n in atTop, Integrable (Y n) P)
    (hu : ∀ᶠ n in atTop, (∫ ω, Y n ω ∂P) ≤ M * r n) :
    (fun n => ∫ ω, Y n ω ∂P) =Θ[atTop] r := by
  simpa only [Real.rpow_one] using h.rpow_order_of_le (s := 1) (M := M)
    (by simpa only [Real.rpow_one]) (by simpa only [Real.rpow_one])

theorem mean_order (h : HasLogMomentRate P Y r p) (hp : 1 ≤ p) :
    (fun n => ∫ ω, Y n ω ∂P) =Θ[atTop] r := by
  simpa only [Real.rpow_one] using h.rpow_order (s := 1) (by rwa [abs_one])

end HasLogMomentRate
end Rati.SLT
