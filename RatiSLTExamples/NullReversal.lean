/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.NullTransition

/-! # Posterior odds can vanish on every record yet change most decisions

Add latent-to-direct odds sqrt(log t)/t. The cost increase accounts
for nearly the whole new cost on typical records but a vanishing
fraction of the new mean cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ r : ℝ}
  {R : ℕ → ℝ} {Z : ℕ → Ω → ℝ}

/-- Between the record threshold 1/t and the mean threshold log(t)/t. -/
def middle (t : ℝ) := Real.sqrt (Real.log t) / t

theorem middle_pos {t : ℝ} (ht : 1 < t) : 0 < middle t :=
  div_pos (Real.sqrt_pos.mpr (Real.log_pos ht)) (zero_lt_one.trans ht)

theorem middle_limits :
    Tendsto (fun t => middle t * t) atTop atTop ∧
    Tendsto (fun t => middle t * t / Real.log t) atTop (𝓝 0) ∧
    Tendsto (fun t => (1 + 2 * ceiling t) * middle t) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  refine ⟨hs.congr' ?_, hs.inv_tendsto_atTop.congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (div_mul_cancel₀ _ ht.ne').symm
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hp := zero_lt_one.trans ht
    have hl := Real.log_pos ht
    simp only [middle, Function.comp_apply, Pi.inv_apply, div_mul_cancel₀ _ hp.ne']
    field_simp
    exact (Real.sq_sqrt hl.le).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ceiling_negligible.2 ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hp := middle_pos ht
      have hl := Real.log_pos ht
      unfold ceiling
      positivity
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht hl
      have hc : 0 < ceiling t := by unfold ceiling; positivity
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith)) (by positivity)
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

theorem opposite_effects (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInMeasure P (fun n => effect r D Xs n (middle (scale D n))) atTop (fun _ => 1) ∧
    Tendsto (fun n => meanEffect P r D Xs n (middle (scale D n))) atTop (𝓝 0) := by
  have hs := scale_atTop_iff.mpr ht
  have hm := (hs.eventually (eventually_gt_atTop 1)).mono fun _ h => (middle_pos h).le
  exact ⟨(record_iff hiid hr hd ht hm).2.mpr (middle_limits.1.comp hs),
    (mean_transition hiid hr hd ht hm).zero.mpr (middle_limits.2.1.comp hs)⟩

/-- Uniform in the data. The posterior odds of the latent model
relative to the direct model go to zero even on unlikely records. -/
theorem odds_small (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Fin n → Bool,
      middle (scale D n) * ProductModel.factor (likelihood (D n) a) < ε := by
  have hs := scale_atTop_iff.mpr ht
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    hs.eventually (eventually_gt_atTop 1),
    (middle_limits.2.2.comp hs).eventually (gt_mem_nhds hε)] with n hn hn' he a
  have hb := factor_ceiling (hd n) hn a
  have hp := (ProductModel.factor_pos (continuous_likelihood (D n) a) (likelihood_pos (D n) a))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hb, hp]) (middle_pos hn').le).trans_lt he

end Rati.SLT.DiscountProbe.Atom
