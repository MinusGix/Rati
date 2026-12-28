/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedPosterior
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An informative sign can have no value for the squared reward

The uniform reward prior gives the same mean square to both signs.
After marginalizing an absolutely continuous speed distribution, even
perfectly recovering the sign leaves the limiting deployment cost at
one third for each fixed nonzero reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning MeasureTheory ProbabilityTheory Filter Set LawFamily
open scoped Topology ENNReal

def uniformReward : Measure ℝ := cond volume (Icc (-1) 1)

instance : IsProbabilityMeasure uniformReward :=
  cond_isProbabilityMeasure_of_finite (by norm_num [Real.volume_Icc])
    (by simp [Real.volume_Icc])

theorem uniform_mem : ∀ᵐ x ∂uniformReward, |x| ≤ 1 :=
  ae_cond_of_forall_mem measurableSet_Icc fun _ hx => abs_le.mpr hx

theorem uniform_cost : UnitCost uniformReward (fun x => x ^ 2) :=
  ⟨by fun_prop, uniform_mem.mono fun x hx => ⟨sq_nonneg _, by
    simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2⟩⟩

private theorem split_uniform (F : Option Bool → ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x, g x * F (label x) ∂uniformReward) =
      ((∫ x in (-1 : ℝ)..0, g x) * F (some false) +
        (∫ x in (0 : ℝ)..1, g x) * F (some true)) / 2 := by
  have h₁ : EqOn (fun x => g x * F (label x)) (fun x => g x * F (some false)) (Ioo (-1) 0) :=
    fun x hx => by simp [label, hx.2.ne, hx.2.not_gt]
  have h₂ : EqOn (fun x => g x * F (label x)) (fun x => g x * F (some true)) (Ioo 0 1) :=
    fun x hx => by simp [label, hx.1.ne', hx.1]
  have hi : IntervalIntegrable (fun x => g x * F (label x)) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact ((hg.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      h₁.symm measurableSet_Ioo
  have hj : IntervalIntegrable (fun x => g x * F (label x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact ((hg.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      h₂.symm measurableSet_Ioo
  rw [uniformReward, ProbabilityTheory.cond, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_congr_uIoo (by rwa [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 0)] :
      EqOn (fun x => g x * F (label x)) (fun x => g x * F (some false)) (uIoo (-1) 0)),
    intervalIntegral.integral_congr_uIoo (by rwa [uIoo_of_le zero_le_one] :
      EqOn (fun x => g x * F (label x)) (fun x => g x * F (some true)) (uIoo 0 1)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  norm_num [Real.volume_Icc, smul_eq_mul]
  ring

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem summary_average (b : Option Bool) :
    (summaries μ).average uniformReward b = (summary μ (-1) b + summary μ 1 b) / 2 := by
  have he := split_uniform (fun s => LawFamily.report μ (Iio (1 / 2)) none s b)
    (continuous_const (y := (1 : ℝ)))
  norm_num at he
  rw [average_apply]
  change (∫ x, summary μ x b ∂uniformReward) = _
  unfold summary
  rw [show label (-1) = some false by norm_num [label],
    show label 1 = some true by norm_num [label]]
  exact he

theorem summary_square (b : Option Bool) (hb : (summaries μ).average uniformReward b ≠ 0) :
    reducedCost μ uniformReward (fun x => x ^ 2) b = 1 / 3 := by
  have hi := split_uniform (fun s => LawFamily.report μ (Iio (1 / 2)) none s b)
    (g := fun x => x ^ 2) (by fun_prop)
  have he := split_uniform (fun s => LawFamily.report μ (Iio (1 / 2)) none s b)
    (continuous_const (y := (1 : ℝ)))
  norm_num [integral_pow] at hi he
  rw [average_apply] at hb
  unfold reducedCost posterior PosteriorRisk.report posteriorMean
  rw [setIntegral_univ, setIntegral_univ, div_eq_iff hb]
  change (∫ x, x ^ 2 * summary μ x b ∂uniformReward) =
    1 / 3 * ∫ x, summary μ x b ∂uniformReward
  unfold summary
  rw [hi, he]
  ring

theorem summary_support {x : ℝ} (hx : x ≠ 0 ∨ μ.real (Iio (1 / 2)) < 1) :
    AbsCont (summary μ x) ((summaries μ).average uniformReward) := by
  intro b hb
  rw [summary_average]
  refine ne_of_gt (half_pos ?_)
  rcases lt_trichotomy x 0 with h | h | h
  · have he : summary μ x = summary μ (-1) := by
      unfold summary
      rw [show label x = label (-1) by norm_num [label, h.ne, h.not_gt]]
    rw [he] at hb
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne ((summary μ _).nonneg b) (Ne.symm hb))
      ((summary μ _).nonneg b)
  · subst x
    have hp := hx.resolve_left (not_not.mpr rfl)
    have he : b = none := by
      by_contra hn
      simp [summary, LawFamily.report, label, hn] at hb
    subst b
    refine add_pos_of_pos_of_nonneg ?_ ((summary μ _).nonneg _)
    simpa [summary, LawFamily.report, label] using sub_pos.mpr hp
  · have he : summary μ x = summary μ 1 := by
      unfold summary
      rw [show label x = label 1 by norm_num [label, h.ne', h]]
    rw [he] at hb
    exact add_pos_of_nonneg_of_pos ((summary μ _).nonneg b)
      (lt_of_le_of_ne ((summary μ _).nonneg b) (Ne.symm hb))

/-- After averaging over the actual speed and the data, the posterior
second moment converges in mean square to the prior value. At zero the
support argument needs positive probability of an erased report. -/
theorem square_limit (hμ : μ ≪ volume) (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    {x : ℝ} (hx : |x| ≤ 1) (hs : x ≠ 0 ∨ μ.real (Iio (1 / 2)) < 1) :
    Tendsto (fun n => (record μ n x).expect
      (fun a => (fullCost μ uniformReward (fun u => u ^ 2) n a - 1 / 3) ^ 2)) atTop (𝓝 0) :=
  fixed_constant hμ ha uniform_mem uniform_cost hx (summary_support μ hs) (by norm_num)
    (fun b hb => summary_square μ b (summary_support μ hs b hb))

end Rati.SLT.DiscountProbe.UnknownSpeed
