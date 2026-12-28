/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LatentLimit
import RatiSLT.ProductGap
import RatiSLT.ModelEffectProfile
import RatiSLT.LocalDecision

/-! # A common error bound for the relative change in risk

The null weight r and the latent weight ρ can be chosen separately
on every record. Neither appears in the error bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology

variable {ι Ω : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool} {r ρ q z : ℝ}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → Bool}

def relative (d : ι → ℝ) (a : ι → Bool) (r ρ : ℝ) :=
  ModelEffect.change (withNull r 0 (likelihood d a)) (withNull r ρ (likelihood d a))

def fraction (q z : ℝ) := ModelEffect.fraction q (1 + z ^ 2)

theorem fraction_mem (hq : 0 ≤ q) (z : ℝ) : fraction q z ∈ Icc (0 : ℝ) 1 :=
  ModelEffect.fraction_mem hq (by positivity)

def majorError (d : ι → ℝ) (a : ι → Bool) :=
  (1 + latentConstant + Real.log (time d)) * directCost (likelihood d a) +
    |time d * directCost (likelihood d a) - (1 + tilt d a ^ 2)|

theorem relative_error (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    |relative d a r ρ - fraction (time d * ρ) (tilt d a)| ≤ majorError d a := by
  let D := directCost (likelihood d a)
  have hp : 0 < D := directCost_pos (continuous_likelihood d a) (likelihood_pos d a)
  have ht := time_pos d
  have he : ModelEffect.fraction ρ D = ModelEffect.fraction (time d * ρ) (time d * D) := by
    rw [ModelEffect.fraction, ModelEffect.fraction, mul_left_comm (2 : ℝ) (time d),
      ← mul_add, mul_div_mul_left _ _ ht.ne']
  refine (abs_sub_le _ (ModelEffect.fraction ρ D) _).trans (add_le_add ?_ ?_)
  · have hb := probe_gap hd a hr hρ
    have h : 1 + latentConstant + Real.log (time d) =
        2 + Real.log (2 + strength d) + 4 * Real.exp (1 / 2) := by
      unfold latentConstant time
      ring
    rw [h]
    exact hb
  rw [he, fraction]
  have hm : 0 < 1 + tilt d a ^ 2 := by positivity
  refine (ModelEffect.fraction_difference (mul_pos ht hp) hm (mul_nonneg ht.le hρ)).trans ?_
  rw [one_sub_div hm.ne', abs_div, abs_of_pos hm, abs_sub_comm]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

def meanError (t : ℝ) := ((1 + latentConstant + Real.log t) * (2 + meanConstant) +
  64 * errorCoeff * Real.sqrt 2) / t

theorem meanError_zero : Tendsto meanError atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.mul_const (2 + meanConstant)).add
    ((tendsto_const_nhds (x :=
      (1 + latentConstant) * (2 + meanConstant) + 64 * errorCoeff * Real.sqrt 2)).div_atTop
      tendsto_id)
  rw [zero_mul, zero_add] at h
  refine h.congr fun t => ?_
  simp only [id_eq, meanError]
  ring

theorem major_mean [DecidableEq ι] (hd : ∀ i, |d i| ≤ 1) :
    (probeChannel d 0).expect (majorError d) ≤ meanError (time d) := by
  have hp : 0 ≤ 1 + latentConstant + Real.log (time d) :=
    add_nonneg (add_nonneg zero_le_one (zero_le_one.trans latentConstant_one)) (log_pos d).le
  unfold majorError meanError
  rw [ProbDist.expect_add, ProbDist.expect_const_mul, le_div_iff₀ (time_pos d)]
  linarith only [mul_le_mul_of_nonneg_left (direct_mean_upper hd) hp, mean_absolute hd]


variable {R S : Ω → ℝ} {Z : Ω → ℝ}

theorem integrable_fraction (hs : Measurable S) (hs' : ∀ ω, 0 ≤ S ω) (hz : Measurable Z) :
    Integrable (fun ω => fraction (S ω) (Z ω)) P := by
  refine (integrable_const (μ := P) (1 : ℝ)).mono'
    (show Measurable (fun ω => fraction (S ω) (Z ω)) by
      unfold fraction ModelEffect.fraction
      fun_prop).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  obtain ⟨hl, hu⟩ := fraction_mem (hs' ω) (Z ω)
  rw [Real.norm_eq_abs, abs_of_nonneg hl]
  exact hu

theorem relative_L1 (hx : IsProbeSample P d 0 X) (hd : ∀ i, |d i| ≤ 1)
    (hr : Measurable R) (hr' : ∀ ω, 0 ≤ R ω) (hs : Measurable S) (hs' : ∀ ω, 0 ≤ S ω) :
    let I := fun ω => relative d (fun i => X i ω) (R ω) (S ω)
    let F := fun ω => fraction (time d * S ω) (tilt d (fun i => X i ω))
    Integrable I P ∧ (∫ ω, |I ω - F ω| ∂P) ≤ meanError (time d) ∧
      |(∫ ω, I ω ∂P) - ∫ ω, F ω ∂P| ≤ meanError (time d) := by
  classical
  intro I F
  have hm := (measurable_of_finite (tilt d)).comp hx.joint_law.measurable
  have hF : Integrable F P := integrable_fraction (measurable_const.mul hs)
    (fun ω => mul_nonneg (time_pos _).le (hs' ω)) hm
  have hI : Measurable I := measurable_const.sub
    ((measurable_cost hx hr measurable_const).div (measurable_cost hx hr hs))
  have h₀ : Integrable (fun ω => majorError d (fun i => X i ω)) P :=
    hx.joint_law.integrable_comp_of_integrable (g := majorError d) Integrable.of_finite
  have hb : ∀ ω, |I ω - F ω| ≤ majorError d (fun i => X i ω) :=
    fun ω => relative_error hd _ (hr' ω) (hs' ω)
  have hi : Integrable (fun ω => I ω - F ω) P := h₀.mono'
    (hI.aestronglyMeasurable.sub hF.aestronglyMeasurable)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have h : Integrable I P := by
    simpa only [show (fun ω => I ω - F ω) + F = I by ext; simp] using hi.add hF
  have huv := (integral_mono hi.abs h₀ hb).trans
    ((hx.integral_joint (majorError d)).trans_le (major_mean hd))
  refine ⟨h, huv, ?_⟩
  rw [← integral_sub h hF]
  exact (abs_integral_le_integral_abs).trans huv

end Rati.SLT.DiscountProbe.Local
