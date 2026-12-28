/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionLimit
import RatiSLT.LocalMass

/-! # The selection curve in the limiting Gaussian experiment -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


def normalEvidence (z : ℝ) := mass z / 2

def normalRisk (z : ℝ) := 1 + z ^ 2

def normalSelected := Selection.mean (gaussianReal 0 1) normalEvidence normalRisk

theorem normalEvidence_pos (z : ℝ) : 0 < normalEvidence z := half_pos (mass_pos _)

theorem normalEvidence_continuous : Continuous normalEvidence := continuous_mass.div_const 2

theorem normalRisk_integrable : Integrable normalRisk (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).add ((memLp_id_gaussianReal' 2 (by simp)).integrable_sq)

theorem normalSelected_zero : normalSelected 0 = 2 := by
  have hi : Integrable (fun z => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  rw [normalSelected, Selection.mean_zero _ normalEvidence_pos]
  unfold normalRisk
  rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul, normal_second]
  norm_num

theorem normalSelected_continuous : ContinuousOn normalSelected (Ici 0) :=
  Selection.mean_continuous normalEvidence_continuous.measurable normalEvidence_pos
    normalRisk_integrable

theorem normalSelected_strict : StrictMonoOn normalSelected (Ici 0) := by
  refine Selection.mean_strict normalEvidence_continuous.measurable normalEvidence_pos
    normalRisk_integrable (fun x y h => ?_) ?_
  · unfold normalEvidence mass
    unfold normalRisk at h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by linarith only [h])) (by positivity)) zero_lt_two
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine ae_of_all _ fun x => ?_
  filter_upwards [Measure.ae_ne _ x, Measure.ae_ne _ (-x)] with y hy hy'
  exact fun he => (not_or.mpr ⟨hy, hy'⟩) (sq_eq_sq_iff_eq_or_eq_neg.mp
    (add_left_cancel (show 1 + y ^ 2 = 1 + x ^ 2 from he.symm)))

theorem normalEvidence_cancel (z : ℝ) :
    gaussianPDFReal 0 1 z * normalEvidence z = 1 / 2 := by
  unfold gaussianPDFReal normalEvidence mass
  simp only [NNReal.coe_one, mul_one, sub_zero, ← mul_div_assoc]
  rw [mul_mul_mul_comm, inv_mul_cancel₀ (by positivity), one_mul, ← Real.exp_add]
  ring_nf
  simp

theorem normalEvidence_infinite : ¬ Integrable normalEvidence (gaussianReal 0 1) := by
  intro hi
  have he : 0 < ∫ z, normalEvidence z ∂gaussianReal 0 1 := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (normalEvidence_pos z).le) hi,
      show Function.support normalEvidence = univ from
        eq_univ_of_forall fun z => (normalEvidence_pos z).ne', measure_univ]
    exact zero_lt_one
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
  simp [smul_eq_mul, normalEvidence_cancel, Measure.real] at he

theorem normalSelected_top : Tendsto normalSelected atTop atTop := by
  refine Selection.mean_top normalEvidence_continuous.measurable normalEvidence_pos
    normalEvidence_infinite normalRisk_integrable (fun x => by unfold normalRisk; positivity)
    (fun b => ⟨Real.sqrt (2 * Real.pi) * Real.exp (b / 2) / 2, by positivity, fun z hz => ?_⟩)
  unfold normalEvidence mass
  unfold normalRisk at hz
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hz])) (by positivity)) zero_le_two

end Rati.SLT.DiscountProbe.Local
