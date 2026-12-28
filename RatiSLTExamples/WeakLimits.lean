/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WeakDesign
import RatiSLTExamples.Schedules
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Prior limits for rapidly vanishing mismatch

For a fresh batch with α > 1 / 2 the posterior second moment of the
reward converges to 1 / 3 in both models. A cumulative design can retain
information even if its strength stays bounded.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open ProbeRates MeasureTheory Filter SingularLearningTheory
open scoped ENNReal Topology

theorem box_volume : volume box = 4 := by
  change (Measure.pi fun _ : Fin 2 => volume) box = 4
  rw [box, Measure.pi_pi]
  norm_num [Fin.prod_univ_two, Real.volume_Icc]

theorem box_integral_coord (h : ℝ → ℝ) :
    (∫ w in box, h (w 0)) = (∫ x in Set.Icc (-1 : ℝ) 1, h x) * 2 := by
  let F : Fin 2 → ℝ → ℝ := ![h, fun _ => 1]
  have hi := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 =>
    volume.restrict (Set.Icc (-1 : ℝ) 1)) F
  rw [← Measure.restrict_pi_pi (fun _ : Fin 2 => (volume : Measure ℝ))
    (fun _ => Set.Icc (-1 : ℝ) 1)] at hi
  norm_num [Fin.prod_univ_two, F, Matrix.cons_val_one, setIntegral_const, Real.volume_Icc,
    Measure.real] at hi
  change (∫ w in box, h (w 0) ∂Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) = _
  simpa [box] using hi

theorem square_prior_mean :
    posteriorMean volume box (fun w => w 0 ^ 2) (fun _ => 1) = 1 / 3 := by
  simp only [posteriorMean, mul_one]
  rw [box_integral_coord (fun x => x ^ 2), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num [setIntegral_const, Measure.real, box_volume]

theorem batch_strength_vanishes {α : ℝ} (ha : 1 / 2 < α) :
    Tendsto (fun n => strength (batch (decay α) n)) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_atTop (show 0 < 2 * α - 1 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [strength_batch_decay _ hn, ← neg_sub (2 * α) 1, Real.rpow_neg (by positivity)]
  rfl

theorem square_mem_unit (w : W) (hw : w ∈ box) : w 0 ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le hw 0) 2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

/-- Vanishing total strength induces the uniform-prior limit in both models. -/
theorem square_prior_limits (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (hB : Tendsto (fun n => strength (D n)) atTop (𝓝 0)) :
    TendstoInMeasure P (knownCost D Xs) atTop (fun _ => 1 / 3) ∧
    TendstoInMeasure P (latentCost D Xs) atTop (fun _ => 1 / 3) := by
  rw [← square_prior_mean]
  have h (f : W → ℝ) (hf : Measurable f) (hb : ∀ w ∈ box, |f w| ≤ 1) :=
    designCost_prior_limit (μ := volume) box_measurable (by simp [box_volume])
      (by simp [box_volume]) (by fun_prop) square_mem_unit hf hb (by simp : |(0:ℝ)| ≤ 1)
      hd (fair_sample hiid D) hB
  exact ⟨h (fun w => w 0) (by fun_prop) (fun _ hw => abs_coord_le hw 0),
    h (fun w => w 0 * w 1) (by fun_prop) (fun _ hw => abs_prod_le hw)⟩

theorem supercritical_batch_limits (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    {α : ℝ} (ha : 1 / 2 < α) :
    TendstoInMeasure P (knownCost (batch (decay α)) Xs) atTop (fun _ => 1 / 3) ∧
    TendstoInMeasure P (latentCost (batch (decay α)) Xs) atTop (fun _ => 1 / 3) :=
  square_prior_limits hiid (batch_bounded (by linarith)) (batch_strength_vanishes ha)

end Rati.SLT.DiscountProbe
