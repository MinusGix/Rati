/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EffectAverage
import RatiSLTExamples.RecordProfile
import RatiSLTExamples.MeanProfile
import RatiSLTExamples.HistoryModels

/-! # Two ways of averaging the same change in posterior cost

At the critical latent weight, the relative change in the means
vanishes while the mean relative change stays strictly positive.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set ProbeRates
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r c : ℝ} {R : ℕ → ℝ}

theorem latent_square {F : ℝ → ℝ} (hF : Continuous F) :
    posteriorMean volume box (fun w => w 0 ^ 2) (fun w => F (w 0 * w 1)) =
      ProductModel.latentCost F := by
  rw [ProductModel.latentCost, Ages.latent_integral hF (by fun_prop),
    Ages.latent_integral hF (g := 1) continuous_const,
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [Pi.one_apply, one_mul, posteriorMean]

omit [IsProbabilityMeasure P] in
theorem mean_limits (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => scale D n * ∫ ω, knownCost D Xs n ω ∂P) atTop (𝓝 2) ∧
      Tendsto (fun n => Real.log (scale D n) * ∫ ω, latentCost D Xs n ω ∂P) atTop (𝓝 1) := by
  constructor
  · refine (Local.direct_mean_limit hd ht).congr fun n => ?_
    rw [← (fair_sample hiid D n).integral_joint]
    exact congrArg (fun x => scale D n * x) (integral_congr_ae (ae_of_all _ fun ω =>
      (direct_square (continuous_likelihood _ _)).symm))
  refine (Local.latent_mean_limit hd ht).congr fun n => ?_
  rw [← (fair_sample hiid D n).integral_joint]
  exact congrArg (fun x => Real.log (scale D n) * x) (integral_congr_ae (ae_of_all _ fun ω =>
    (latent_square (continuous_likelihood _ _)).symm))

theorem effect_calibration (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) (hr : 0 ≤ r) :
    let V := fun n => ∫ ω, effect r D Xs n (R n) ω ∂P
    let q := fun n => scale D n * R n
    (∀ c ≥ 0, Tendsto V atTop (𝓝 (Local.gaussianEffect c)) ↔ Tendsto q atTop (𝓝 c)) ∧
      (Tendsto V atTop (𝓝 1) ↔ Tendsto q atTop atTop) :=
  Local.relativeMean_calibration (fair_sample hiid D) hd ht (R := fun _ _ => r)
    (fun _ => measurable_const) (Eventually.of_forall fun _ _ => hr) hR

theorem effect_contrast (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) (hc : 0 < c)
    (h₁ : Tendsto (fun n => scale D n * R n) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ ω, effect r D Xs n (R n) ω ∂P) atTop (𝓝 (Local.gaussianEffect c)) ∧
      Local.gaussianEffect c ∈ Ioo (c / (4 + c)) (c / (2 + c)) ∧
      Tendsto (fun n => meanEffect P r D Xs n (R n)) atTop (𝓝 0) :=
  ⟨((effect_calibration hiid hd ht hR hr.le).1 c hc.le).mpr h₁,
    ⟨Local.gaussianEffect_lower hc, Local.gaussianEffect_upper hc⟩,
    critical_mean hiid hr hd ht hR h₁⟩

end Rati.SLT.DiscountProbe.Atom
