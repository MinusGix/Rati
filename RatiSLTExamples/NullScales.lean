/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.NullChoice
import RatiSLT.SpikeDesign

/-! # The two odds scales, on a record and in the mean -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ r : ℝ}
  {R : ℕ → ℝ} {Z : ℕ → Ω → ℝ}

def meanScale (t : ℝ) := Real.log t / t

theorem ceiling_negligible :
    Tendsto (fun t => (1 + 2 * ceiling t) * t⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun t => (1 + 2 * ceiling t) * meanScale t) atTop (𝓝 0) := by
  let C := 1 + 2 * Real.exp (1 / 2)
  have he := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have he' := (isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero
  simp only [Real.rpow_one, Real.rpow_two] at he'
  constructor
  · have ht := (tendsto_const_nhds.div_atTop (a := C) tendsto_id).add he
    rw [add_zero] at ht
    refine ht.congr fun t => ?_
    simp only [ceiling, C, id_eq, div_eq_mul_inv]
    ring
  · have ht := (he.const_mul C).add he'
    rw [mul_zero, add_zero] at ht
    refine ht.congr fun t => ?_
    simp only [ceiling, C, id_eq, meanScale, div_eq_mul_inv]
    ring

theorem record_order (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1) :
    HasRateInProbability P (fun n ω => baseCost r D Xs n ω / mass r D Xs n ω)
      (fun n => (scale D n)⁻¹) := by
  simp_rw [base_div_mass hr]
  exact knownCost_rate hiid hd

theorem mean_order (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1) :
    (fun n => (∫ ω, baseCost r D Xs n ω ∂P) / ∫ ω, mass r D Xs n ω ∂P) =Θ[atTop]
      (fun n => meanScale (scale D n)) := by
  have h := (base_rates hiid hr hd).simple.2.div (mass_rates hiid hr hd).simple.2
  refine h.trans_eventuallyEq (Eventually.of_forall fun n => ?_)
  have ht : 1 < scale D n := by unfold scale; have := strength_nonneg (D n); linarith
  have hp := div_pos (Real.log_pos ht) (zero_lt_one.trans ht)
  dsimp only
  rw [← Real.rpow_sub hp, show (3 : ℝ) / 2 - 1 / 2 = 1 by norm_num, Real.rpow_one]
  rfl

theorem mean_bounds (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) {n : ℕ} (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n)) (hρ : 0 ≤ ρ) :
    ModelEffect.Bounds (∫ ω, baseCost r D Xs n ω ∂P) (∫ ω, assessment r D Xs n ρ ω ∂P)
      (∫ ω, mass r D Xs n ω ∂P) ρ (ceiling (scale D n)) := by
  have hm := (fair_sample hiid D n).joint_law
  have hi (f : (ℝ → ℝ) → ℝ) : Integrable (fun ω => f (record D Xs n ω)) P :=
    hm.integrable_comp_of_integrable (g := fun a => f (likelihood (D n) a)) Integrable.of_finite
  exact ModelEffect.Bounds.integral (bounds hr hd ht hρ Xs) (hi (ProductModel.withNull r 0))
    (hi (ProductModel.withNull r ρ)) (hi (ProductModel.slab r))

end Rati.SLT.DiscountProbe.Atom
