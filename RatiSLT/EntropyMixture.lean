/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EntropyEnvelope
import RatiSLT.PriorSegment

/-! # Relative entropy along a segment of priors

Moving a fraction t of a reference prior toward a fixed alternative
costs at most t times the original KL divergence. In the other
direction the retained fraction alone suffices for an upper bound.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W : Type*} [MeasurableSpace W] {ρ σ : ProbabilityMeasure W} {t : unitInterval}

theorem priorMix_ac (ha : (σ : Measure W) ≪ (ρ : Measure W)) (t : unitInterval) :
    (priorMix ρ σ t : Measure W) ≪ (ρ : Measure W) :=
  Measure.AbsolutelyContinuous.add_left Measure.smul_absolutelyContinuous (ha.smul_left _)

theorem priorMix_deriv (ρ σ : ProbabilityMeasure W) (t : unitInterval) :
    ∀ᵐ w ∂(ρ : Measure W), ((priorMix ρ σ t : Measure W).rnDeriv (ρ : Measure W) w).toReal =
      (1 - t.val) + t.val * ((σ : Measure W).rnDeriv (ρ : Measure W) w).toReal := by
  let μ := (ρ : Measure W)
  let ν := (σ : Measure W)
  let a := ENNReal.ofReal (1 - t.val)
  let b := ENNReal.ofReal t.val
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hb : b ≠ ∞ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (a • μ) := ⟨by simpa using ha.lt_top⟩
  have : IsFiniteMeasure (b • ν) := ⟨by simpa using hb.lt_top⟩
  filter_upwards [Measure.rnDeriv_add (a • μ) (b • ν) μ,
    Measure.rnDeriv_smul_left_of_ne_top μ μ ha, Measure.rnDeriv_smul_left_of_ne_top ν μ hb,
    Measure.rnDeriv_self μ, Measure.rnDeriv_lt_top ν μ] with w hadd hμ hν hs ht
  change ((a • μ + b • ν : Measure W).rnDeriv μ w).toReal = _
  rw [hadd, Pi.add_apply, hμ, hν, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hs, mul_one, ENNReal.toReal_add ha (ENNReal.mul_ne_top hb ht.ne), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2), ENNReal.toReal_ofReal t.property.1]

theorem priorMix_kl (ha : (σ : Measure W) ≪ (ρ : Measure W)) (t : unitInterval) :
    InformationTheory.klDiv (priorMix ρ σ t : Measure W) (ρ : Measure W) ≤
      ENNReal.ofReal t.val * InformationTheory.klDiv (σ : Measure W) (ρ : Measure W) := by
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac (priorMix_ac ha t),
    InformationTheory.klDiv_eq_lintegral_klFun_of_ac ha, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [priorMix_deriv ρ σ t] with w hw
  rw [hw, ← ENNReal.ofReal_mul t.property.1]
  apply ENNReal.ofReal_le_ofReal
  have he := InformationTheory.convexOn_klFun.2 (mem_Ici.mpr zero_le_one)
    (mem_Ici.mpr (ENNReal.toReal_nonneg (a := (σ : Measure W).rnDeriv (ρ : Measure W) w)))
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  simpa only [smul_eq_mul, mul_one, InformationTheory.klFun_one, mul_zero, zero_add] using he

theorem kl_priorMix (ρ σ : ProbabilityMeasure W) (ht : t.val < 1) :
    InformationTheory.klDiv (ρ : Measure W) (priorMix ρ σ t : Measure W) ≠ ∞ ∧
    (InformationTheory.klDiv (ρ : Measure W) (priorMix ρ σ t : Measure W)).toReal ≤
      -log (1 - t.val) :=
  kl_fraction_bound (sub_pos.mpr ht) (Measure.le_add_right le_rfl)

end Rati.SLT.LawFamily
