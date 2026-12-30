/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationMean

/-! # Perturbing a prior by a fixed fraction

The fraction of redistributed mass bounds every change in
event probability and predictive total variation. The two priors
need not have the same null sets.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology
variable {W : Type*} [MeasurableSpace W] (ρ σ : ProbabilityMeasure W) (t : unitInterval)

def priorMix :=
  populationMix ρ σ (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem priorMix_value (s : Set W) :
    (priorMix ρ σ t : Measure W).real s =
      (1 - t.val) * (ρ : Measure W).real s +
        t.val * (σ : Measure W).real s := by
  let π : Measure W := ρ
  let ν : Measure W := σ
  change (ENNReal.ofReal (1 - t.val) • π + ENNReal.ofReal t.val • ν : Measure W).real s = _
  rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2), ENNReal.toReal_ofReal t.property.1]
  rfl

theorem priorMix_close (s : Set W) :
    |(priorMix ρ σ t : Measure W).real s - (ρ : Measure W).real s| ≤ t.val := by
  have hu (σ : ProbabilityMeasure W) : (σ : Measure W).real s ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [priorMix_value, show ∀ a b : ℝ, (1 - t.val) * a + t.val * b - a =
    t.val * (b - a) from fun a b => by ring, abs_mul, abs_of_nonneg t.property.1]
  refine mul_le_of_le_one_right t.property.1 ?_
  rw [abs_le]
  obtain ⟨a, b⟩ := hu ρ
  obtain ⟨c, d⟩ := hu σ
  constructor <;> linarith

theorem priorMix_integral {g : W → ℝ}
    (h : ∀ σ : ProbabilityMeasure W, Integrable g (σ : Measure W)) :
    (∫ w, g w ∂(priorMix ρ σ t : Measure W)) =
      (1 - t.val) * (∫ w, g w ∂(ρ : Measure W)) +
        t.val * (∫ w, g w ∂(σ : Measure W)) :=
  populationMean_mix _ _ _ _ _ (h _) (h _)

theorem priorMix_predictive {A : Type*} [Fintype A] (P : LawFamily W A) :
    tvDist (P.average (priorMix ρ σ t : Measure W))
      (P.average (ρ : Measure W)) ≤ t.val := by
  let u := P.average (σ : Measure W)
  let v := P.average (ρ : Measure W)
  have he (y) : P.average (priorMix ρ σ t : Measure W) y - v y = t.val * (u y - v y) := by
    rw [P.average_apply, priorMix_integral ρ σ t
      (fun σ => P.integrable (σ : Measure W) y)]
    change (1 - t.val) * v y + t.val * u y - v y = _
    ring
  change tvDist _ v ≤ _
  simp only [tvDist, he, abs_mul, abs_of_nonneg t.property.1, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right t.property.1 (tvDist_le_one u v)

theorem priorMix_map {V : Type*} [MeasurableSpace V] {g : W → V} (hg : Measurable g)
    (h : (ρ : Measure W).map g = (σ : Measure W).map g) :
    (priorMix ρ σ t : Measure W).map g = (σ : Measure W).map g := by
  change (ENNReal.ofReal (1 - t.val) • (ρ : Measure W) +
    ENNReal.ofReal t.val • (σ : Measure W)).map g = _
  rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
    Measure.map_smul _ hg.aemeasurable, h, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr t.property.2) t.property.1, sub_add_cancel,
    ENNReal.ofReal_one, one_smul]

end Rati.SLT.LawFamily
