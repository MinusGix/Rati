/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GeometricLimits
import RatiSLT.PopulationMean

/-! # Small changes to weights on the same countable list of priors

Any fraction strictly below one can be redistributed without
changing the null sets of a geometric mixture. This fraction
bounds the change of every prior event and the total variation
of the prior predictive distribution for any finite experiment.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory ProbabilityTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {x : W}
    (ρ : ℕ → ProbabilityMeasure W)
    (f : ℕ → ℕ) (t : unitInterval)

def reweighted : ProbabilityMeasure W :=
  populationMix (geometricMixture ρ) (geometricMixture (ρ ∘ f))
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem reweighted_ac (ht : t.val < 1) :
    ((reweighted ρ f t : Measure W) ≪ (geometricMixture ρ : Measure W)) ∧
    ((geometricMixture ρ : Measure W) ≪ (reweighted ρ f t : Measure W)) := by
  refine ⟨Measure.AbsolutelyContinuous.add_left (Measure.smul_absolutelyContinuous)
    ((geometric_ac (ρ ∘ f) (fun j => component_ac ρ (f j))).smul_left _), ?_⟩
  exact (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne').add_right _

theorem reweighted_value (s : Set W) :
    (reweighted ρ f t : Measure W).real s =
      (1 - t.val) * (geometricMixture ρ : Measure W).real s +
        t.val * (geometricMixture (ρ ∘ f) : Measure W).real s := by
  let π : Measure W := geometricMixture ρ
  let ν : Measure W := geometricMixture (ρ ∘ f)
  change (ENNReal.ofReal (1 - t.val) • π + ENNReal.ofReal t.val • ν : Measure W).real s = _
  rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2), ENNReal.toReal_ofReal t.property.1]
  rfl

theorem reweighted_event {s : Set W} (hs : MeasurableSet s) {p : ℝ}
    (hp : ∀ j, (ρ j : Measure W).real s = p) :
    (reweighted ρ f t : Measure W).real s = p := by
  rw [reweighted_value, geometric_event ρ hs hp, geometric_event (ρ ∘ f) hs (fun j => hp (f j))]
  ring

theorem reweighted_close (s : Set W) :
    |(reweighted ρ f t : Measure W).real s - (geometricMixture ρ : Measure W).real s| ≤ t.val := by
  have hu (σ : ProbabilityMeasure W) : (σ : Measure W).real s ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [reweighted_value, show ∀ a b : ℝ, (1 - t.val) * a + t.val * b - a =
    t.val * (b - a) from fun a b => by ring, abs_mul, abs_of_nonneg t.property.1]
  refine mul_le_of_le_one_right t.property.1 ?_
  rw [abs_le]
  obtain ⟨a, b⟩ := hu (geometricMixture ρ)
  obtain ⟨c, d⟩ := hu (geometricMixture (ρ ∘ f))
  constructor <;> linarith

theorem reweighted_integral {g : W → ℝ}
    (h : ∀ σ : ProbabilityMeasure W, Integrable g (σ : Measure W)) :
    (∫ w, g w ∂(reweighted ρ f t : Measure W)) =
      (1 - t.val) * (∫ w, g w ∂(geometricMixture ρ : Measure W)) +
        t.val * (∫ w, g w ∂(geometricMixture (ρ ∘ f) : Measure W)) :=
  populationMean_mix _ _ _ _ _ (h _) (h _)

theorem reweighted_predictive {A : Type*} [Fintype A] (P : LawFamily W A) :
    tvDist (P.average (reweighted ρ f t : Measure W))
      (P.average (geometricMixture ρ : Measure W)) ≤ t.val := by
  let u := P.average (geometricMixture (ρ ∘ f) : Measure W)
  let v := P.average (geometricMixture ρ : Measure W)
  have he (y) : P.average (reweighted ρ f t : Measure W) y - v y = t.val * (u y - v y) := by
    rw [P.average_apply, reweighted_integral ρ f t
      (fun σ => P.integrable (σ : Measure W) y)]
    change (1 - t.val) * v y + t.val * u y - v y = _
    ring
  change tvDist _ v ≤ _
  simp only [tvDist, he, abs_mul, abs_of_nonneg t.property.1, ← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right t.property.1 (tvDist_le_one u v)

end Rati.SLT.LawFamily
