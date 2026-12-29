/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RandomReport
import RatiSLT.PopulationAnchors
import RatiSLT.PosteriorSimulation

/-! # Adding a common population component is a channel

Independently for each person, keep the record or replace it
with a newly generated record from one of the anchor types. This
simulates the experiment on the perturbed population without
knowing the original population.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {E W Y : Type*} [MeasurableSpace E] [MeasurableSpace W] [Fintype Y]
    {μ : Measure E} {π ρ : ProbabilityMeasure W} {f g : E → W}
variable [MeasurableSingletonClass W] {k : ℕ}
    (P : LawFamily W Y) (a : Fin k → W) (s : Fin k → ℝ)

def anchorChannel [DecidableEq Y] : Channel Y Y ℝ where
  kernel x :=
    { prob := fun y => (anchorMass s)⁻¹ *
        (ProbDist.dirac (R := ℝ) x y + ∑ j, P.law (a j) y * Real.exp (s j))
      nonneg := fun y => mul_nonneg (inv_pos.mpr (anchorMass_pos _)).le
        (add_nonneg ((ProbDist.dirac x).nonneg y)
          (Finset.sum_nonneg fun _ _ => mul_nonneg ((P.law _).nonneg _) (Real.exp_pos _).le))
      sum_eq_one := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ProbDist.sum_eq_one, Finset.sum_comm]
        simp_rw [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]
        exact inv_mul_cancel₀ (anchorMass_pos s).ne' }

theorem anchorChannel_apply [DecidableEq Y] (π : ProbabilityMeasure W) :
    (P.population π).bind (P.anchorChannel a s).kernel = P.population (anchored a π s) := by
  ext y
  let u := ∑ j, P.law (a j) y * Real.exp (s j)
  change (P.population π).expect
    (fun x => (anchorMass s)⁻¹ * (ProbDist.dirac (R := ℝ) x y + u)) =
    populationMean (fun w => P.law w y) (anchored a π s)
  rw [ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_const,
    populationMean_anchored _ _ _ (P.integrable _ _)]
  have hh : (P.population π).expect (fun x => ProbDist.dirac (R := ℝ) x y) =
      P.population π y := by
    simp [ProbDist.expect, ProbDist.dirac, mul_ite]
  rw [hh]
  rfl

theorem anchored_tv (π ρ : ProbabilityMeasure W) (n : ℕ) :
    tvDist ((P.population (anchored a π s)).iid n) ((P.population (anchored a ρ s)).iid n) ≤
      tvDist ((P.population π).iid n) ((P.population ρ).iid n) := by
  classical
  let K : Channel (Fin n → Y) (Fin n → Y) ℝ :=
    ⟨fun w => ProbDist.pi fun j => P.anchorChannel a s (w j)⟩
  have h (μ : ProbabilityMeasure W) : ((P.population μ).iid n).bind K.kernel =
      (P.population (anchored a μ s)).iid n := by
    rw [← P.anchorChannel_apply a s μ]
    exact Panel.RandomReport.independent_bind _ (fun _ => P.anchorChannel a s)
  rw [← h, ← h]
  exact tvDist_bind_le _ _ _

omit [MeasurableSingletonClass W] in
/-- Mixing over a shared nuisance parameter cannot increase
total variation beyond any uniform conditional bound. -/
theorem predictive_tv_le {C : ℝ} [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g)
    (hπ : (π : Measure W) = μ.map f) (hρ : (ρ : Measure W) = μ.map g)
    (h : ∀ t, tvDist (P.law (f t)) (P.law (g t)) ≤ C) :
    tvDist (P.population π) (P.population ρ) ≤ C := by
  let L (u : E → W) (hu : Measurable u) : LawFamily E Y :=
    ⟨P.law ∘ u, fun y => (P.measurable y).comp hu⟩
  have he (u : E → W) (hu : Measurable u) (σ : ProbabilityMeasure W)
      (hσ : (σ : Measure W) = μ.map u) : P.population σ = (L u hu).average μ := by
    ext y
    change (∫ w, P.law w y ∂(σ : Measure W)) = _
    rw [hσ, integral_map hu.aemeasurable (P.measurable y).aestronglyMeasurable]
    rfl
  rw [he f hf π hπ, he g hg ρ hρ]
  refine ((L f hf).average_tv (L g hg) μ).trans ?_
  exact (integral_mono ((L f hf).tv_integrable (L g hg) μ) (integrable_const C) h).trans_eq
    (by simp)

end Rati.SLT.LawFamily
