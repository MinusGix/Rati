/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountableExperiments
import RatiSLT.PosteriorSimulation

/-! # Risk at a fixed truth and averaged over a prior

The target can be a signed, bounded measurable decision. For every
atom of the prior, its mass times the risk there is a lower bound
on the integrated loss of the same rule.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} [IsProbabilityMeasure π]
    {g : W → ℝ}

structure BoundedReport (g : W → ℝ) : Prop where
  measurable : Measurable g
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ w, |g w| ≤ M

theorem BoundedReport.of_continuous [TopologicalSpace W] [CompactSpace W]
    [OpensMeasurableSpace W] (hg : Continuous g) : BoundedReport g := by
  obtain ⟨M, hm⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨hg.measurable, max M 0, le_max_right _ _, fun w => by
    rw [← Real.norm_eq_abs]
    exact (hm w (mem_univ _)).trans (le_max_left _ _)⟩

variable {Y : Type*} [Fintype Y] (P : LawFamily W Y)

theorem BoundedReport.moments (hg : BoundedReport g) (y : Y) :
    PosteriorRisk.Moments π univ g (fun w => P.law w y) := by
  obtain ⟨M, _, hm⟩ := hg.bound
  have h := P.integrable π y
  refine ⟨fun w => (P.law w).nonneg _, integrableOn_univ.mpr h, ?_, ?_⟩
  · exact integrableOn_univ.mpr (h.bdd_mul hg.measurable.aestronglyMeasurable
      (.of_forall fun w => by rw [Real.norm_eq_abs]; exact hm w))
  refine integrableOn_univ.mpr (h.bdd_mul (c := M ^ 2)
    (hg.measurable.pow_const 2).aestronglyMeasurable (.of_forall fun w => ?_))
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hm w) _

def riskAt (g : W → ℝ) (f : Y → ℝ) (w : W) :=
  (P.law w).expect fun y => (f y - g w) ^ 2

theorem riskAt_nonneg (g : W → ℝ) (f : Y → ℝ) (w : W) : 0 ≤ P.riskAt g f w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((P.law w).nonneg _) (sq_nonneg _)

theorem measurable_riskAt (hg : Measurable g) (f : Y → ℝ) : Measurable (P.riskAt g f) :=
  Finset.measurable_fun_sum _ fun y _ =>
    (P.measurable y).mul ((measurable_const.sub hg).pow_const 2)

theorem riskAt_integrable (hg : BoundedReport g) (f : Y → ℝ) :
    Integrable (P.riskAt g f) π :=
  integrable_finsetSum _ fun y _ =>
    integrableOn_univ.mp (((hg.moments P y).loss_expansion (f y)).1)

theorem riskAt_le {f : Y → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M) {w : W} (hw : |g w| ≤ M) :
    P.riskAt g f w ≤ (2 * M) ^ 2 := by
  refine le_trans ((P.law w).expect_mono (g := fun _ => (2 * M) ^ 2) ?_)
    ((P.law w).expect_const _).le
  intro y
  exact sq_le_sq.mpr (((abs_sub _ _).trans ((add_le_add (hf y) hw).trans_eq
    (two_mul M).symm)).trans (le_abs_self _))

theorem squareLoss_eq (π : Measure W) (g : W → ℝ) (f : Y → ℝ) :
    P.squareLoss π g f = ∫ w, P.riskAt g f w ∂π :=
  setIntegral_univ

theorem atom_le_squareLoss [MeasurableSingletonClass W] (hg : BoundedReport g)
    (f : Y → ℝ) (w : W) : π.real {w} * P.riskAt g f w ≤ P.squareLoss π g f := by
  rw [P.squareLoss_eq, ← smul_eq_mul, ← integral_singleton]
  exact integral_mono_measure Measure.restrict_le_self
    (.of_forall (P.riskAt_nonneg g f)) (P.riskAt_integrable hg f)

theorem bayesLoss_nonneg (π : Measure W) (g : W → ℝ) :
    0 ≤ P.bayesLoss π g := by
  rw [bayesLoss, P.squareLoss_eq]
  exact integral_nonneg (P.riskAt_nonneg _ _)

theorem bayesLoss_le (hg : BoundedReport g) (f : Y → ℝ) :
    P.bayesLoss π g ≤ P.squareLoss π g f :=
  PosteriorRisk.optimal (hg.moments P) f

end Rati.SLT.LawFamily
