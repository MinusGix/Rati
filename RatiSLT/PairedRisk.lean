/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorGap

/-! # Exact risk of an unresolved binary alternative

Sample z, then choose u z or v z with equal probability. If the
two give the same observation law, any procedure's squared loss
equals its loss for the midpoint answer plus the mean squared
half-gap. In particular this holds for optimal Bayes risk.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter
open scoped ENNReal Topology

variable {W Z Y : Type*} [MeasurableSpace W] [MeasurableSpace Z] [Fintype Y]
    {u v : Z → W} {g h : W → ℝ} {P : LawFamily W Y} {ρ : ProbabilityMeasure Z}

def pairedPrior (ρ : ProbabilityMeasure Z) (u v : Z → W) :=
  equalPrior (ρ.map u) (ρ.map v)

theorem squareLoss_map (P : LawFamily W Y) (hg : BoundedReport g) (hu : Measurable u)
    (ρ : ProbabilityMeasure Z) (R : Y → ℝ) :
    P.squareLoss (ρ.map u : Measure W) g R =
      ∫ z, P.riskAt g R (u z) ∂(ρ : Measure Z) := by
  rw [squareLoss_eq, ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable
    hu (P.measurable_riskAt hg.measurable _).stronglyMeasurable]

theorem paired_squareLoss (P : LawFamily W Y) (hg : BoundedReport g) (hh : BoundedReport h)
    (hu : Measurable u) (hv : Measurable v)
    (he : ∀ z, P.law (u z) = P.law (v z))
    (hm : ∀ z, h (u z) = (g (u z) + g (v z)) / 2 ∧ h (v z) = h (u z))
    (ρ : ProbabilityMeasure Z) (R : Y → ℝ) :
    P.squareLoss (pairedPrior ρ u v : Measure W) g R =
      P.squareLoss (pairedPrior ρ u v : Measure W) h R +
        ∫ z, (g (u z) - g (v z)) ^ 2 / 4 ∂(ρ : Measure Z) := by
  have hi {f : Z → W} (hf : Measurable f) {k : W → ℝ} (hk : BoundedReport k) :
      Integrable (fun z => P.riskAt k R (f z)) (ρ : Measure Z) := by
    have ht := P.riskAt_integrable (π := (ρ.map f : Measure W)) hk R
    rw [ProbabilityMeasure.toMeasure_map] at ht
    exact ht.comp_measurable hf
  let loss (k : W → ℝ) (z : Z) := 1/2 * P.riskAt k R (u z) + 1/2 * P.riskAt k R (v z)
  have hl {k} (hk : BoundedReport k) : Integrable (loss k) (ρ : Measure Z) :=
    ((hi hu hk).const_mul _).add ((hi hv hk).const_mul _)
  have hq {k} (hk : BoundedReport k) :
      P.squareLoss (pairedPrior ρ u v : Measure W) k R =
        ∫ z, loss k z ∂(ρ : Measure Z) := by
    rw [pairedPrior, P.squareLoss_equalPrior hk, P.squareLoss_map hk hu, P.squareLoss_map hk hv]
    unfold loss
    rw [integral_add ((hi hu hk).const_mul _) ((hi hv hk).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hq hg, hq hh, ← sub_eq_iff_eq_add', ← integral_sub (hl hg) (hl hh)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [loss, riskAt, he z, (hm z).2, (hm z).1]
  rw [← ProbDist.expect_const_mul, ← ProbDist.expect_const_mul, ← ProbDist.expect_add,
    ← ProbDist.expect_const_mul, ← ProbDist.expect_add, ← ProbDist.expect_sub,
    ← (P.law (v z)).expect_const ((g (u z) - g (v z)) ^ 2 / 4)]
  congr 1
  funext y
  ring

theorem paired_bayesLoss (P : LawFamily W Y) (hg : BoundedReport g) (hh : BoundedReport h)
    (hu : Measurable u) (hv : Measurable v)
    (he : ∀ z, P.law (u z) = P.law (v z))
    (hm : ∀ z, h (u z) = (g (u z) + g (v z)) / 2 ∧ h (v z) = h (u z))
    (ρ : ProbabilityMeasure Z) :
    P.bayesLoss (pairedPrior ρ u v : Measure W) g =
      P.bayesLoss (pairedPrior ρ u v : Measure W) h +
        ∫ z, (g (u z) - g (v z)) ^ 2 / 4 ∂(ρ : Measure Z) := by
  let π := (pairedPrior ρ u v : Measure W)
  refine le_antisymm ((P.bayesLoss_le hg (P.posterior π h)).trans_eq
    (P.paired_squareLoss hg hh hu hv he hm ρ _)) ?_
  conv => rhs; rw [bayesLoss, P.paired_squareLoss hg hh hu hv he hm]
  exact add_le_add_left (P.bayesLoss_le hh _) _

end Rati.SLT.LawFamily
