/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformFloor

/-! # Worst regret is attained under a point prior

For a fixed randomized rule, maximizing over the true
fraction equals maximizing over all evaluation distributions
on the same segment, including priors with several atoms.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {C : ℕ → ℝ} {f : Predictor S}

theorem continuous_mixed_loss (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    Continuous fun μ => (S.pooled n μ).expect fun y =>
      mixedLoss (prediction.regret (C n)) μ (f n y) := by
  simp only [mixedLoss, ProbDist.expect]
  refine continuous_finsetSum _ fun y _ => (S.continuous_pooled n y).mul
    (continuous_finsetSum _ fun b _ => ?_)
  exact continuous_const.mul (continuous_actionRegret (prediction.reward_continuous _) b)

theorem pointRisk_continuous (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    Continuous (pointRisk S C f n) :=
  (continuous_mixed_loss S C f n).comp (continuous_equalMeanPath 0)

theorem mixedMaximum_attained (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    ∃ v, mixedMaximum S C f n = pointRisk S C f n v := by
  obtain ⟨v, _, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (pointRisk_continuous S C f n).continuousOn
  exact ⟨v, le_antisymm (ciSup_le fun x => h (mem_univ x)) (pointRisk_le _ _ _ _)⟩

theorem point_average (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ)
    (p : unitInterval) (σ : ProbabilityMeasure unitInterval) :
    predictionRisk S (equalMeanPrior p σ 0) C f n = p.val * pointRisk S C f n 0 +
      (1 - p.val) * ∫ v, pointRisk S C f n v ∂(σ : Measure unitInterval) := by
  refine (equalMean_integral p σ 0 (continuous_mixed_loss S C f n)).trans ?_
  unfold pointRisk
  rw [equalMeanPath_zero]

theorem average_le_maximum (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ)
    (p : unitInterval) (σ : ProbabilityMeasure unitInterval) :
    predictionRisk S (equalMeanPrior p σ 0) C f n ≤ mixedMaximum S C f n := by
  have hi : Integrable (pointRisk S C f n) (σ : Measure unitInterval) :=
    (pointRisk_continuous S C f n).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_mono hi (integrable_const (mixedMaximum S C f n)) (pointRisk_le f n C)
  simp only [integral_const, probReal_univ, one_smul] at h
  rw [point_average]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pointRisk_le f n C 0) p.property.1)
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr p.property.2))).trans_eq ?_
  ring

theorem worst_weight (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    IsGreatest (range fun σ => predictionRisk S (equalMeanPrior 0 σ 0) C f n)
      (mixedMaximum S C f n) := by
  constructor
  · obtain ⟨v, hv⟩ := mixedMaximum_attained S C f n
    let δ : ProbabilityMeasure unitInterval := ⟨Measure.dirac v, inferInstance⟩
    refine ⟨δ, ?_⟩
    change predictionRisk S (equalMeanPrior 0 δ 0) C f n = _
    rw [point_average, hv, show (δ : Measure unitInterval) = Measure.dirac v from rfl]
    simp
  rintro _ ⟨σ, rfl⟩
  exact average_le_maximum S C f n 0 σ

theorem varying_zero (P : ℕ → unitInterval)
    (hf : Tendsto (mixedMaximum S C f) atTop (𝓝 0)) :
    Tendsto (varyingRisk S P C f) atTop (𝓝 0) :=
  squeeze_zero (fun n => average_nonneg S (P n) C f n)
    (fun n => average_le_maximum S C f n (P n) uniformWeight) hf

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
