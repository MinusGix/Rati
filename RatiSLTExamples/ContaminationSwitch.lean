/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionRates
import RatiSLT.PathLimits
import RatiSLT.ThresholdBounds
import RatiSLT.SegmentExposure

/-! # Prediction at a moving switch in the contamination model

When a fraction u of people have signal -1, the two expected
costs are 4 C u and 4 (1-u). Both the prior atom and the slab
can be evaluated with the same normalized threshold loss.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {c v : ℝ}

def switchPoint (c : ℝ) := (1 + c)⁻¹

theorem switch_mem (hc : 0 ≤ c) : switchPoint c ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold switchPoint; positivity, inv_le_one_of_one_le₀ (by linarith)⟩

theorem contamination_path (x : unitInterval) :
    equalMeanPath 0 x = path (point high) (point low) x := by
  have ha : movingShare 0 x = x := Subtype.ext (by simp [movingShare])
  have hb : movingSignal 0 x = low := Subtype.ext (by norm_num [movingSignal, low])
  rw [equalMeanPath, ha, hb]

theorem contamination_costs (x : unitInterval) :
    prediction.safe (equalMeanPath 0 x) = 4 * (1 - x.val) ∧
      prediction.costly (equalMeanPath 0 x) = 4 * x.val := by
  constructor
  · have hs : (mixtures Signal).Affine (unitLoss false) :=
      affine_mean (f := fun x : Signal => (x.val - sign false) ^ 2) fun _ =>
        Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    rw [contamination_path]
    change unitLoss false _ = _
    rw [path_affine hs, unitLoss_point, unitLoss_point]
    norm_num [high, low, sign]
    ring
  change unitLoss true _ = _
  simp [cost_path]

theorem switch_regret (hc : 0 ≤ c) (x : unitInterval) (b : Bool) :
    prediction.regret c (equalMeanPath 0 x) b =
      4 * (1 + c) * cutLoss x.val (switchPoint c) b := by
  have hs : (1 + c) * switchPoint c = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨h₁, h₂⟩ := contamination_costs x
  cases b
  · rw [prediction.safe_regret, h₁, h₂]
    simp only [cutLoss, Bool.false_eq_true, ↓reduceIte,
      mul_max_of_nonneg _ _ (by positivity : 0 ≤ 4 * (1 + c)), mul_zero]
    congr 1
    linarith only [hs]
  rw [prediction.costly_regret, h₁, h₂]
  simp only [cutLoss, ↓reduceIte, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 4 * (1 + c)),
    mul_zero]
  rw [max_comm]
  congr 1
  linarith only [hs]

def contaminationLaw (S : Schedule) (n : ℕ) (x : unitInterval) :=
  S.pooled n (equalMeanPath 0 x)

theorem continuous_contaminationLaw (S : Schedule) (n : ℕ) (w : S.Retained n) :
    Continuous fun x => contaminationLaw S n x w :=
  (S.continuous_pooled n w).comp (continuous_equalMeanPath 0)

theorem contamination_test (S : Schedule) (n : ℕ) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ f : S.Retained n → Bool, ∀ x : unitInterval,
      cutRisk (contaminationLaw S n) f v x ≤
        |x.val - v| * exp (-(S.contrast n (point high) (point low) / 4) *
          (x.val - v) ^ 2) := by
  obtain ⟨f, hf⟩ := segment_threshold (S.people n) (point high) (point low)
    (S.person_affine n) hv
  refine ⟨f, fun x => ?_⟩
  have he : (mixtures Signal).mix (point high) (point low) x.val =
      path (point high) (point low) x := by
    change LawFamily.segment (point high) (point low) x.val = _
    simp only [path, LawFamily.segment, projIcc_of_mem _ x.property]
  have hh := hf x.val x.property
  rw [he, ← contamination_path] at hh
  exact hh

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
