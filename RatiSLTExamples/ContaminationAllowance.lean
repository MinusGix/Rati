/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.StrongConfidence
import RatiSLTExamples.ContaminationFamily

/-! # Arbitrarily small losses relative to the power-law Bayes rates

One rule works for all positive radius exponents simultaneously.
For each exponent it matches the optimal polynomial exponent,
and loses less than a prescribed diverging factor in regret.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}
open SingularLearningTheory Real
variable {p z t : unitInterval} {δ : ℝ}
variable {l q κ : ℝ}
open ConfidenceRadius
variable {ι : Type*} {L : ι → ℝ}
variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
variable {E : ℕ → ℝ}

def contaminationRisk (S : Schedule) (p : unitInterval) (l : ℝ) (d : Predictor S) :=
  predictionRisk S (contaminationPrior p l) (rootExposure S) d

def contaminationBest (S : Schedule) (p : unitInterval) (l : ℝ) :=
  bestRisk S (contaminationPrior p l) (rootExposure S)

include hs hp in
theorem contamination_exp (hl : 0 < l) (c : ℝ) :
    (fun n => exp (-(c * (contaminationProfile hs hp hl).level n))) =ᶠ[atTop]
      fun n => rootExposure S n ^ (-(c * l)) := by
  filter_upwards [contamination_level hs hp hl, (root_grows hs).eventually
    (eventually_gt_atTop 0)] with n hn he
  rw [hn, rpow_def_of_pos he]
  congr 1
  ring

include hi hs hp

theorem contamination_allowance (he : Tendsto E atTop atTop) :
    ∃ f : ∀ n, S.Retained n → Bool, ∀ l > (0 : ℝ),
      let d : Predictor S := fun n y => ProbDist.dirac (f n y)
      contaminationRisk S p l d =o[atTop] (fun n => E n * contaminationBest S p l n) ∧
      ∀ c < (1 : ℝ), contaminationRisk S p l d =o[atTop]
        (fun n => rootExposure S n ^ (-(c * l))) := by
  let P := fun x : Ioi (0 : ℝ) => contaminationProfile hs hp x.property
  let j : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  have h (i) : (P j).level =Θ[atTop] (P i).level :=
    (contamination_order hs hp j.property).trans (contamination_order hs hp i.property).symm
  obtain ⟨f, hf⟩ := (prediction_tests hi hs).allowance_rule P j h he
  refine ⟨f, fun l hl => ⟨(hf ⟨l, hl⟩).1, fun c hc => ?_⟩⟩
  exact ((hf ⟨l, hl⟩).2 c hc).trans_eventuallyEq (contamination_exp hs hp hl c)

theorem contamination_bayes_rate (hl : 0 < l) :
    contaminationBest S p l =Θ[atTop] fun n => rootExposure S n ^ (-l) *
      log (rootExposure S n) ^ ((l + 1) / 2) := by
  let A := contaminationProfile hs hp hl
  have h := A.own_rate (prediction_tests hi hs)
  refine (h.const_mul_right (c := (l ^ ((l + 1) / 2))⁻¹) (by positivity)).trans_eventuallyEq ?_
  filter_upwards [contamination_level hs hp hl, contamination_scale hs l,
    (root_grows hs).eventually (eventually_gt_atTop 1)] with n hn he hm
  change (l ^ ((l + 1) / 2))⁻¹ *
    (predictionScale S (rootExposure S) (l + (1 + (0 : unitInterval).val)) 1 n *
    (contaminationProfile hs hp hl).level n ^ ((l + (1 + (0 : unitInterval).val)) / 2)) = _
  rw [he, hn, show (0 : unitInterval).val = 0 from rfl, add_zero, mul_rpow hl.le (log_pos hm).le]
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
