/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EqualMeanRates
import RatiSLT.ProductRadius
import RatiSLT.RateFamilies

/-! # The confidence level for power laws of contamination

At price T = sqrt(exposure), change the radius exponent l in the
prior while keeping the endpoint mass and data collection fixed.
The required confidence level is exactly l log T eventually.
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

def rootExposure (S : Schedule) (n : ℕ) := √(S.exposure n)

def contaminationPrior (p : unitInterval) (l : ℝ) :=
  equalMeanPrior p (productRadius 0 l) 0

theorem root_grows (hs : Pooled S 1) : Tendsto (rootExposure S) atTop atTop :=
  tendsto_sqrt_atTop.comp hs.exposure

theorem contamination_scale (hs : Pooled S 1) (l : ℝ) :
    predictionScale S (rootExposure S) (l + (1 + (0 : unitInterval).val)) 1 =ᶠ[atTop]
      fun n => rootExposure S n ^ (-l) := by
  filter_upwards [(root_grows hs).eventually (eventually_gt_atTop 0)] with n hn
  change rootExposure S n * laplaceScale _ _ (rootExposure S n) = _
  rw [laplaceScale, sub_self, rpow_zero, mul_one, show (0 : unitInterval).val = 0 from rfl,
    add_zero, show -(l + 1) = -l - 1 by ring, rpow_sub hn, rpow_one, mul_div_cancel₀ _ hn.ne']

def contaminationProfile (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) :
    RiskProfile prediction meanGap (rootExposure S) :=
  equalMeanProfile (z := 0) (σ := productRadius 0 l) (ℓ := l) (θ := 1)
    (C := rootExposure S) (a := 1) hs hp (root_grows hs) (by
      simpa using productRadius_volume 0 hl) hl
    (((tendsto_rpow_neg_atTop hl).comp (root_grows hs)).congr' (contamination_scale hs l).symm)
    one_pos (by
      filter_upwards with n
      rw [show (0 : unitInterval).val = 0 from rfl, add_zero, one_mul, rootExposure, sqrt_eq_rpow])

theorem contamination_level (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) :
    (contaminationProfile hs hp hl).level =ᶠ[atTop] fun n => l * log (rootExposure S n) := by
  filter_upwards [contamination_scale hs l, (root_grows hs).eventually (eventually_gt_atTop 0)]
    with n hn he
  change -log (predictionScale S (rootExposure S) (l + (1 + (0 : unitInterval).val)) 1 n) = _
  rw [hn, log_rpow he, neg_mul, neg_neg]

theorem contamination_order (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) :
    (contaminationProfile hs hp hl).level =Θ[atTop] fun n => log (rootExposure S n) :=
  (contamination_level hs hp hl).trans_isTheta (isTheta_rfl.const_mul_left hl.ne')

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
