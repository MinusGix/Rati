/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ApproachingPrices

/-! # A common bound as shape approaches a critical price

For fixed radius, increasing the exponent leaves the damping
unchanged and only lowers the cost. This gives domination by
the critical component even when its exponent is a limit point.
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
variable {f : ℕ → ℕ} {h : unitInterval}

theorem damped_shape_mono (p : unitInterval) (σ : ProbabilityMeasure unitInterval)
    (hzt : z.val ≤ t.val) (hc : 0 ≤ C n) (T : ℕ → ℝ) (r : ℝ) :
    prediction.pricedLaplace (equalMeanPrior p σ t : Measure Population) C T meanGap r n ≤
      prediction.pricedLaplace (equalMeanPrior p σ z : Measure Population) C T meanGap r n := by
  let g := prediction.dampedCost C T meanGap r n
  have hg : Continuous g := by
    have hb := prediction.costly_continuous
    have hk := continuous_meanGap
    unfold g PricedChoice.dampedCost
    fun_prop
  have hi (a : unitInterval) :
      Integrable (fun u => g (equalMeanPath a u)) (σ : Measure unitInterval) :=
    (hg.comp (continuous_equalMeanPath a)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [PricedChoice.pricedLaplace, PricedChoice.pricedLaplace, equalMean_integral p σ t hg,
    equalMean_integral p σ z hg]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono (hi t) (hi z) ?_)
    (sub_nonneg.mpr p.property.2))
  intro u
  dsimp only [g, PricedChoice.dampedCost]
  rw [meanGap_path, meanGap_path]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (exp_pos _).le
  change unitLoss true _ ≤ unitLoss true _
  rw [cost_path, cost_path]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases u.property.1.eq_or_lt with hu | hu
  · have := t.property.1
    rw [← hu, zero_rpow (by positivity : 1 + t.val ≠ 0)]
    exact rpow_nonneg le_rfl _
  exact rpow_le_rpow_of_exponent_ge hu u.property.2 (by linarith)

def shapeLaplace (S : Schedule) (p z t : unitInterval) :=
  prediction.pricedLaplace (equalMeanPrior p uniformWeight t : Measure Population)
    (criticalPrice S z) (fun n => √(S.exposure n)) meanGap 1

theorem criticalPrice_nonneg (S : Schedule) (z : unitInterval) (n : ℕ) :
    0 ≤ criticalPrice S z n := rpow_nonneg (S.exposure_nonneg n) _

theorem shapeLaplace_nonneg (S : Schedule) (p z t : unitInterval) (n : ℕ) :
    0 ≤ shapeLaplace S p z t n :=
  integral_nonneg (prediction.dampedCost_nonneg (criticalPrice_nonneg S z n))

theorem shapeLaplace_upper (hs : Pooled S 1) (hp : p.val < 1) (z t : unitInterval) :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop, shapeLaplace S p z t n ≤
      b * S.exposure n ^ (1 + z.val / 2 - (1 + t.val / 2)) := by
  obtain ⟨b, hb, hu⟩ := prediction.pricedLaplace_upper (uniform_volume hp t)
    continuous_meanGap.measurable meanGap_nonneg (tendsto_sqrt_atTop.comp hs.exposure)
    (.of_forall (criticalPrice_nonneg S z))
  refine ⟨b, hb, ?_⟩
  filter_upwards [hu, priced_power hs (1 + z.val / 2) t] with n hn he
  rw [← he]
  exact hn

theorem shapeLaplace_limit (hs : Pooled S 1) (hp : p.val < 1) (hzt : z.val < t.val) :
    Tendsto (shapeLaplace S p z t) atTop (𝓝 0) := by
  obtain ⟨b, _, hu⟩ := shapeLaplace_upper hs hp z t
  have hh : 1 + z.val / 2 < 1 + t.val / 2 := by linarith
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hh)).comp hs.exposure).const_mul b
  rw [neg_sub, mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall (shapeLaplace_nonneg _ _ _ _)) hu

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
