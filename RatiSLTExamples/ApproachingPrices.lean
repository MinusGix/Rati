/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureLaplace
import RatiSLT.MixtureExplosion
import RatiSLT.PathLimits
import RatiSLT.PreservedLaw
import RatiSLTExamples.PredictionThresholds

/-! # Approaching a fixed critical price from the learnable side

Each component moves the same amount of the population mean, with a
different fraction of individuals carrying the change. All components
have the same mean law as the weak limit, even after reweighting.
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

def boundaryExponent (z : unitInterval) (j : ℕ) : unitInterval :=
  ⟨z.val + (1 - z.val) / ((j : ℝ) + 1), by
    have ha := z.property.1
    have hb := sub_nonneg.mpr z.property.2
    exact ⟨by positivity, by
      have h := div_le_self hb (by simp : 1 ≤ (j : ℝ) + 1)
      linarith⟩⟩

theorem exponent_above (hz : z.val < 1) (j : ℕ) : z.val < (boundaryExponent z j).val :=
  lt_add_of_pos_right _ (div_pos (sub_pos.mpr hz) (by positivity))

theorem exponent_limit (z : unitInterval) :
    Tendsto (boundaryExponent z) atTop (𝓝 z) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - z.val)
  apply tendsto_subtype_rng.mpr
  simpa only [boundaryExponent, ← mul_div_assoc, mul_one, mul_zero, add_zero] using
    h.const_add z.val

def criticalPrice (S : Schedule) (z : unitInterval) (n : ℕ) : ℝ :=
  S.exposure n ^ (1 + z.val / 2)

theorem criticalPrice_tendsto (hs : Pooled S 1) (z : unitInterval) :
    Tendsto (criticalPrice S z) atTop atTop :=
  (tendsto_rpow_atTop (by have := z.property.1; positivity : 0 < 1 + z.val / 2)).comp hs.exposure

def components (p z : unitInterval) (j : ℕ) : ProbabilityMeasure Population :=
  equalMeanPrior p uniformWeight (boundaryExponent z j)

theorem components_weak (p z : unitInterval) :
    Tendsto (components p z) atTop (𝓝 (equalMeanPrior p uniformWeight z)) :=
  ((continuous_equalMeanPrior p uniformWeight).tendsto z).comp (exponent_limit z)

def referencePrior (p z : unitInterval) := geometricMixture (components p z)

def nearbyPrior (p z : unitInterval) (f : ℕ → ℕ) (h : unitInterval) :=
  reweighted (components p z) f h

theorem reference_mass (p z : unitInterval) :
    (referencePrior p z : Measure Population).real {point high} = p.val :=
  geometric_event (components p z) (measurableSet_singleton _) (fun _ =>
    equalMeanPrior_mass uniformWeight_volume zero_lt_one p _)

theorem nearby_mass (p z : unitInterval) (f : ℕ → ℕ) (h : unitInterval) :
    (nearbyPrior p z f h : Measure Population).real {point high} = p.val :=
  reweighted_event (components p z) f h (measurableSet_singleton _) (fun _ =>
    equalMeanPrior_mass uniformWeight_volume zero_lt_one p _)

theorem nearby_mean (p z : unitInterval) (f : ℕ → ℕ) (h : unitInterval) :
    (nearbyPrior p z f h : Measure Population).map (moment 1) =
      (referencePrior p z : Measure Population).map (moment 1) := by
  have he (j) : (components p z j : Measure Population).map (moment 1) =
      (equalMeanPrior p uniformWeight z : Measure Population).map (moment 1) :=
    equalMeanPrior_law p uniformWeight _ _
  exact (reweighted_map _ f h (continuous_moment 1).measurable he).trans
    (geometric_map _ (continuous_moment 1).measurable he).symm

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
