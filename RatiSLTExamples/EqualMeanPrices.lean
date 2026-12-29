/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EqualMeanVolume

/-! # Price comparisons at identical distributions of the mean

For uniform mixing, the gap exponent is one. By moving the
individuals and changing their share, the critical price grows
as any power between one and three halves of total exposure.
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
variable {l q : ℝ}
variable {σ : ProbabilityMeasure unitInterval} {p : unitInterval} {ℓ θ : ℝ}
variable {z : unitInterval} {δ : ℝ}

theorem weightedScale_power (S : Schedule) (n : ℕ) (l : ℝ) :
    weightedScale S l 1 n = ((S.exposure n) ^ (l / 2))⁻¹ := by
  rw [weightedScale, laplaceScale, sub_self, rpow_zero, mul_one, rpow_neg (sqrt_nonneg _),
    sqrt_eq_rpow, ← rpow_mul (S.exposure_nonneg _), show (1 / 2 : ℝ) * l = l / 2 by ring]

theorem uniform_mass (hp : p.val ∈ Ioo (0 : ℝ) 1) (z : unitInterval) :
    (equalMeanPrior p uniformWeight z : Measure Population).real {point high} ∈ Ioo (0 : ℝ) 1 := by
  rw [equalMeanPrior_mass uniformWeight_volume zero_lt_one]
  exact hp

variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
include hi hs hp

theorem uniform_price_zero (hc : Tendsto C atTop atTop) (z : unitInterval) :
    Tendsto (fun n => ownRelative S (equalMeanPrior p uniformWeight z) n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => C n / S.exposure n ^ (1 + z.val / 2)) atTop (𝓝 0) := by
  have hz := z.property.1
  rw [volume_learning hi hs hc (uniform_mass hp z) (uniform_volume hp.2 z) (by positivity)]
  simp_rw [weightedScale_power, show (2 + z.val) / 2 = 1 + z.val / 2 by ring, div_eq_mul_inv]

theorem uniform_price_full (hc : Tendsto C atTop atTop) (z : unitInterval) :
    Tendsto (fun n => ownRelative S (equalMeanPrior p uniformWeight z) n (C n)) atTop (𝓝 1) ↔
      Tendsto (fun n => C n / S.exposure n ^ (1 + z.val / 2)) atTop atTop := by
  have hz := z.property.1
  rw [volume_saturation hi hs hc (uniform_mass hp z) (uniform_volume hp.2 z) (by positivity)]
  simp_rw [weightedScale_power, show (2 + z.val) / 2 = 1 + z.val / 2 by ring, div_eq_mul_inv]

theorem uniform_price_critical (z : unitInterval) :
    ∃ d > (0 : ℝ), ∀ᶠ n in atTop,
      ownRelative S (equalMeanPrior p uniformWeight z) n (S.exposure n ^ (1 + z.val / 2)) ∈
        Icc d (1 - d) := by
  have hz := z.property.1
  have hc := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 + z.val / 2)).comp hs.exposure
  obtain ⟨d, hd, hh⟩ := volume_interior hi hs hc (uniform_mass hp z)
    (uniform_volume hp.2 z) (by positivity) zero_lt_one zero_lt_one
  refine ⟨d, hd, ?_⟩
  filter_upwards [hh, hs.exposure.eventually (eventually_gt_atTop 0)] with n hn h
  apply hn
  rw [Function.comp_apply, weightedScale_power, show (2 + z.val) / 2 = 1 + z.val / 2 by ring,
    mul_inv_cancel₀ (by positivity)]
  exact ⟨le_rfl, le_rfl⟩

/-- Equal distributions of the mean allow opposite limiting values of the records. -/
theorem same_mean_separation (hδ : δ ∈ Ioo (1 : ℝ) (3 / 2)) :
    let ρ := equalMeanPrior p uniformWeight 0
    let σ := equalMeanPrior p uniformWeight 1
    let c := fun n => S.exposure n ^ δ
    (ρ : Measure Population).map (moment 1) = (σ : Measure Population).map (moment 1) ∧
      Tendsto (fun n => ownRelative S ρ n (c n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ownRelative S σ n (c n)) atTop (𝓝 0) := by
  let c := fun n => S.exposure n ^ δ
  have hc : Tendsto c atTop atTop :=
    (tendsto_rpow_atTop (zero_lt_one.trans hδ.1)).comp hs.exposure
  refine ⟨equalMeanPrior_law _ _ _ _, (uniform_price_full hi hs hp hc 0).mpr ?_,
    (uniform_price_zero hi hs hp hc 1).mpr ?_⟩
  · refine ((tendsto_rpow_atTop (sub_pos.mpr hδ.1)).comp hs.exposure).congr' ?_
    filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0)] with n hn
    norm_num [Function.comp_apply, c, rpow_sub hn]
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hδ.2)).comp hs.exposure).congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0)] with n hn
  rw [Function.comp_apply, neg_sub, rpow_sub hn]
  norm_num [c]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
