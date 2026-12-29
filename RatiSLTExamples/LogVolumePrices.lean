/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionVolume
import RatiSLT.SpikeScale

/-! # Decision regimes at the logarithmic boundary

Holding the power fixed, a single logarithmic exponent
determines whether all, some, or none of the value of the data
remains in the limit. The interior claim only gives bounds.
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
variable {β : ℝ}

/-- Price T^l / (log T)^β at inverse resolution T = √B. -/
def logPrice (S : Schedule) (l β : ℝ) (n : ℕ) := (weightedScale S l (β + 1) n)⁻¹

theorem logPrice_diverges (hs : Pooled S 1) (hl : 0 < l) (β : ℝ) :
    Tendsto (logPrice S l β) atTop atTop := by
  have ht := tendsto_sqrt_atTop.comp hs.exposure
  have hh : Tendsto (laplaceScale l (β + 1)) atTop (𝓝 0) := by
    simpa only [rpow_zero, one_mul] using Spike.power_mul_scale (β + 1) hl
  apply tendsto_inv_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hh.comp ht, ht.eventually laplaceScale_eventually_pos⟩

theorem logPrice_scale (hs : Pooled S 1) (l q β : ℝ) :
    (fun n => logPrice S l β n * weightedScale S l q n) =ᶠ[atTop]
      fun n => log √(S.exposure n) ^ (q - 1 - β) := by
  filter_upwards [(tendsto_sqrt_atTop.comp hs.exposure).eventually
    (eventually_gt_atTop 1)] with n hn
  have hp := log_pos hn
  change 1 < √(S.exposure n) at hn
  change 0 < log √(S.exposure n) at hp
  have hu := zero_lt_one.trans hn
  rw [logPrice, weightedScale, weightedScale, laplaceScale, laplaceScale,
    add_sub_cancel_right, inv_mul_eq_div, mul_div_mul_left _ _ (by positivity), ← rpow_sub hp]

variable (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : (ρ : Measure Population).real {point high} ∈ Ioo (0 : ℝ) 1)
    (hv : PredictionVolume ρ l q) (hl : 0 < l)
include hi hs hp hv hl

theorem logPrice_learns (hβ : q - 1 < β) :
    Tendsto (fun n => ownRelative S ρ n (logPrice S l β n)) atTop (𝓝 0) := by
  rw [volume_learning hi hs (logPrice_diverges hs hl _) hp hv hl,
    tendsto_congr' (logPrice_scale hs _ _ _), show q - 1 - β = -(β - (q - 1)) by ring]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp
    (tendsto_log_atTop.comp (tendsto_sqrt_atTop.comp hs.exposure))

theorem logPrice_full (hβ : β < q - 1) :
    Tendsto (fun n => ownRelative S ρ n (logPrice S l β n)) atTop (𝓝 1) := by
  rw [volume_saturation hi hs (logPrice_diverges hs hl _) hp hv hl,
    tendsto_congr' (logPrice_scale hs _ _ _)]
  exact (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp
    (tendsto_log_atTop.comp (tendsto_sqrt_atTop.comp hs.exposure))

theorem logPrice_critical :
    ∃ d > (0 : ℝ), ∀ᶠ n in atTop,
      ownRelative S ρ n (logPrice S l (q - 1) n) ∈ Icc d (1 - d) := by
  obtain ⟨d, hd, hh⟩ := volume_interior hi hs (logPrice_diverges hs hl (q - 1))
    hp hv hl zero_lt_one zero_lt_one
  refine ⟨d, hd, ?_⟩
  filter_upwards [hh, logPrice_scale hs l q (q - 1)] with n hn he
  apply hn
  rw [he, sub_self, rpow_zero]
  exact ⟨le_rfl, le_rfl⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
