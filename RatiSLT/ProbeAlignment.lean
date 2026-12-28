/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectAccuracy
import RatiSLT.PriceAlignment
import RatiSLT.ProbeHuber
import RatiSLT.PeakSeries

/-! # Matching direct, latent and score decisions at all cutoffs

Although the fraction of deployments need not converge, the two
learners almost always agree in the information-weighted sense if
their prices correspond to the same absolute normal quantile.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open NormalBand

private theorem accurate (ht : Tendsto Z atTop atTop)
    (he : Tendsto (fun i => Z i ^ 3 * A i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, |A i| < 1 / (160 * (10 + Z i) ^ 3) := by
  filter_upwards [ht.eventually (eventually_ge_atTop 10),
    he.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 1280))] with i hi hh
  have hp : 0 < Z i := by linarith only [hi]
  rw [abs_mul, abs_of_pos (pow_pos hp 3)] at hh
  rw [lt_div_iff₀ (by positivity)]
  have hu := pow_le_pow_left₀ (show 0 ≤ 10 + Z i by positivity)
    (show 10 + Z i ≤ 2 * Z i by linarith only [hi]) 3
  linarith only [hh, mul_le_mul_of_nonneg_left hu (abs_nonneg (A i))]

def misaligned (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :=
  ¬ Aligned |H.standardized X i ω| (H.directLevel X ω i) (H.latentLevel X ω i) |a|

theorem Typical.alignment (h : H.Typical X ω) :
    ∀ᶠ i in atTop, ∀ a, H.misaligned X ω a i →
      |(|H.standardized X i ω|) - (|a|)| ≤ 1 / (4 * Huber.scale (H.timePath X i ω)) := by
  have hd := accurate (A := fun i => H.directLevel X ω i - (1 + H.standardized X i ω ^ 2))
    h.lil.loglog_top (h.approx.direct_accuracy 3)
  have hr := accurate (A := fun i => H.latentLevel X ω i - logShift (H.standardized X i ω))
    h.lil.loglog_top (h.approx.risk_accuracy 3)
  filter_upwards [hd, hr, h.normalized_upper.eventual 3 (by norm_num),
    h.lil.loglog_top.eventually (eventually_gt_atTop 0)] with i hd' hr' hu hp a ha
  by_contra! he
  have ht := H.time_ge X i ω
  apply ha
  refine aligned_of_far (le_trans (by norm_num) (Huber.scale_ge ht)) (abs_nonneg _) ?_ ?_ ?_
    (abs_nonneg _) he
  · rw [sq_abs, Huber.scale]
    linarith only [(div_lt_iff₀ hp).mp hu]
  · rwa [sq_abs]
  rwa [logShift_report.abs]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_aligned (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → UniformRare (H.infoStep X ω) (H.misaligned X ω) := by
  filter_upwards [hx.ae_thin hb, hx.ae_supported hb] with ω hh ht hg
  exact ((hh hg).map abs).eventually_mono (ht hg).info_weights.toWeights (ht hg).toTypical.alignment

end Rati.SLT.DiscountProbe.ProbePlan
