/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PeakSeries
import RatiSLTExamples.Switching

/-! # Pricing the highest latent corrections

The safe price includes a triple logarithm of information. The
boundary is located to an additive constant in the correction.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open NormalBand Local
variable {b c x y : ℝ}
open Real
variable {φ : ℕ → ℕ}

def peakPrice (t b : ℝ) := latentPrice t (log (log (log t)) + b)

theorem latent_deploy (h : H.Typical X ω) (hb : log 2 < b) :
    ∀ᶠ n in atTop, H.latentPath X n ω < peakPrice (H.timePath X n ω) b := by
  filter_upwards [h.latent_upper.eventual b hb] with n hn
  apply (latent_lt (log_pos (H.designs X ω n))).mpr
  exact (sub_lt_iff_lt_add'.mp hn)

theorem latent_below_peak (h : H.Typical X ω) (b : ℝ) :
    ∃ᶠ n in atTop, H.latentPath X n ω < peakPrice (H.timePath X n ω) b := by
  let a := -Real.eulerMascheroniConstant - log 2
  have ht := tendsto_atTop_add_const_right _ b (Real.tendsto_log_atTop.comp h.lil.loglog_top)
  have he := (h.latent_lower.frequent _ (lt_add_one a)).and_eventually
    (ht.eventually (eventually_gt_atTop (a + 1)))
  exact he.mono fun n hn => (latent_lt (log_pos (H.designs X ω n))).mpr (hn.1.trans hn.2)

theorem latent_peaks (h : H.Typical X ω) (hb : b < log 2) :
    Switches (fun n => H.latentPath X n ω) (fun n => peakPrice (H.timePath X n ω) b) := by
  refine ⟨latent_below_peak h b, (h.latent_upper.frequent b hb).mono fun n hn => ?_⟩
  apply (lt_latent (log_pos (H.designs X ω n))).mpr
  exact lt_sub_iff_add_lt'.mp hn

/-- On sufficiently large direct excursions, a gap of more than two
units above the boundary forces the latent learner to choose safety. -/
theorem latent_from_direct (h : H.Typical X ω) {B : ℕ → ℝ} (ht : Tendsto B atTop atTop)
    (hc : 2 < c) :
    ∀ᶠ n in atTop, B n + c ≤ H.directLevel X ω n →
      latentPrice (H.timePath X n ω) (log (B n)) < H.latentPath X n ω := by
  filter_upwards [h.gap_at_boundary ht (sub_pos.mpr hc),
    ht.eventually (eventually_gt_atTop 0)] with n hh hn hu
  have he := (abs_lt.mp (hh (le_trans (le_add_of_nonneg_right
    (zero_le_two.trans hc.le)) hu))).2
  apply (lt_latent (log_pos (H.designs X ω n))).mpr
  change log (B n) < H.latentLevel X ω n
  exact (log_lt_iff_lt_exp hn).mpr (by linarith only [he, hu])

end Rati.SLT.DiscountProbe.ProbePlan
