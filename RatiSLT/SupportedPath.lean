/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogOccupation
import RatiSLT.WindowFrequency
import RatiSLT.ProbeVisits

/-! # Long runs of agreement with any fixed standardized score

The same growing record supports the logarithmic Gaussian law and
arbitrarily long information intervals of each strict decision.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open Tube NormalBand

def infoStep (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  H.pick n (history X n ω) ^ 2

structure SupportedPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.CalibratedPath X ω where
  paths : Tube.Universal (fun i => H.scorePath 0 X i ω) (fun i => H.timePath X i ω)

theorem Follows.ae_supported [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.SupportedPath X ω := by
  filter_upwards [hx.ae_calibrated hb, hx.ae_universal hb] with ω hc hu ht
  exact ⟨hc ht, hu ht⟩

namespace SupportedPath

variable (h : H.SupportedPath X ω)
include h

theorem clock : Clock (fun i => H.timePath X i ω) := by
  refine ⟨fun i => zero_lt_two.trans_le (H.time_ge X i ω), H.time_mono X ω,
    fun i => ?_, h.lil.grow⟩
  rw [time_succ]
  exact add_le_add le_rfl (h.bounded.step _)

theorem info_weights : ClockWeights (fun i => H.timePath X i ω) (H.infoStep X ω) :=
  of_increments h.clock (fun n => H.time_succ X n ω)

theorem counts (hd : Antitone (H.infoStep X ω)) :
    ClockWeights (fun i => H.timePath X i ω) Occupation.count :=
  of_decreasing h.clock (fun n => H.time_succ X n ω) hd

theorem windows (z : ℝ) :
    Windows (fun i => H.standardized X i ω) (fun i => H.timePath X i ω) z := by
  simp_rw [standardized_eq]
  exact h.paths.windows h.clock z

theorem direct_all (hw : ClockWeights (fun i => H.timePath X i ω) w) (ha : 1 < a) :
    AllFrequencies w (fun i => H.directLevel X ω i < a) :=
  direct_report.deployment hw h.clock h.windows h.toTypical.direct_approx (by simpa using ha)

theorem latent_all (hw : ClockWeights (fun i => H.timePath X i ω) w) (hb : logShift 0 < b) :
    AllFrequencies w (fun i => H.latentLevel X ω i < b) :=
  logShift_report.deployment hw h.clock h.windows h.toTypical.latent_approx hb

theorem direct_only_all (hw : ClockWeights (fun i => H.timePath X i ω) w)
    (hab : below logShift b < below (fun z => 1 + z ^ 2) a) :
    AllFrequencies w (fun i => H.directLevel X ω i < a ∧ b < H.latentLevel X ω i) :=
  direct_report.reversal logShift_report hw h.clock h.windows
    h.toTypical.direct_approx h.toTypical.latent_approx hab

theorem latent_only_all (hw : ClockWeights (fun i => H.timePath X i ω) w)
    (hab : below (fun z => 1 + z ^ 2) a < below logShift b) :
    AllFrequencies w (fun i => H.latentLevel X ω i < b ∧ a < H.directLevel X ω i) :=
  logShift_report.reversal direct_report hw h.clock h.windows
    h.toTypical.latent_approx h.toTypical.direct_approx hab

end SupportedPath

end Rati.SLT.DiscountProbe.ProbePlan
