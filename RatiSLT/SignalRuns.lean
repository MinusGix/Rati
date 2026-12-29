/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherWindows
import Rati.Learning.RankWindows

/-! # Rank and reward decisions over long windows

The same history supports conclusions for the increments of Fisher
information, the squared probes and, for decreasing probe magnitudes,
ordinary observations. All statements hold simultaneously over the
interior prices and the admissible priors.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
open Fisher Tube
variable {w : ℕ → ℝ}
variable {J : ProbePlan}

structure SignalRuns (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (J : ProbePlan) :
    Prop extends H.NormalSignal u X ω where
  clock : Clock (fun i => J.timePath X i ω)
  windows : ∀ z, Windows (H.fisherScore u X ω) (fun i => J.timePath X i ω) z

theorem SupportedSignal.probe_runs (h : H.SupportedSignal u X ω) :
    H.SignalRuns u X ω H :=
  ⟨h.toNormalSignal, h.clock, h.windows⟩

theorem SupportedSignal.fisher_runs (h : H.SupportedSignal u X ω) :
    H.SignalRuns u X ω (H.fisherPlan u) :=
  ⟨h.toNormalSignal, h.information_clock h.valid, h.fisher_windows⟩

namespace SignalRuns
variable (h : H.SignalRuns u X ω J)
include h

theorem increments : ClockWeights (fun i => J.timePath X i ω) (J.infoStep X ω) :=
  of_increments h.clock (fun n => J.time_succ X n ω)

theorem counts (hd : Antitone (J.infoStep X ω)) :
    ClockWeights (fun i => J.timePath X i ω) count :=
  of_decreasing h.clock (fun n => J.time_succ X n ω) hd

variable (hu : |u| < 1)
include hu

theorem truth (hf : LocalPrior f u) :
    NormalRank.Runs (H.credibility X ω f (Iic u)) (fun i => J.timePath X i ω) :=
  NormalRank.reverse_runs h.clock h.windows ((h.regular hu).truth hf)

theorem magnitude (hn : u ≠ 0) (hf : LocalPrior f u) :
    NormalRank.Runs (H.credibility X ω f (Icc (-|u|) |u|)) (fun i => J.timePath X i ω) := by
  rcases hn.lt_or_gt with hs | hs
  · rw [abs_of_neg hs, neg_neg]
    exact NormalRank.runs h.clock h.windows ((h.regular hu).left_edge hf hs)
  rw [abs_of_pos hs]
  exact NormalRank.reverse_runs h.clock h.windows ((h.regular hu).right_edge hf hs)

theorem radial (hn : u ≠ 0) :
    NormalRank.Runs (H.radialMass u X ω) (fun i => J.timePath X i ω) :=
  h.magnitude hu hn (LocalPrior.flat _)

variable (hw : ClockWeights (fun i => J.timePath X i ω) w)
include hw

theorem coverage_all (hf : LocalPrior f u) (hl : 0 < l) (hr : r ≤ 1) (hle : l < r) :
    AllFrequencies w (fun i => H.credibility X ω f (Iic u) i ∈ Icc l r) :=
  (h.truth hu hf).coverage h.clock hw hl hr hle

theorem deployment_all [IsFiniteMeasure μ] (hn : u ≠ 0)
    (ho : 0 < outerMass μ |u|) (he : 0 < edgeMass μ |u|)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    AllFrequencies w (fun i => H.latentLoss X ω μ i < Edge.cost μ |u| p) :=
  (h.radial hu hn).deploy h.clock hw (h.cost_response hu hn ho)
    (cost_decreasing (abs_pos.mpr hn) ho he) hp

end SignalRuns
end Rati.SLT.DiscountProbe.ProbePlan
