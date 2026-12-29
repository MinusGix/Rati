/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherCoverage

/-! # Posterior ranks on an adaptive history

An interior true signal has uniform posterior ranks. The same
holds for its magnitude unless the signal vanishes. Every bounded
prior density continuous and positive at the truth is covered on
the same event.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open Fisher
variable {f : ℝ → ℝ}

def credibility (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (f : ℝ → ℝ) (S : Set ℝ) (n : ℕ) :=
  Fisher.probability (H.designs X ω n) (records X ω n) f S

def radialMass (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :=
  H.credibility X ω 1 (Icc (-|u|) |u|)

namespace NormalSignal
variable (h : H.NormalSignal u X ω)
include h

theorem truth_rank (hu : |u| < 1) (hf : LocalPrior f u) :
    NormalRank.Calibrated (H.fisherStep u X ω) (H.credibility X ω f (Iic u)) :=
  NormalRank.of_reverse h.weights h.moments ((h.regular hu).truth hf)

theorem magnitude_rank (hu : |u| < 1) (hn : u ≠ 0) (hf : LocalPrior f u) :
    NormalRank.Calibrated (H.fisherStep u X ω)
      (H.credibility X ω f (Icc (-|u|) |u|)) := by
  rcases hn.lt_or_gt with hs | hs
  · rw [abs_of_neg hs, neg_neg]
    exact NormalRank.of_rank h.weights h.moments ((h.regular hu).left_edge hf hs)
  rw [abs_of_pos hs]
  exact NormalRank.of_reverse h.weights h.moments ((h.regular hu).right_edge hf hs)

theorem radial_rank (hu : |u| < 1) (hn : u ≠ 0) :
    NormalRank.Calibrated (H.fisherStep u X ω) (H.radialMass u X ω) :=
  h.magnitude_rank hu hn (LocalPrior.flat _)

theorem coverage (hu : |u| < 1) (hf : LocalPrior f u)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hle : l ≤ r) :
    Tendsto (fraction (H.fisherStep u X ω) (fun i =>
      H.credibility X ω f (Iic u) i ∈ Icc l r)) atTop (𝓝 (r - l)) :=
  (h.truth_rank hu hf).band h.weights hl hr hle

end NormalSignal
end Rati.SLT.DiscountProbe.ProbePlan
