/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.StakeOffset
import RatiSLTExamples.OffsetDivergence
import RatiSLTExamples.OffsetMismatch

/-! # One price-adaptive prior for each confidence budget

Multiply the cutoff odds by exp(d √log B). At a finite
price offset u the prior offset is d − u. The learner
therefore uses neither u nor the evaluation prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def tiltedMass (S : Schedule) (C : ℕ → ℝ) (d : ℝ) (n : ℕ) :=
  stakeMass (S.exposure n) (C n)
    (exp (d * √(log (S.exposure n))) * (exp (switchKL S n (C n)) - 1))

def tiltedRule (S : Schedule) (C : ℕ → ℝ) (d : ℝ) :=
  mixedPosterior S (tiltedMass S C d) C

theorem tiltedMass_zero (S : Schedule) (C : ℕ → ℝ) :
    tiltedMass S C 0 = fun n => cutoffMass S n (C n) := by
  funext n
  simp [tiltedMass, cutoffMass]

theorem tiltedRule_zero (S : Schedule) (C : ℕ → ℝ) :
    tiltedRule S C 0 = cutoffRule S C := by
  rw [tiltedRule, tiltedMass_zero]
  rfl

theorem AtOffset.divergence (h : AtOffset S C u) :
    LogOffset S.exposure (fun n => exp (switchKL S n (C n))) (-u) :=
  quadratic_offset h.pooled.exposure h.oracle (h.window.kl_error h.bounded h.pooled)

theorem AtOffset.tilt (h : AtOffset S C u) (d : ℝ) :
    WindowOdds S (tiltedMass S C d) (d - u) := by
  rw [sub_eq_add_neg]
  exact h.window.stake_odds h.pooled
    ((h.divergence.sub_one h.pooled.exposure).shift h.pooled.exposure d)

theorem AtOffset.cutoff (h : AtOffset S C u) :
    WindowOdds S (fun n => cutoffMass S n (C n)) (-u) := by
  simpa only [tiltedMass_zero, zero_sub] using h.tilt 0

theorem AtOffset.cutoff_frontier (h : AtOffset S C u) :
    Tendsto (fun n => scaledPolicy S C (cutoffRule S C) n 0) atTop (𝓝 1) ∧
    AlarmConfidence S (cutoffRule S C) (-u) ∧
    ∀ {Q : ℕ → unitInterval} {z : ℝ}, WindowOdds S Q z →
      Tendsto (fun n => log (relativeRegret S C (cutoffRule S C) Q n) / √(log (S.exposure n)))
        atTop (𝓝 (max (z + u) 0)) :=
  h.boundary h.cutoff

theorem AtOffset.tilt_frontier (h : AtOffset S C u) (d : ℝ) :
    Tendsto (fun n => scaledPolicy S C (tiltedRule S C d) n 0) atTop (𝓝 (windowPenalty d)) ∧
      AlarmConfidence S (tiltedRule S C d) (d - u) := by
  have hp := h.tilt d
  refine ⟨?_, h.confidence hp (h.posterior hp)⟩
  simpa only [show u + (d - u) = d by ring, tiltedRule] using h.slab_limit hp (h.posterior hp)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
