/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorStability
import Rati.Condensation.OptimalPeak

/-!
# A uniform gap between peak and mean information

The posterior statistic is continuous even at the boundary.
All near minimizers pay a positive price at the peak, however
many forecast labels they use.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}
    {x : Bool → E → X}
open Function
open Local

theorem mean_average (h : ν.Push μ p) (s : F → S) :
    ν.p.expect (fun v => mean μ (ν.posterior p s (s v))) = μ.H id - ν.given p s := by
  have e : ν.p.expect (fun w => -log (μ.p (p w))) = μ.H id := by
    rw [show ν.p.expect (fun w => -log (μ.p (p w))) =
      μ.p.expect (fun z => -log (μ.p z)) from h.expect (fun z => -log (μ.p z))]
    simp only [H,id_eq,show μ.mass id = μ.p.prob from funext μ.push_id,ProbDist.expect]
  unfold mean
  rw [ProbDist.expect_sub,ν.posterior_score p s (fun z => -log (μ.p z)),ν.posterior_entropy]
  exact congrArg (· - ν.given p s) e

variable [Nonempty E]

def spread (μ : Law E) (q : E → ℝ) := peak μ q - mean μ q

theorem spread_le (h : ν.Push μ p) (s : F → S) :
    0 ≤ ν.p.expect (fun w => spread μ (ν.posterior p s (s w))) := by
  unfold spread
  rw [ProbDist.expect_sub,mean_average h]
  exact sub_nonneg.mpr (peak_average h s)

theorem near_peak (μ : Law E) (x : Bool → E → X) (r : 0 < singleRate μ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {F S : Type} [Fintype F] {ν : Law F} {p : F → E}
      (h : ν.Push μ p) (s : F → S), price x h s < singleRate μ x + δ →
      δ ≤ ν.p.expect (fun w => spread μ (ν.posterior p s (s w))) := by
  apply stable_statistic μ x ((peak_continuous μ).sub (mean_continuous μ))
  intro F S _ ν p h s o
  simp only [Pi.sub_apply]
  rw [ProbDist.expect_sub,mean_average h]
  exact sub_pos.mpr (optimal_peak h r o)

end Rati.Condensation.TwoReader.Experiment
