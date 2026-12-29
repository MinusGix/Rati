/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.RelativeRegret

/-! # Misspecifying the odds of a pure population

The ratio for a smaller target atom has a finite limit.
In the reverse direction crossing the frontier makes
relative regret diverge at a sharp subpower rate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.overweight (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hq : WindowOdds S Q z) (hz : z < v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v)))) :
    Tendsto (relativeRegret S C f Q) atTop (𝓝 (windowPenalty (u + v) / windowPenalty (u + z))) :=
  h.relative_limit hq (h.smaller_odds hp hq hz hf)

theorem AtOffset.underweight (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hq : WindowOdds S Q z) (hz : max v (-u) < z)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v)))) :
    Tendsto (relativeRegret S C f Q) atTop atTop := by
  refine h.relative_diverges hq (.of_limit (h.slab_limit hp hf)) ?_
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hz
  have he : max (u + v) 0 < u + z := max_lt (by linarith) (by linarith)
  rw [windowPenalty, windowPenalty, max_eq_left (a := u + z) (by linarith)]
  exact add_lt_add_right (pow_lt_pow_left₀ he (le_max_right _ _) (by decide : 2 ≠ 0)) _

theorem AtOffset.regret_slope (h : AtOffset S C u) (hp : WindowOdds S P v)
    (hq : WindowOdds S Q z) (hv : 0 ≤ u + v)
    (hf : Tendsto (fun n => scaledPolicy S C f n (P n)) atTop (𝓝 (windowPenalty (u + v)))) :
    Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n)))
      atTop (𝓝 (max (z - v) 0)) :=
  h.relative_log hq
    (h.mismatch_limit hq (.of_limit (h.slab_limit hp hf)) (h.confidence hp hf) hv)

theorem AtOffset.boundary (h : AtOffset S C u) (hp : WindowOdds S P (-u)) :
    let f := mixedPosterior S P C
    Tendsto (fun n => scaledPolicy S C f n 0) atTop (𝓝 1) ∧
    AlarmConfidence S f (-u) ∧
    ∀ {Q : ℕ → unitInterval} {z : ℝ}, WindowOdds S Q z →
      Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n)))
        atTop (𝓝 (max (z + u) 0)) := by
  refine ⟨?_, h.confidence hp (h.posterior hp), fun {_} {_} hq => ?_⟩
  · simpa [windowPenalty] using h.slab_limit hp (h.posterior hp)
  simpa only [sub_neg_eq_add] using h.regret_slope hp hq (by simp) (h.posterior hp)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
