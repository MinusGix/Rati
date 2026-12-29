/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformMismatch

/-! # Arbitrarily fast entropy agreement with arbitrarily costly mismatch

The two rates can be prescribed independently on the square
root log exposure scale. The same learner has low absolute
regret over the whole family, yet switching its training and
evaluation priors changes a divergent ratio into a finite one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem WindowOdds.above_floor (hp : WindowOdds S P v) (hs : Pooled S 1) (hv : -u ≤ v) :
    EffectiveOdds S P u v := by
  simpa only [max_eq_left hv] using hp.effective hs u

theorem AtOffset.entropy_gap (h : AtOffset S C u) (hp : WindowOdds S P (-u))
    (hq : WindowOdds S Q z) (hr : 0 < r) (hsmall : r + z < 0) (hd : 0 < d)
    (hgap : u + z = d) :
    let f := mixedPosterior S P C
    let g := mixedPosterior S Q C
    MergesInKL (switchPrior P) (switchPrior Q) ∧
    MergesInKL (switchPrior Q) (switchPrior P) ∧
    Tendsto (fun n => exp (r * √(log (S.exposure n))) * (priorKL P Q n + priorKL Q P n))
      atTop (𝓝 0) ∧
    Tendsto (maximumPriorRisk S C f) atTop (𝓝 0) ∧
    Tendsto (maximumPriorRisk S C g) atTop (𝓝 0) ∧
    Tendsto (relativeRegret S C f Q) atTop atTop ∧
    Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n))) atTop (𝓝 d) ∧
    Tendsto (relativeRegret S C g P) atTop (𝓝 (1 + d ^ 2)) := by
  have hs := h.pooled
  have hv : -u < z := by linarith
  have hz : z < 0 := by linarith
  have ha := hp.above_floor hs (u := u) le_rfl
  have hb := hq.above_floor hs hv.le
  refine ⟨hp.merge hq hs (hv.trans hz) hz, hq.merge hp hs hz (hv.trans hz),
    hp.kl_decay hq hs (by rw [max_eq_right hv.le]; linarith), h.maximum_prior_zero ha,
    h.maximum_prior_zero hb, h.posterior_underweight ha hb hv, ?_, ?_⟩
  · have he := h.posterior_mismatch ha hb
    rwa [show z - -u = d by linarith, max_eq_left hd.le] at he
  have he := h.posterior_overweight hb ha hv
  rw [hgap, add_neg_cancel, windowPenalty, windowPenalty, max_eq_left hd.le, max_self,
    zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at he
  exact he

theorem entropy_separation (hi : BoundedInfo S) (hs : Pooled S 1)
    (hr : 0 < r) (hd : 0 < d) :
    let u := r + 1 + d
    let C := offsetPrice S u
    let P := windowAtom S (-u)
    let Q := windowAtom S (-(r + 1))
    let f := mixedPosterior S P C
    let g := mixedPosterior S Q C
    MergesInKL (switchPrior P) (switchPrior Q) ∧
    MergesInKL (switchPrior Q) (switchPrior P) ∧
    Tendsto (fun n => exp (r * √(log (S.exposure n))) * (priorKL P Q n + priorKL Q P n))
      atTop (𝓝 0) ∧
    Tendsto (maximumPriorRisk S C f) atTop (𝓝 0) ∧
    Tendsto (maximumPriorRisk S C g) atTop (𝓝 0) ∧
    Tendsto (relativeRegret S C f Q) atTop atTop ∧
    Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n))) atTop (𝓝 d) ∧
    Tendsto (relativeRegret S C g P) atTop (𝓝 (1 + d ^ 2)) := by
  have h : AtOffset S (offsetPrice S (r + 1 + d)) (r + 1 + d) :=
    ⟨hi, hs, offsetPrice_limit hs _⟩
  exact h.entropy_gap (windowAtom_odds hs _) (windowAtom_odds hs (-(r + 1))) hr
    (by linarith) hd (by ring)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
