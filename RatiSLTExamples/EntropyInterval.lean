/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EqualizerCost

/-! # The robust decision for two priors merging in relative entropy

The lighter posterior can pay a diverging factor while the
heavier one attains the optimal finite limit. An exactly
balanced lottery still pays that factor at the heavy end.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
open DecisionInterval
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {R : ℕ → unitInterval}

theorem WindowOdds.eventually_lt (hp : WindowOdds S P v) (hq : WindowOdds S Q z)
    (hs : Pooled S 1) (hz : v < z) : ∀ᶠ n in atTop, P n < Q n := by
  filter_upwards [(hp.ratio_top hq hs hz).eventually (eventually_gt_atTop 1), hp.interior]
    with n hn he
  exact lt_of_not_ge fun hw => ((one_lt_div (atomOdds_pos he)).mp hn).not_ge
    (atomOdds_mono hw he.2)

theorem AtOffset.interval_gap (h : AtOffset S C u) (hp : WindowOdds S P (-u))
    (hq : WindowOdds S Q z) (hd : 0 < d) (hgap : u + z = d) :
    Tendsto (intervalValue S C P Q) atTop (𝓝 (1 + d ^ 2)) ∧
    Tendsto (intervalRegret S C (mixedPosterior S Q C) P Q) atTop (𝓝 (1 + d ^ 2)) ∧
    Tendsto (relativeRegret S C (mixedPosterior S P C) Q) atTop atTop := by
  have hv : -u < z := by linarith
  have he := (hp.eventually_lt hq h.pooled hv).mono fun _ hn => hn.le
  have ha := hp.above_floor h.pooled (u := u) le_rfl
  have hb := hq.above_floor h.pooled hv.le
  have ht : windowPenalty (u + z) / windowPenalty (u + -u) = 1 + d ^ 2 := by
    rw [hgap, add_neg_cancel, windowPenalty, windowPenalty, max_eq_left hd.le, max_self,
      zero_pow (by decide : 2 ≠ 0), add_zero, div_one]
  rw [← ht]
  exact ⟨h.interval_limit ha hb he, h.upper_prior ha hb he, h.posterior_underweight ha hb hv⟩

theorem entropy_interval (hi : BoundedInfo S) (hs : Pooled S 1) (r : ℝ) (hd : 0 < d) :
    let C := offsetPrice S (r + 1 + d)
    let P := windowAtom S (-(r + 1 + d))
    let Q := windowAtom S (-(r + 1))
    Tendsto (intervalValue S C P Q) atTop (𝓝 (1 + d ^ 2)) ∧
    Tendsto (intervalRegret S C (mixedPosterior S Q C) P Q) atTop (𝓝 (1 + d ^ 2)) ∧
    Tendsto (relativeRegret S C (mixedPosterior S P C) Q) atTop atTop := by
  have h : AtOffset S (offsetPrice S (r + 1 + d)) (r + 1 + d) :=
    ⟨hi, hs, offsetPrice_limit hs _⟩
  exact h.interval_gap (windowAtom_odds hs _) (windowAtom_odds hs (-(r + 1))) hd (by ring)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
