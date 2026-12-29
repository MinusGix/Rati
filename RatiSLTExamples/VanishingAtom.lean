/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.OffsetExperiment

/-! # The cost of a vanishing prior atom

Compare Bayes regrets for two priors at the same price.
One prior has a shrinking atom at the endpoint. The other
is uniform. The ratio can have any limit at least one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {P : ℕ → unitInterval} {p : unitInterval} {C : ℕ → ℝ} {c u v : ℝ}

theorem WindowOdds.relative_limit (h : WindowOdds S P v) (hi : BoundedInfo S)
    (hs : Pooled S 1) (hu : Tendsto (fun n => informationOffset S n (C n)) atTop (𝓝 u))
    {a : ℝ} (hp : Tendsto (fun n => (P n).val) atTop (𝓝 a)) :
    Tendsto (fun n => switchRisk S (P n) n (C n) / switchRisk S 0 n (C n)) atTop
      (𝓝 ((1 - a) * windowPenalty (u + v))) := by
  have hw := (critical_window hi hs).of_ratio hs zero_lt_one (offset_relative hi hs hu)
  have hh := ((hp.const_sub 1).mul (h.constant hi hs hu)).div
    (hw.exact_slab hi hs) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hs.fisher.eventually (eventually_gt_atTop 0), h.interior,
    (hw.grows hs).eventually (eventually_gt_atTop 0)] with n hn hp' hc
  have he := sub_pos.mpr hp'.2
  simp only [Pi.div_apply, fisherUnit, show (0 : unitInterval).val = 0 from rfl, sub_zero, one_mul]
  field_simp

theorem vanishing_penalty (hi : BoundedInfo S) (hs : Pooled S 1) (hv : v < 0) (u : ℝ) :
    Tendsto (fun n => (windowAtom S v n).val) atTop (𝓝 0) ∧
    Tendsto (fun n => switchRisk S (windowAtom S v n) n (offsetPrice S u n) /
      switchRisk S 0 n (offsetPrice S u n)) atTop (𝓝 (windowPenalty (u + v))) := by
  have hp := windowAtom_vanishes hs hv
  exact ⟨hp, by simpa only [sub_zero, one_mul] using
    (windowAtom_odds hs v).relative_limit hi hs (offsetPrice_limit hs u) hp⟩

theorem any_vanishing_penalty (hi : BoundedInfo S) (hs : Pooled S 1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ u : ℝ, Tendsto (fun n => (windowAtom S (-1) n).val) atTop (𝓝 0) ∧
      Tendsto (fun n => switchRisk S (windowAtom S (-1) n) n (offsetPrice S u n) /
        switchRisk S 0 n (offsetPrice S u n)) atTop (𝓝 r) := by
  refine ⟨√(r - 1) + 1, ?_⟩
  have hh := vanishing_penalty hi hs (by norm_num : (-1 : ℝ) < 0) (√(r - 1) + 1)
  rw [add_neg_cancel_right, windowPenalty, max_eq_left (sqrt_nonneg _),
    sq_sqrt (sub_nonneg.mpr hr), add_sub_cancel] at hh
  exact hh

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
