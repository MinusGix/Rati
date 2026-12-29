/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.WindowOdds
import RatiSLT.ProfileTolerance

/-! # An exact risk profile in price and prior coordinates

The prior correction adds to the signed price margin
before taking its positive part. The relative approximation
remains exact along oscillating price sequences.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {P : ℕ → unitInterval} {p : unitInterval}
    {c a b u : ℝ}

theorem WindowOdds.range (h : WindowOdds S P u) (hw : InWindow S C)
    (hi : BoundedInfo S) (hs : Pooled S 1) : FisherRange S P C := by
  have ht := (h.stake hw hi hs).eventually_lt_const (lt_add_one u)
  refine hw.range hi hs (h.interior.mono fun _ hn => hn.2) (L := 2) ?_
  filter_upwards [ht, (window_root_log.comp hs.exposure).eventually (eventually_ge_atTop (u + 1))]
    with n hn hl
  simp only [Function.comp_apply] at hl
  linarith

theorem WindowOdds.gap (h : WindowOdds S P u) (hw : InWindow S C)
    (hi : BoundedInfo S) (hs : Pooled S 1) :
    Tendsto (fun n => fisherGap S (P n) n (C n) - max (priceMargin S n (C n) + u) 0)
      atTop (𝓝 0) := by
  have ht := ((h.stake hw hi hs).add (hw.oracle_error hi hs)).sub_const u
  rw [add_zero, sub_self] at ht
  simp_rw [fisherGap_eq]
  apply max_close
  exact ht.congr fun n => by
    unfold priceMargin fisherScale switchPoint
    simp only [div_eq_mul_inv]
    ring

theorem WindowOdds.profile (h : WindowOdds S P u) (hw : InWindow S C)
    (hi : BoundedInfo S) (hs : Pooled S 1) :
    Tendsto (fun n => switchRisk S (P n) n (C n) / fisherUnit S (P n) n (C n) /
      windowPenalty (priceMargin S n (C n) + u)) atTop (𝓝 1) :=
  profile_rescale (h.gap hw hi hs) ((h.range hw hi hs).ratio hi)

theorem WindowOdds.action (h : WindowOdds S P u) (hw : InWindow S C)
    (hi : BoundedInfo S) (hs : Pooled S 1) :
    Tendsto (fun n => fisherScale S n *
      (posteriorFrequency S (P n) n (C n) - switchPoint (C n)) -
        max (priceMargin S n (C n) + u) 0) atTop (𝓝 0) := by
  have hh := ((h.range hw hi hs).action hi).add (h.gap hw hi hs)
  rw [add_zero] at hh
  exact hh.congr fun n => by unfold fisherGap; ring

theorem InWindow.exact (hw : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => switchRisk S p n (C n) / fisherUnit S p n (C n) /
      windowPenalty (priceMargin S n (C n))) atTop (𝓝 1) := by
  simpa only [add_zero] using (WindowOdds.fixed hs hp).profile hw hi hs

theorem InWindow.no_atom (hw : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    FisherRange S (fun _ => 0) C := by
  refine hw.range hi hs (.of_forall fun _ => zero_lt_one) (L := 0) ?_
  exact .of_forall fun _ => by simp [switchLog]

theorem InWindow.exact_slab (hw : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    Tendsto (fun n => switchRisk S 0 n (C n) / fisherUnit S 0 n (C n)) atTop (𝓝 1) := by
  refine ((hw.no_atom hi hs).ratio hi).congr' ?_
  filter_upwards [(hw.grows hs).eventually (eventually_ge_atTop 0)] with n hn
  simp [fisherGap_eq, switchLog, max_eq_right (neg_nonpos.mpr
    (by positivity : 0 ≤ √(S.contaminationFisher n) / (1 + C n)))]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
