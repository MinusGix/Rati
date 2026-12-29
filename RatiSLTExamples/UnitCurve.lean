/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ExposureCurve
import RatiSLTExamples.UnitRecords

/-! # An explicit coefficient for individual and grouped records

At three times the exposure-based price scale, the limit is
one sixth of the continuous prior mass with separate people.
The grouped loss vanishes on the same scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}

theorem separated_limit (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0))
    (hp : 0 < p.val) (hp' : p.val < 1) :
    Tendsto (fun n => windowScale (S.exposure n) *
      bestRisk S.separate (equalMeanPrior p uniformWeight 0) (exposurePrice S 3) n)
      atTop (𝓝 ((1 - p.val) / 6)) := by
  have hi := boundedInfo_of_limit (Schedule.separate_weak hd)
  have hs' := S.separate_pooled.mpr hs
  have hh := exposure_price_limit hi hs' hp hp' (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 4) (hs'.weak_fisher (Schedule.separate_weak hd))
  have hc : transitionCurve p (3 / √4) / √4 = (1 - p.val) / 6 := by
    rw [show √(4 : ℝ) = 2 by norm_num, transitionCurve, max_eq_left (by norm_num)]
    ring
  rw [hc] at hh
  unfold exposurePrice at hh
  rwa [S.separate_exposure] at hh

theorem unitRecords_limits (hp : 0 < p.val) (hp' : p.val < 1) :
    let ρ := equalMeanPrior p uniformWeight 0
    Tendsto (fun n : ℕ => windowScale n * bestRisk unitRecords ρ unitPrice n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => windowScale n * bestRisk unitRecords.separate ρ unitPrice n) atTop
      (𝓝 ((1 - p.val) / 6)) := by
  rw [unitPrice_eq]
  constructor
  · have ht : Tendsto (fun i => info (unitRecords.m i) (unitRecords.d i)) atTop (𝓝 1) := by
      simp only [unitRecords_info]
      exact tendsto_const_nhds
    have hh := exposure_price_limit (boundedInfo_of_limit ht) unitRecords_pooled hp hp'
      (by norm_num : (0 : ℝ) < 3) (strongEfficiency_pos zero_lt_one)
      (unitRecords_pooled.strong_fisher zero_lt_one unitRecords_vanishing.limit ht)
    have hs := sqrt_pos.mpr (strongEfficiency_pos zero_lt_one)
    have ha : (3 : ℝ) / √(strongEfficiency 1) ≤ 1 :=
      (div_le_one hs).mpr (le_sqrt_of_sq_le unitRecords_efficiency.le)
    rw [transition_zero _ (by positivity) ha, zero_div] at hh
    simpa only [unitRecords_exposure] using hh
  simpa only [unitRecords_exposure] using separated_limit unitRecords_pooled
    unitRecords_vanishing.limit hp hp'

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
