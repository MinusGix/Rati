/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionSplit
import RatiSLTExamples.UnitCurve

/-! # Grouping the same signs restores uniform prediction

At the price used for the logarithmic grouping example,
separate records incur limiting maximum conditional regret
two. Grouping yields zero, using the same prediction prior.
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
variable {K d q : ℝ}

theorem exposure_relative (hs : Pooled S 1) (b : ℝ) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n) :
    Tendsto (fun n => exposurePrice S b n / criticalSwitch S n) atTop (𝓝 (b / √r)) := by
  refine ((tendsto_const_nhds (x := b)).div (critical_ratio hs hr he)
    (sqrt_pos.mpr hr).ne').congr fun n => ?_
  rw [Pi.div_apply, div_div_eq_mul_div, exposurePrice]

theorem maximum_exposure_price (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n) :
    Tendsto (fun n => posteriorMaximum S p n (exposurePrice S b n))
      atTop (𝓝 (4 * max (b / √r - 1) 0)) :=
  (prediction_split hi hs hp hp' (div_pos hb (sqrt_pos.mpr hr))
    (exposure_relative hs b hr he)).2.1

theorem separated_maximum (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0))
    (hp : 0 < p.val) (hp' : p.val < 1) :
    Tendsto (fun n => posteriorMaximum S.separate p n (exposurePrice S 3 n))
      atTop (𝓝 2) := by
  have hi := boundedInfo_of_limit (Schedule.separate_weak hd)
  have hs' := S.separate_pooled.mpr hs
  have hh := maximum_exposure_price hi hs' hp hp' (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 4) (hs'.weak_fisher (Schedule.separate_weak hd))
  unfold exposurePrice at hh
  rw [S.separate_exposure, show 4 * max (3 / √(4 : ℝ) - 1) 0 = 2 by norm_num] at hh
  exact hh

theorem unitRecords_maxima (hp : 0 < p.val) (hp' : p.val < 1) :
    Tendsto (fun n => posteriorMaximum unitRecords p n (unitPrice n)) atTop (𝓝 0) ∧
    Tendsto (fun n => posteriorMaximum unitRecords.separate p n (unitPrice n))
      atTop (𝓝 2) := by
  rw [unitPrice_eq]
  refine ⟨?_, separated_maximum unitRecords_pooled unitRecords_vanishing.limit hp hp'⟩
  have ht : Tendsto (fun i => info (unitRecords.m i) (unitRecords.d i)) atTop (𝓝 1) := by
    simp only [unitRecords_info]
    exact tendsto_const_nhds
  have hh := maximum_exposure_price (boundedInfo_of_limit ht) unitRecords_pooled hp hp'
    (by norm_num : (0 : ℝ) < 3) (strongEfficiency_pos zero_lt_one)
    (unitRecords_pooled.strong_fisher zero_lt_one unitRecords_vanishing.limit ht)
  have hs := sqrt_pos.mpr (strongEfficiency_pos zero_lt_one)
  have ha := (div_le_one hs).mpr (le_sqrt_of_sq_le unitRecords_efficiency.le)
  rwa [max_eq_right (sub_nonpos.mpr ha), mul_zero] at hh

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
