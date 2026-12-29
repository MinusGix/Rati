/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformExponent
import RatiSLTExamples.UnitMaximum

/-! # The grouping gain under a uniform prediction constraint

At the matched price, keeping the same number of signs in
whole records improves the best average power from two
ninths to one half when worst regret must vanish.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {p : unitInterval} {α : ℝ}

theorem separated_frontier (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0))
    (hp : 0 < p.val) (hp' : p.val < 1) :
    UniformExponent S.separate p (exposurePrice S 3) α ↔ α ≤ 2 / 9 := by
  have hi := boundedInfo_of_limit (Schedule.separate_weak hd)
  have hs' := S.separate_pooled.mpr hs
  have he := exposure_relative hs' 3 (by norm_num : (0 : ℝ) < 4)
    (hs'.weak_fisher (Schedule.separate_weak hd))
  unfold exposurePrice at he
  rw [S.separate_exposure, show √(4 : ℝ) = 2 by norm_num] at he
  rw [uniform_exponent (C := exposurePrice S 3) hi hs' hp hp' (show (0 : ℝ) < 3 / 2 by norm_num) he]
  norm_num

theorem unitRecords_frontier (hp : 0 < p.val) (hp' : p.val < 1) :
    (UniformExponent unitRecords p unitPrice α ↔ α ≤ 1 / 2) ∧
    (UniformExponent unitRecords.separate p unitPrice α ↔ α ≤ 2 / 9) := by
  rw [unitPrice_eq]
  refine ⟨?_, separated_frontier unitRecords_pooled unitRecords_vanishing.limit hp hp'⟩
  have ht : Tendsto (fun i => info (unitRecords.m i) (unitRecords.d i)) atTop (𝓝 1) := by
    simp only [unitRecords_info]
    exact tendsto_const_nhds
  have he := exposure_relative unitRecords_pooled 3 (strongEfficiency_pos zero_lt_one)
    (unitRecords_pooled.strong_fisher zero_lt_one unitRecords_vanishing.limit ht)
  have hs := sqrt_pos.mpr (strongEfficiency_pos zero_lt_one)
  have ha := (div_le_one hs).mpr (le_sqrt_of_sq_le unitRecords_efficiency.le)
  have hb := div_pos (show (0 : ℝ) < 3 by norm_num) hs
  rw [uniform_exponent (boundedInfo_of_limit ht) unitRecords_pooled hp hp' hb he,
    min_eq_left]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [pow_le_one₀ hb.le ha (n := 2)]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
