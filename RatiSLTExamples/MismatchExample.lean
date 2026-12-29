/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.OffsetMismatch

/-! # Two learners, two populations, one price

Train with fixed interior mass or with odds exp(−√log B).
Each entry compares the two learners under a common law.
One direction costs a factor of 5/2. The other grows like
exp((1+o(1)) √log B).
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {p : unitInterval}

theorem mismatch_example (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) :
    let C := offsetPrice S 2
    let P := windowAtom S (-1)
    let Q := fun _ : ℕ => p
    let f := mixedPosterior S P C
    let g := mixedPosterior S Q C
    Tendsto (fun n => (P n).val) atTop (𝓝 0) ∧
    Tendsto (relativeRegret S C g P) atTop (𝓝 (5 / 2)) ∧
    Tendsto (relativeRegret S C f Q) atTop atTop ∧
    Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n))) atTop (𝓝 1) := by
  have h : AtOffset S (offsetPrice S 2) 2 := ⟨hi, hs, offsetPrice_limit hs 2⟩
  have ha := windowAtom_odds hs (-1)
  have hb := WindowOdds.fixed hs hp
  refine ⟨windowAtom_vanishes hs (by norm_num), ?_, ?_, ?_⟩
  · have he := h.overweight hb ha (by norm_num) (h.posterior hb)
    norm_num [windowPenalty] at he
    exact he
  · exact h.underweight ha hb (by norm_num) (h.posterior ha)
  simpa using h.regret_slope ha hb (by norm_num) (h.posterior ha)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
