/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MaximumPrice

/-! # An atom of mass one

Even a wildly atypical record has strictly positive
probability under the pure high population. A prior
supported there predicts high on every record.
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

theorem pure_prediction (hp : p.val = 1) (hn : 0 < S.exposure n)
    (hc : 0 ≤ c) (i : S.Retained n) : posteriorSwitch S p n c i = true := by
  let f := posteriorSwitch S p n c
  have hh := (switch_fixed p hn hc).2
  have he : switchRisk S p n c = 4 * miss (contaminationLaw S n 0) f := by
    refine (switch_policy S n p hc f).trans ?_
    rw [cutRisk_miss_zero _ _ (switch_mem hc).1, hp, switchPoint]
    field_simp
    ring
  rw [he, switchUnit, hp, sub_self, zero_mul, zero_div, mul_zero, zero_mul] at hh
  have hz : miss (contaminationLaw S n 0) f ≤ 0 := by linarith only [hh]
  by_contra! hi
  have h₁ : f i = false := Bool.eq_false_iff.mpr hi
  have h₂ : contaminationLaw S n 0 i ≤ miss (contaminationLaw S n 0) f := by
    let g (j) := contaminationLaw S n 0 j * (if f j then (0 : ℝ) else 1)
    have hg (j) (_ : j ∈ Finset.univ) : 0 ≤ g j :=
      mul_nonneg ((contaminationLaw S n 0).nonneg _) (by split <;> norm_num)
    exact (show contaminationLaw S n 0 i = g i by simp [g, h₁]).trans_le
      (Finset.single_le_sum hg (Finset.mem_univ i))
  exact (S.pooled_positive n _ i).not_ge (h₂.trans hz)

theorem pure_maximum (hp : p.val = 1) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    posteriorMaximum S p n c = 4 * c := by
  have he : posteriorSwitch S p n c = fun _ => true := funext (pure_prediction hp hn hc)
  have hf (x : unitInterval) :
      cutRisk (contaminationLaw S n) (fun _ => true) (switchPoint c) x =
      max (x.val - switchPoint c) 0 := by
    simp [cutRisk, cutLoss, ProbDist.expect_const]
  have hw := sub_nonneg.mpr (switch_mem hc).2
  have hh : maxCut (contaminationLaw S n) (fun _ => true) (switchPoint c) =
      1 - switchPoint c := by
    refine le_antisymm (ciSup_le fun x => ?_) ?_
    · rw [hf]
      exact max_le (by linarith only [x.property.2]) hw
    have ht := cutRisk_le_maxCut (continuous_contaminationLaw S n)
      (fun _ => true) (switchPoint c) 1
    rwa [hf, show (1 : unitInterval).val = 1 from rfl, max_eq_left hw] at ht
  rw [posteriorMaximum, he, segmentMaximum, hh, switchPoint]
  field_simp
  ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
