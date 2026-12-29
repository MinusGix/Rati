/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WorstPrior

/-! # Transporting a decision rule along a map of experiments

Each state has a counterpart with the same observations after
relabeling. If every decision there can be implemented here with
a uniform loss factor, the Bayes risks obey the same comparison.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W V Y Z B C : Type*} [MeasurableSpace W] [MeasurableSpace V]
    [Fintype Y] [Fintype Z] [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    {P : LawFamily W Y} {Q : LawFamily V Z} {L : W → B → ℝ} {H : V → C → ℝ}
    {f : W → V} {a : ℝ}

theorem optimalRisk_transport (hl : BoundedLoss L) (hh : BoundedLoss H)
    (hf : Measurable f) (e : Y ≃ Z) (h : C → B)
    (he : ∀ w y, Q.law (f w) (e y) = P.law w y)
    (hc : ∀ w b, L w (h b) ≤ a * H (f w) b) (π : ProbabilityMeasure W) :
    P.optimalRisk (π : Measure W) L ≤ a * Q.optimalRisk (π.map f : Measure V) H := by
  let d := Q.posteriorAction (π.map f : Measure V) H
  have hi := Q.actionLoss_integrable (π := (π.map f : Measure V)) hh d
  have hj := P.actionLoss_integrable (π := (π : Measure W)) hl (h ∘ d ∘ e)
  refine (P.optimalRisk_le hl (h ∘ d ∘ e)).trans ?_
  change _ ≤ a * Q.policyRisk (π.map f : Measure V) H d
  rw [ProbabilityMeasure.toMeasure_map] at hi
  rw [policyRisk, policyRisk, ProbabilityMeasure.toMeasure_map,
    integral_map hf.aemeasurable hi.aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono hj ((hi.comp_measurable hf).const_mul _) fun w => ?_
  simp only [Function.comp_apply, ProbDist.expect]
  rw [← e.sum_comp (fun z => Q.law (f w) z * H (f w) (d z)), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [he, mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (hc _ _) ((P.law _).nonneg _)

theorem worstRisk_transport [Nonempty (ProbabilityMeasure W)]
    (hl : BoundedLoss L) (hh : BoundedLoss H) (ha : 0 ≤ a)
    (hf : Measurable f) (e : Y ≃ Z) (h : C → B)
    (he : ∀ w y, Q.law (f w) (e y) = P.law w y)
    (hc : ∀ w b, L w (h b) ≤ a * H (f w) b) :
    P.worstRisk L ≤ a * Q.worstRisk H :=
  ciSup_le fun π => (optimalRisk_transport hl hh hf e h he hc π).trans
    (mul_le_mul_of_nonneg_left (Q.le_worstRisk hh _) ha)

end Rati.SLT.LawFamily
