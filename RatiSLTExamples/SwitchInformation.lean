/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ContaminationSwitch
import RatiSLT.PanelGeometry

/-! # Testing pure versus contaminated populations

The entropy scale is available from one-person record laws
and headcounts. The constants are uniform over all horizons
under the bound on information per person.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}

theorem contamination_joint (S : Schedule) (n : ℕ) (v : unitInterval) :
    contaminationLaw S n v =
      joint (S.people n) (S.person n) ((mixtures Signal).mix (point high) (point low) v.val) := by
  rw [contaminationLaw, contamination_path, S.pooled_joint]
  have he : (mixtures Signal).mix (point high) (point low) v.val =
      path (point high) (point low) v := by
    change LawFamily.segment (point high) (point low) v.val = _
    simp only [path, LawFamily.segment, projIcc_of_mem _ v.property]
  rw [he]

theorem contamination_info (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n, panelInfo (S.people n) (S.person n) (point high) (point low) ≤
      A * S.exposure n := by
  obtain ⟨L, hL, hu⟩ := hi.per_record
  let A := 4 * cosh L ^ 2 * exp (4 * cosh L ^ 2 * L ^ 2)
  have hA : 0 < A := by have := cosh_pos L; unfold A; positivity
  refine ⟨A * 2 ^ 2, by positivity, fun n => ?_⟩
  rw [panelInfo, Schedule.exposure, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := endpoint_reference_distance (zero_le_one.trans hL) (hu i) (point low)
  rw [show meanGap (point low) = 2 by norm_num [meanGap, point_moment, low]] at hh
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (S.N i))).trans_eq ?_
  unfold A
  ring

theorem contamination_geometry (hi : BoundedInfo S) :
    ∃ k > (0 : ℝ), ∃ L > (0 : ℝ), ∀ n,
      Geometry (contaminationLaw S n) (S.exposure n) k L := by
  obtain ⟨b, hb, hl⟩ := hi.segment_separation
  obtain ⟨A, hA, hu⟩ := contamination_info hi
  refine ⟨gateRate b A, gateRate_pos hb hA, 4 * A, by positivity,
    fun n => panel_geometry (S.person_affine n) (fun _ _ => record_positive _ _ _)
      (fun _ _ => record_positive _ _ _) ?_ (contamination_joint S n)
      (fun _ => S.pooled_positive n _) (continuous_contaminationLaw S n)
      (S.exposure_nonneg n) hb hA (hl n) (hu n)⟩
  rw [contaminationLaw, equalMeanPath_zero, S.pooled_joint]

theorem contamination_kl (S : Schedule) (n : ℕ) (v : unitInterval) :
    Switch.divergence (contaminationLaw S n) v =
      ∑ i : Fin n, (S.N i : ℝ) *
        klDiv (S.person n i (equalMeanPath 0 v)) (S.person n i (point high)) := by
  rw [Switch.divergence, contaminationLaw, contaminationLaw, equalMeanPath_zero, S.pooled_joint]
  exact joint_kl (S.people n) (fun _ _ => record_positive _ _ _)
    (fun _ _ => record_positive _ _ _)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
