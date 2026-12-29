/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CoherentStream
import RatiSLT.ProbePlan

/-! # The canonical law of a predictable probing experiment

No extra randomization is needed to realize a feedback protocol.
All experiments following that protocol have the same action law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

def actionLaw (H : ProbePlan) (u : ℝ) : Measure Stream :=
  (H.coherent u).extension.choose

instance (H : ProbePlan) (u : ℝ) : IsProbabilityMeasure (H.actionLaw u) :=
  (H.coherent u).extension.choose_spec.1

theorem follows_actionLaw (H : ProbePlan) (u : ℝ) :
    Follows (H.actionLaw u) H u coord :=
  (H.coherent u).extension.choose_spec.2

theorem actionLaw_unique {Q : Measure Stream} [IsFiniteMeasure Q] (hq : Follows Q H u coord) :
    Q = H.actionLaw u :=
  HasRows.unique (D := H.law u) hq (follows_actionLaw H u)

theorem fixed_actionLaw (d : ℕ → ℝ) (u : ℝ) :
    (fixed d).actionLaw u = streamLaw (fun i => d i * u) :=
  (actionLaw_unique (follows_fixed (coord_sample d u))).symm

theorem Follows.preserves_stream [IsProbabilityMeasure P] (hx : Follows P H u X) :
    MeasurePreserving (fun ω i => X i ω) P (H.actionLaw u) := by
  have hm : Measurable (fun ω i => X i ω) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply (Fin.last i)).comp (hx (i + 1)).measurable
  refine ⟨hm, actionLaw_unique fun n => ⟨(continuous_history _).measurable, ?_⟩⟩
  rw [Measure.map_map (continuous_history _).measurable hm]
  exact (hx n).map_eq

theorem follows_iff [IsProbabilityMeasure P] :
    Follows P H u X ↔ MeasurePreserving (fun ω i => X i ω) P (H.actionLaw u) :=
  ⟨Follows.preserves_stream, fun h n => (follows_actionLaw H u n).comp h⟩

theorem Follows.chance (hx : Follows P H u X) (E : Row n → Prop) :
    P.real {ω | E (history X n ω)} = (H.law u n).chance E := by
  change P.real (history X n ⁻¹' {a | E a}) = _
  rw [measureReal_def, (hx n).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    ProbDist.measure_chance, ENNReal.toReal_ofReal ((H.law u n).chance_nonneg _)]

end Rati.SLT.DiscountProbe.ProbePlan
