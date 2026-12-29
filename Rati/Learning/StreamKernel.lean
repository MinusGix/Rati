/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.StreamComparison
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Measurable families of stream laws from finite experiments -/

@[expose] public section
noncomputable section
namespace Rati.Learning.ProbDist

open MeasureTheory Set
open scoped ENNReal

/-- Measurability of every prefix experiment suffices to mix whole stream
laws. No choice of a jointly measurable sampling algorithm is required. -/
theorem measurable_stream_of_prefix {W E : Type*} [MeasurableSpace W] [MeasurableSpace E]
    (P : W → Measure (ℕ → E)) [∀ w, IsProbabilityMeasure (P w)]
    (h : ∀ n (A : Set (Fin n → E)), MeasurableSet A →
      Measurable fun w => (P w).real (samplePrefix n ⁻¹' A)) : Measurable P := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  refine MeasurableSpace.induction_on_inter generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ ?_ ?_ ?_ s hs
  · simp
  · intro t ht
    obtain ⟨n, A, hA, rfl⟩ := cylinder_prefix ht
    have eq : (fun w => (P w) (samplePrefix n ⁻¹' A)) =
        fun w => ENNReal.ofReal ((P w).real (samplePrefix n ⁻¹' A)) :=
      funext fun w => (ofReal_measureReal (measure_ne_top (P w) _)).symm
    rw [eq]
    exact (h n A hA).ennreal_ofReal
  · intro t ht hm
    simp_rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub hm
  · intro t hd hm hmeas
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum hmeas

end Rati.Learning.ProbDist
