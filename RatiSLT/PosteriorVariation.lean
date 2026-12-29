/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PredictiveMoment

/-! # Posterior event probabilities and total variation

For a finite experiment and general measurable state space
take the supremum over measurable events. On observing a
record possible at a common prior atom, total variation is
bounded by the larger of the two posterior masses off the atom.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] (P : LawFamily W Y)
    {π ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν] {s : Set W}
    {x : W} {y : Y}

def eventValue (s : Set W) := s.indicator (fun _ => (1 : ℝ))

omit [MeasurableSpace W] in
theorem eventValue_mem (s : Set W) (w : W) : eventValue s w ∈ Icc (0 : ℝ) 1 := by
  by_cases h : w ∈ s <;> simp [eventValue, h]

theorem bounded_event (hs : MeasurableSet s) : BoundedReport (eventValue s) :=
  ⟨measurable_const.indicator hs, 1, zero_le_one, fun w => by
    rw [abs_of_nonneg (eventValue_mem s w).1]
    exact (eventValue_mem s w).2⟩

def posteriorEvent (π : Measure W) (s : Set W) := P.posterior π (eventValue s)

/-- Total variation on records of positive predictive probability.
An impossible record has all posterior event values set to zero. -/
def posteriorTV (π ν : Measure W) (y : Y) :=
  sSup {r : ℝ | ∃ s : Set W, MeasurableSet s ∧
    |P.posteriorEvent π s y - P.posteriorEvent ν s y| = r}

theorem posteriorEvent_mem (π : Measure W) [IsProbabilityMeasure π] (hs : MeasurableSet s)
    (y : Y) : P.posteriorEvent π s y ∈ Icc (0 : ℝ) 1 :=
  P.posterior_mem ⟨(bounded_event hs).measurable, .of_forall (eventValue_mem _)⟩ _

theorem posteriorTV_le {c : ℝ} (π ν : Measure W) (y : Y)
    (h : ∀ s, MeasurableSet s → |P.posteriorEvent π s y - P.posteriorEvent ν s y| ≤ c) :
    P.posteriorTV π ν y ≤ c := by
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

theorem le_posteriorTV (π ν : Measure W) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (hs : MeasurableSet s) (y : Y) :
    |P.posteriorEvent π s y - P.posteriorEvent ν s y| ≤ P.posteriorTV π ν y := by
  refine le_csSup ⟨1, ?_⟩ ⟨s, hs, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [abs_le]
  obtain ⟨h₀, h₁⟩ := P.posteriorEvent_mem π ht y
  obtain ⟨h₂, h₃⟩ := P.posteriorEvent_mem ν ht y
  constructor <;> linarith

theorem posteriorEvent_mul (hs : MeasurableSet s) (y : Y) :
    P.average π y * P.posteriorEvent π s y = ∫ w in s, P.law w y ∂π := by
  rw [posteriorEvent, ← P.predictiveMoment_eq (bounded_event hs), predictiveMoment, eventValue]
  rw [← integral_indicator hs]
  exact integral_congr_ae (.of_forall fun w => by by_cases h : w ∈ s <;> simp [h])

theorem posteriorEvent_mono {t : Set W} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ⊆ t) (hy : 0 < P.average π y) : P.posteriorEvent π s y ≤ P.posteriorEvent π t y := by
  apply (mul_le_mul_iff_right₀ hy).mp
  rw [P.posteriorEvent_mul hs, P.posteriorEvent_mul ht]
  exact integral_mono_measure (Measure.restrict_mono h le_rfl)
    (.of_forall fun w => (P.law w).nonneg _) (P.integrable π y).integrableOn

theorem posteriorEvent_compl (hs : MeasurableSet s) (hy : 0 < P.average π y) :
    P.posteriorEvent π s y + P.posteriorEvent π sᶜ y = 1 := by
  apply mul_left_cancel₀ hy.ne'
  rw [mul_add, P.posteriorEvent_mul hs, P.posteriorEvent_mul hs.compl, mul_one,
    integral_add_compl hs (P.integrable π y)]
  rfl

def outside (π : Measure W) (x : W) := P.posteriorEvent π {x}ᶜ

variable [MeasurableSingletonClass W]

theorem average_pos_of_atom (hp : 0 < π.real {x}) (hy : 0 < P.law x y) :
    0 < P.average π y :=
  (mul_pos hp hy).trans_le (P.atom_le_average π _ _)

theorem outside_identity (π : Measure W) [IsProbabilityMeasure π] (x : W) (y : Y) :
    P.average π y * (1 - P.outside π x y) = π.real {x} * P.law x y := by
  rw [mul_sub, mul_one, outside, P.posteriorEvent_mul (measurableSet_singleton _).compl]
  have h := integral_add_compl (measurableSet_singleton x) (P.integrable π y)
  rw [integral_singleton, smul_eq_mul] at h
  exact sub_eq_of_eq_add h.symm

theorem posteriorTV_le_max (hp : 0 < π.real {x}) (hq : 0 < ν.real {x})
    (hy : 0 < P.law x y) :
    P.posteriorTV π ν y ≤ max (P.outside π x y) (P.outside ν x y) := by
  have h₁ := P.average_pos_of_atom hp hy
  have h₂ := P.average_pos_of_atom hq hy
  apply P.posteriorTV_le
  intro s hs
  have h (t : Set W) (ht : MeasurableSet t) (hx : x ∉ t) :
      |P.posteriorEvent π t y - P.posteriorEvent ν t y| ≤
        max (P.outside π x y) (P.outside ν x y) := by
    have hi : t ⊆ {x}ᶜ := fun w hw hw' => hx ((mem_singleton_iff.mp hw') ▸ hw)
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ (P.posteriorEvent_mem ν ht y).1).trans
      ((P.posteriorEvent_mono ht (measurableSet_singleton _).compl hi h₁).trans (le_max_left _ _)),
      (sub_le_self _ (P.posteriorEvent_mem π ht y).1).trans
      ((P.posteriorEvent_mono ht (measurableSet_singleton _).compl hi h₂).trans (le_max_right _ _))⟩
  by_cases hx : x ∈ s
  · rw [show P.posteriorEvent π s y - P.posteriorEvent ν s y =
        P.posteriorEvent ν sᶜ y - P.posteriorEvent π sᶜ y by
      linarith only [P.posteriorEvent_compl hs h₁, P.posteriorEvent_compl hs h₂], abs_sub_comm]
    exact h _ hs.compl (not_not.mpr hx)
  exact h s hs hx

end Rati.SLT.LawFamily
