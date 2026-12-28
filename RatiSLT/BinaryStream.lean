/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryMirror
import Rati.Learning.SampleStream
import Rati.Learning.StreamComparison
import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent binary observations at arbitrary half log odds

Use one canonical space of action streams to compare different
experiments, including the reference law of fair actions.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory ProbabilityTheory SingularLearningTheory DiscountProbe
open scoped ENNReal

abbrev Stream := ℕ → Bool

def coord (i : ℕ) (s : Stream) := s i

def streamLaw (u : ℕ → ℝ) : Measure Stream :=
  Measure.infinitePi fun i => (choice (u i)).toPMF.toMeasure

instance (u : ℕ → ℝ) : IsProbabilityMeasure (streamLaw u) := by
  unfold streamLaw
  infer_instance

theorem coord_sample (d : ℕ → ℝ) (x : ℝ) :
    IsProbeSample (streamLaw (fun i => d i * x)) d x coord :=
  ⟨fun i => measurePreserving_eval_infinitePi _ i,
    iIndepFun_infinitePi (X := fun _ : ℕ => @id Bool) (fun _ => measurable_id)⟩

theorem fair_sample : IsIIDSample (choice 0).toPMF.toMeasure coord (streamLaw 0) :=
  ⟨fun i => measurePreserving_eval_infinitePi _ i,
    iIndepFun_infinitePi (X := fun _ : ℕ => @id Bool) (fun _ => measurable_id)⟩

theorem prefix_preserving (u : ℕ → ℝ) (n : ℕ) :
    MeasurePreserving (ProbDist.samplePrefix n) (streamLaw u) (truth u n).toPMF.toMeasure := by
  have hs : IsProbeSample (streamLaw u) (fun i : Fin n => u i) 1
      (fun i : Fin n => coord i) := by
    have he := coord_sample u 1
    simp only [mul_one] at he
    exact ⟨fun i => he.law i, he.indep.precomp Fin.val_injective⟩
  have hl : probeChannel (fun i : Fin n => u i) 1 = truth u n := by
    change BinaryRegression.law (fun i : Fin n => u i * 1) = BinaryRegression.law _
    simp only [mul_one]
  rw [← hl]
  exact hs.joint_law

theorem stream_chance (u : ℕ → ℝ) (n : ℕ) (A : Set (Row n)) :
    (streamLaw u).real (ProbDist.samplePrefix n ⁻¹' A) = (truth u n).chance (· ∈ A) := by
  rw [measureReal_def, (prefix_preserving u n).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet]
  change ((truth u n).toPMF.toMeasure {a | a ∈ A}).toReal = _
  rw [ProbDist.measure_chance, ENNReal.toReal_ofReal ((truth u n).chance_nonneg _)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}

theorem stream_preserving {d : ℕ → ℝ} {x : ℝ} (h : IsProbeSample P d x X) :
    MeasurePreserving (fun ω i => X i ω) P (streamLaw (fun i => d i * x)) := by
  have hm := fun i => (h.law i).measurable
  refine ⟨Measurable.of_eval hm, ?_⟩
  rw [h.indep.map_fun_eq_infinitePi_map hm]
  simp_rw [fun i => (h.law i).map_eq]
  rfl

theorem fair_preserving (h : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    MeasurePreserving (fun ω i => X i ω) P (streamLaw 0) := by
  have hm := fun i => (h.measurePreserving i).measurable
  refine ⟨Measurable.of_eval hm, ?_⟩
  rw [h.indep.map_fun_eq_infinitePi_map hm]
  simp_rw [fun i => (h.measurePreserving i).map_eq]
  rfl

end Rati.SLT.BinaryEvidence
