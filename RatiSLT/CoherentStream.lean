/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryStream
import RatiSLT.BinaryRatio
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # A stream law for any consistent family of binary records

The space of probability measures on the compact binary stream
space is compact. Fixing a finite prefix law imposes a closed
condition. Coherence makes these conditions nested.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Filter Set
open scoped ENNReal Topology

variable {D : (n : ℕ) → ProbDist (Row n) ℝ} {n : ℕ} {P Q : Measure Stream}

def HasRows (P : Measure Stream) (D : (n : ℕ) → ProbDist (Row n) ℝ) :=
  ∀ n, MeasurePreserving (history coord n) P (D n).toPMF.toMeasure

theorem Coherent.marginal (h : Coherent (fun n a => D n a)) (n : ℕ) :
    MeasurePreserving (initial (Nat.le_succ n)) (D (n + 1)).toPMF.toMeasure
      (D n).toPMF.toMeasure := by
  refine ⟨measurable_of_finite _, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_of_finite _) hA]
  change (D (n + 1)).toPMF.toMeasure {a | initial (Nat.le_succ n) a ∈ A} =
    (D n).toPMF.toMeasure {a | a ∈ A}
  rw [ProbDist.measure_chance, ProbDist.measure_chance]
  congr 1
  unfold ProbDist.chance ProbDist.expect
  rw [sum_follow]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A <;> simp [initial_follow, ha, h.split n a]

theorem continuous_history (n : ℕ) : Continuous (history coord n) :=
  continuous_pi fun i => continuous_apply i.val

private def constraint (D : (n : ℕ) → ProbDist (Row n) ℝ) (n : ℕ) :=
  {p : ProbabilityMeasure Stream | p.map (history coord n) =
    (⟨(D n).toPMF.toMeasure, inferInstance⟩ : ProbabilityMeasure (Row n))}

private theorem constraint_iff {p : ProbabilityMeasure Stream} :
    p ∈ constraint D n ↔ MeasurePreserving (history coord n) (p : Measure Stream)
      (D n).toPMF.toMeasure := by
  have hm := (continuous_history n).measurable
  exact ⟨fun he => ⟨hm, congrArg ProbabilityMeasure.toMeasure he⟩,
    fun h => ProbabilityMeasure.toMeasure_injective h.map_eq⟩

private theorem constraint_nonempty (D : (n : ℕ) → ProbDist (Row n) ℝ) (n : ℕ) :
    (constraint D n).Nonempty := by
  let pad (a : Row n) (i : ℕ) := if hi : i < n then a ⟨i, hi⟩ else false
  have he : history coord n ∘ pad = id := by
    funext a i
    simp [history, coord, pad, i.isLt]
  let p : ProbabilityMeasure (Row n) := ⟨(D n).toPMF.toMeasure, inferInstance⟩
  refine ⟨p.map pad, constraint_iff.mpr ⟨(continuous_history _).measurable, ?_⟩⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (continuous_history _).measurable
    (measurable_of_finite _), he, Measure.map_id]
  rfl

theorem Coherent.extension (h : Coherent (fun n a => D n a)) :
    ∃ P : Measure Stream, IsProbabilityMeasure P ∧ HasRows P D := by
  have hc (n : ℕ) : IsClosed (constraint D n) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_history n)) continuous_const
  have ht (n : ℕ) : constraint D (n + 1) ⊆ constraint D n := by
    intro p hp
    exact constraint_iff.mpr ((h.marginal n).comp (constraint_iff.mp hp))
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ ht (constraint_nonempty D) (hc 0).isCompact hc
  exact ⟨p, inferInstance, fun n => constraint_iff.mp (mem_iInter.mp hp n)⟩


theorem HasRows.prefix (h : HasRows P D) (n : ℕ) (A : Set (Row n)) :
    P.real (ProbDist.samplePrefix n ⁻¹' A) = (D n).chance (· ∈ A) := by
  change P.real (history coord n ⁻¹' A) = _
  rw [measureReal_def, (h n).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  change ((D n).toPMF.toMeasure {x | x ∈ A}).toReal = _
  rw [ProbDist.measure_chance, ENNReal.toReal_ofReal ((D n).chance_nonneg _)]

theorem HasRows.unique [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : HasRows P D) (h' : HasRows Q D) : P = Q := by
  ext A hA
  have hc : P.real A ≤ Q.real A :=
    ProbDist.stream_comparison continuous_id monotone_id
      (fun n S _ => le_of_eq ((h.prefix n S).trans (h'.prefix n S).symm)) hA
  have hd : Q.real A ≤ P.real A :=
    ProbDist.stream_comparison continuous_id monotone_id
      (fun n S _ => le_of_eq ((h'.prefix n S).trans (h.prefix n S).symm)) hA
  rw [← ofReal_measureReal (μ := P), le_antisymm hc hd, ofReal_measureReal]

end Rati.SLT.BinaryEvidence
