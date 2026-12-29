/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryMenu

/-!
# A stage-dependent common question with independent private coins

The same question is asked of every participant in a stage. Its
answer may be randomized, the transmission channels can differ, and
the rule for the next stage is free to change.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ : Type*} {Y U : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)]
    {N : ℕ → ℕ} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {f g : Θ → ℝ}
variable {D : Type*} [MetricSpace D] {F : Θ → D}

/-- One common randomized question and pointwise consistency. -/
def OneQuestion (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) (F : Θ → D) :=
  ∃ (Q : ∀ i, Channel (U i) Bool ℝ) (R : Rule (fun i => Fin (N i) → Y i) D),
    Consistent (fun i x => replies (K i) ((p i x).bind (Q i).kernel)) F R

/-- One common randomized question and uniform consistency. -/
def OneUniform (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) (F : Θ → D) :=
  ∃ Q : ∀ i, Channel (U i) Bool ℝ,
    Estimable (fun i x => replies (K i) ((p i x).bind (Q i).kernel)) F

theorem OneUniform.pointwise (h : OneUniform K p F) : OneQuestion K p F := by
  obtain ⟨Q, R, hr⟩ := h
  exact ⟨Q, R, hr.consistent⟩

theorem OneQuestion.adaptive (h : OneQuestion K p F) : Adaptive K p F := by
  obtain ⟨Q, R, hr⟩ := h
  exact adaptive_of_questions (fun i _ => Q i) hr

theorem OneUniform.transfer [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    (h : OneUniform K p f) (hc : Continuous f) (hf : Continuous F)
    (hd : ∀ x y, f x = f y → F x = F y) : OneUniform K p F := by
  obtain ⟨Q, he⟩ := h
  exact ⟨Q, Estimable.of_tests (I := Unit) (fun _ => hc) (fun _ => he) hf
    fun x y e => hd x y (e ())⟩

theorem OneUniform.questions {I : Type*} [Nonempty I] (h : OneUniform K p F) :
    QuestionsUniform K p I F := by
  obtain ⟨Q, he⟩ := h
  exact ⟨fun i _ => Q i, fun _ _ => Classical.arbitrary I, he⟩

theorem one_iff_unit : OneUniform K p F ↔ QuestionsUniform K p Unit F := by
  refine ⟨OneUniform.questions, ?_⟩
  rintro ⟨b, q, he⟩
  have e : q = fun _ _ => () := Subsingleton.elim _ _
  rw [e] at he
  exact ⟨fun i => b i (), he⟩

/-- The one-question construction is the singleton menu. -/
theorem SmallScores.one (h : SmallScores K p f)
    (hs : Tendsto (fun i => total (K i)) atTop atTop) : OneUniform K p f := by
  obtain ⟨b, q, R, hu⟩ := SmallScores.questions (g := fun _ : Unit => f) (fun _ => h) hs
  refine one_iff_unit.mpr ⟨b, q, fun i w => R i w (), ?_⟩
  intro ε hε δ hδ
  filter_upwards [hu ε hε δ hδ] with i hi x
  exact (ProbDist.chance_mono _ (fun w hw => hw.trans (dist_le_pi_dist _ _ ()))).trans (hi x)

end Rati.Learning.BinaryLink
