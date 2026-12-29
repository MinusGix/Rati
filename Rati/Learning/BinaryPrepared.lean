/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryMenu

/-!
# A fixed list of questions, used in any adaptive order

The next question can depend on all earlier received replies.
A stage has a single list of tables covering every branch of
the decision tree. Its size can vary between stages.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments ProbDist Panel.RandomReport

section Stage

variable {U I Y : Type*} [Fintype Y] {n : ℕ} {K : Fin n → Channel Bool Y ℝ}
    {b : I → Channel U Bool ℝ} {H : (Fin n → U) → ProbDist (Fin n → Y) ℝ}

/-- At a node the algorithm selects one of the prepared questions.
The question itself can use a fresh private coin on the next record. -/
def FromList (b : I → Channel U Bool ℝ) :
    ∀ {n : ℕ}, (Fin n → Channel Bool Y ℝ) →
      ((Fin n → U) → ProbDist (Fin n → Y) ℝ) → Prop
  | 0, _, _ => True
  | n + 1, K, H => ∃ (j : I) (A : Y → (Fin n → U) → ProbDist (Fin n → Y) ℝ),
      (∀ y, FromList b (fun i => K i.succ) (A y)) ∧
      ∀ w z, H w z = (K 0).comp (b j) (w 0) (z 0) * A (z 0) (Fin.tail w) (Fin.tail z)

theorem FromList.sequential (h : FromList b K H) : Sequential K H := by
  induction n with
  | zero => trivial
  | succ n ih =>
    obtain ⟨j, A, a, e⟩ := h
    exact ⟨b j, A, fun y => ih (a y), e⟩

theorem FromList.preassign (K : Fin n → Channel Bool Y ℝ) (b : I → Channel U Bool ℝ)
    (q : Fin n → I) : FromList b K (fun w => ProbDist.pi fun i => (K i).comp (b (q i)) (w i)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨q 0, fun _ w => ProbDist.pi fun i : Fin n =>
      (K i.succ).comp (b (q i.succ)) (w i),
      fun _ => ih (fun i => K i.succ) (fun i => q i.succ), fun w z => ?_⟩
    exact Fin.prod_univ_succ _

/-- All branch probabilities are determined by the list of answers
that could have been given by a single new respondent. -/
theorem FromList.same [Fintype U] (h : FromList b K H) {p q : ProbDist U ℝ}
    (he : ∀ j, p.bind (b j).kernel = q.bind (b j).kernel) :
    (p.iid n).bind H = (q.iid n).bind H := by
  induction n with
  | zero =>
    have e : p.iid 0 = q.iid 0 := by ext; simp [iid_apply]
    rw [e]
  | succ n ih =>
    obtain ⟨j, A, a, e⟩ := h
    ext z
    rw [step p (K := K) e, step q (K := K) e, ih (a (z 0)), transmit, transmit, he]

end Stage

variable {Θ D : Type*} [MetricSpace D] {I U Y : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {p : Sequence Θ U} {F : Θ → D}

/-- Pointwise consistency with arbitrary adaptive use of the prepared list. -/
def Prepared (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (I : ℕ → Type*) (F : Θ → D) :=
  ∃ (b : ∀ i, I i → Channel (U i) Bool ℝ)
    (H : ∀ i, (Fin (N i) → U i) → ProbDist (Fin (N i) → Y i) ℝ)
    (d : Rule (fun i => Fin (N i) → Y i) D), (∀ i, FromList (b i) (K i) (H i)) ∧
    Consistent (fun i x => ((p i x).iid (N i)).bind (H i)) F d

/-- Uniform consistency with all assignments made in advance. -/
def Preassigned (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (I : ℕ → Type*) (F : Θ → D) :=
  ∃ (b : ∀ i, I i → Channel (U i) Bool ℝ) (q : ∀ i, Fin (N i) → I i),
    Estimable (fun i x => receive (K i) (q i) (fun j => (p i x).bind (b i j).kernel)) F

theorem Prepared.adaptive (h : Prepared K p I F) : Adaptive K p F := by
  obtain ⟨b, H, d, h, e⟩ := h
  exact ⟨H, d, fun i => (h i).sequential, e⟩

theorem Preassigned.prepared (h : Preassigned K p I F) : Prepared K p I F := by
  obtain ⟨b, q, d, hr⟩ := h
  let G (i : ℕ) (j : Fin (N i)) := (K i j).comp (b i (q i j))
  refine ⟨b, fun i w => ProbDist.pi fun j => G i j (w j), d,
    fun i => FromList.preassign (K i) (b i) (q i), ?_⟩
  simp only [independent_bind]
  simp only [independent, G, Channel.comp, ← ProbDist.bind_assoc]
  exact hr.consistent

end Rati.Learning.BinaryLink
