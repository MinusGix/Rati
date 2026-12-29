/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinarySequential
import Rati.Learning.SurveyRandom

/-!
# Comparing local tests, sequential tests and central feedback

Raw records are independent and identically distributed within a stage.
The record law, panel size and all transmission channels may change
between stages. A predetermined deterministic bit uses one record
at its assigned position.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments ProbDist Real Panel.RandomReport

variable {Θ D : Type*} [MetricSpace D] {Y U : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {F : Θ → D}

def panel (p : Sequence Θ U) (N : ℕ → ℕ) : Sequence Θ (fun i => Fin (N i) → U i) :=
  fun i x => (p i x).iid (N i)

def Adaptive (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) (F : Θ → D) :=
  ∃ (g : ∀ i, (Fin (N i) → U i) → ProbDist (Fin (N i) → Y i) ℝ)
    (d : ∀ i, (Fin (N i) → Y i) → D),
    (∀ i, Sequential (K i) (g i)) ∧
    Consistent (fun i x => ((p i x).iid (N i)).bind (g i)) F d

def Fixed (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) (F : Θ → D) :=
  ∃ (b : ∀ i, Fin (N i) → U i → Bool) (d : ∀ i, (Fin (N i) → Y i) → D),
    Uniform (fun i x => ProbDist.pi fun j =>
      ((p i x).map (b i j)).bind (K i j).kernel) F d

/-- A single yes-or-no rule is used at every position in a given stage. -/
def CommonTest (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) (F : Θ → D) :=
  ∃ (b : ∀ i, U i → Bool) (d : ∀ i, (Fin (N i) → Y i) → D),
    Uniform (fun i x => ProbDist.pi fun j =>
      ((p i x).map (b i)).bind (K i j).kernel) F d

theorem CommonTest.fixed (h : CommonTest K p F) : Fixed K p F := by
  obtain ⟨b, d, e⟩ := h
  exact ⟨fun i _ => b i, d, e⟩

/-- Any predetermined collection of randomized local questions
is an admissible sequential protocol, also for a submodel. -/
theorem adaptive_of_questions
    (G : ∀ i, Fin (N i) → Channel (U i) Bool ℝ)
    {d : ∀ i, (Fin (N i) → Y i) → D}
    (h : Consistent (fun i x => ProbDist.pi fun j =>
      ((p i x).bind (G i j).kernel).bind (K i j).kernel) F d) : Adaptive K p F := by
  let H (i : ℕ) (j : Fin (N i)) := (K i j).comp (G i j)
  refine ⟨fun i w => ProbDist.pi fun j => H i j (w j), d,
    fun i => predetermined (K i) (G i), ?_⟩
  have u (i : ℕ) (x : Θ) :
      ((p i x).iid (N i)).bind (fun w => ProbDist.pi fun j => H i j (w j)) =
        ProbDist.pi fun j => ((p i x).bind (G i j).kernel).bind (K i j).kernel := by
    rw [independent_bind]
    simp only [independent, H, Channel.comp, ← ProbDist.bind_assoc]
  simp_rw [u]
  exact h

theorem Fixed.adaptive (h : Fixed K p F) : Adaptive K p F := by
  obtain ⟨b, d, e⟩ := h
  apply adaptive_of_questions (fun i j => Channel.ofDet (b i j)) (d := d)
  simp only [Panel.Survey.bind_question]
  exact e.consistent

theorem Adaptive.central (h : Adaptive K p F) : Central K (panel p N) F := by
  obtain ⟨g, d, a, e⟩ := h
  exact ⟨g, d, fun i => (a i).feedback, e⟩

/-- A pair of sources with a common reference share must have
diverging total strength times squared reference distance. -/
theorem Adaptive.necessary (h : Adaptive K p F) {x z : Θ} (hne : F x ≠ F z)
    {r : ∀ i, ProbDist (U i) ℝ} {η : ℝ} (hη : 0 < η) (hr : ∀ i a, 0 < r i a)
    (hx : ∀ i a, η * r i a ≤ p i x a) (hz : ∀ i a, η * r i a ≤ p i z a) :
    Tendsto (fun i => total (K i) * referenceDistance (r i) (p i x) (p i z)) atTop atTop := by
  obtain ⟨g, d, a, e⟩ := h
  have ht := (e.separates (dist_pos.mpr hne)).sqrt.mul_const (√2)
  rw [Real.sqrt_zero, zero_mul] at ht
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [ht.eventually (gt_mem_nhds (exp_pos (-b / η ^ 2)))] with i hi
  have hu := ((a i).affinity (hr i) (hx i) (hz i) hη).trans_lt
    ((affinity_overlap _ _).trans_lt hi)
  rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right (sq_pos_of_pos hη),
    neg_lt_neg_iff, mul_comm] at hu
  exact hu.le

end Rati.Learning.BinaryLink
