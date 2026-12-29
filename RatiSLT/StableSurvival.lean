/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Math.AlmostSureRate
import RatiSLT.JointSurvival

/-!
# Stabilizing a finite set of surviving hypotheses

All posterior probabilities can stay positive at every finite time.
A single deterministic threshold schedule nevertheless recovers
exactly the random limiting support, eventually and almost surely.
The schedule depends on the model family and asserts no computable
modulus of convergence.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

variable {Θ A : Type} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {ok : Θ → A → Prop}

def supportAt (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) (a : Row n) : Finset Θ :=
  Finset.univ.filter fun j => t n < (recordChannel F x n).reversal π a j

open scoped Classical in
/-- One and the same cutoff serves every candidate and every true law. -/
theorem stable_support (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ i, ∀ᵐ s ∂(F i).actionLaw (x i), ∀ᶠ n in atTop,
        supportAt π F x t n (history coord n s) = (survives π F x i s).toFinset := by
  classical
  let μ (ij : Θ × Θ) := (F ij.1).actionLaw (x ij.1)
  let f (ij : Θ × Θ) n s := recordPosterior π F x s n ij.2
  let g (ij : Θ × Θ) s := limitPosterior π F x ij.1 (p ij.1) s ij.2
  have a (ij) : ∀ᵐ s ∂μ ij, Tendsto (fun n => f ij n s) atTop (𝓝 (g ij s)) := by
    filter_upwards [ae_recordPosterior F x (p ij.1)] with s hs
    exact (tendsto_pi_nhds.mp hs.1) ij.2
  have m (ij n) : AEStronglyMeasurable (f ij n) (μ ij) :=
    ((measurable_of_finite (fun a => (recordChannel F x n).reversal π a ij.2)).comp
      (continuous_history n).measurable).aestronglyMeasurable
  have _ (ij) : IsFiniteMeasure (μ ij) := by unfold μ; infer_instance
  obtain ⟨t, b, l, v⟩ := Rati.Math.ae_eventual_tolerance m a
  refine ⟨t, b, l, fun i => ?_⟩
  filter_upwards [ae_all_iff.mpr (fun j => v (i, j)), ae_recordPosterior F x (p i)] with s h d
  have e (j) : ∀ᶠ n in atTop, t n < f (i, j) n s ↔ j ∈ survives π F x i s := by
    have z : 0 < g (i, j) s ↔ j ∈ survives π F x i s := d.2 j
    by_cases q : 0 < g (i, j) s
    · have r : Tendsto (fun n => f (i, j) n s) atTop (𝓝 (g (i, j) s)) :=
        tendsto_pi_nhds.mp d.1 j
      obtain ⟨c, c₁, c₂⟩ := exists_between q
      filter_upwards [l.eventually (gt_mem_nhds c₁), r.eventually (lt_mem_nhds c₂)] with n h₁ h₂
      exact iff_of_true (lt_trans h₁ h₂) (z.mp q)
    filter_upwards [h j] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    exact iff_of_false (not_lt.mpr (by linarith only [hn.1, not_lt.mp q])) (mt z.mpr q)
  filter_upwards [eventually_all.mpr e] with n hn
  ext j
  simp only [supportAt, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
  exact hn j

/-- Compress the limit of this rule to a maximal persistent group.
The equality holds eventually on the very same paths for every
future decision, including decisions with infinitely many answers. -/
theorem stable_group (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i) :
    ∃ d : ∀ n, Row n → JointOverlap.Group (recordChannel F x),
      ∀ i, ∀ᵐ s ∂(F i).actionLaw (x i), ∃ T : JointOverlap.Group (recordChannel F x),
        (∀ j ∈ survives π F x i s, j ∈ T.val) ∧
          ∀ᶠ n in atTop, d n (history coord n s) = T := by
  classical
  let G := JointOverlap.Group (recordChannel F x)
  have t (S : Finset Θ) : ∃ T : G, Persists (recordChannel F x) S → S ⊆ T.val := by
    by_cases h : Persists (recordChannel F x) S
    · obtain ⟨U, v, b⟩ := Finite.exists_le_maximal h
      exact ⟨⟨U, b⟩, fun _ => v⟩
    obtain ⟨U, _, b⟩ := Finite.exists_le_maximal
      (persists_singleton (recordChannel F x) π.exists_pos.choose)
    exact ⟨⟨U, b⟩, fun k => (h k).elim⟩
  choose r a using t
  obtain ⟨v, _, _, e⟩ := stable_support F x p
  refine ⟨fun n y => r (supportAt π F x v n y), fun i => ?_⟩
  filter_upwards [ae_persists F x p i, e i] with s hs h
  exact ⟨r _, fun j b => a _ hs (Set.mem_toFinset.mpr b),
    h.mono fun _ k => congrArg r k⟩

/-- In particular one can choose among acceptable reports and then
stop changing the answer. The last change need not be recognizable. -/
theorem feasible.stabilizes (p : ∀ i, 0 < π i) (h : feasible π F x ok) :
    ∃ d : ∀ n, Row n → A, ∀ i, ∀ᵐ s ∂(F i).actionLaw (x i),
      ∃ a, (∀ j ∈ survives π F x i s, ok j a) ∧
        ∀ᶠ n in atTop, d n (history coord n s) = a := by
  have _ : Nonempty Θ := ⟨π.exists_pos.choose⟩
  obtain ⟨d, e⟩ := stable_group F x p
  have t := maximal_iff.mp ((works_iff_feasible p).mpr h)
  unfold Agrees at t
  choose r b using t
  refine ⟨fun n y => r (d n y), fun i => ?_⟩
  filter_upwards [e i] with s hs
  obtain ⟨T, a, k⟩ := hs
  exact ⟨r T, fun j hj => b _ j (a j hj), k.mono fun _ l => congrArg r l⟩

end Rati.SLT.DiscountProbe.ProbePlan
