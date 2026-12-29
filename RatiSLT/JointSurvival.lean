/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.OverlapPosterior
import Rati.Learning.DecisionStorage
import RatiSLT.DecisionLearnability

/-!
# Which groups of hypotheses survive together?

An asymptotic obstruction measured entirely on finite histories is
equivalent to a positive probability of simultaneous survival on the
infinite record. With a full-support prior this identifies the same
finite groups for decisions in probability and almost surely.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

variable {Θ A : Type} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {S : Finset Θ} {ok : Θ → A → Prop}

/-- The mean of the minimum posterior/prior ratio has an interpretation
independent of the choice of full-support prior. -/
theorem overlap_limit (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i)
    (a : S.Nonempty) :
    Tendsto (fun n => mass (recordChannel F x n) S) atTop
      (𝓝 (limitingMean π F x (JointOverlap.ratio π a))) := by
  simpa only [expectation p a] using
    predictive_mean_limit π F x (ratio_continuous π a) (ratio_bound π a)

theorem vanishes_iff (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i)
    (a : S.Nonempty) :
    Tendsto (fun n => mass (recordChannel F x n) S) atTop (𝓝 0) ↔
      ∀ i, ∀ᵐ s ∂(F i).actionLaw (x i), ¬ ∀ j ∈ S, j ∈ survives π F x i s := by
  have t := overlap_limit F x p a
  have l : Tendsto (fun n => mass (recordChannel F x n) S) atTop (𝓝 0) ↔
      limitingMean π F x (JointOverlap.ratio π a) = 0 :=
    ⟨fun h => tendsto_nhds_unique t h, fun h => h ▸ t⟩
  rw [l, limitingMean_zero_iff π F x (ratio_continuous π a)
    (ratio_nonneg π a) (ratio_bound π a)]
  apply forall_congr'
  intro i
  rw [forall_prop_of_true (p i)]
  apply eventually_congr
  filter_upwards [ae_recordPosterior F x (p i)] with s hs
  let b := limitPosterior π F x i (p i) s
  have e : JointOverlap.ratio π a b.prob = 0 ↔ ¬ 0 < JointOverlap.ratio π a b.prob :=
    ⟨fun h => not_lt.mpr h.le, fun h => (not_lt.mp h).antisymm (ratio_nonneg π a b)⟩
  rw [e, JointOverlap.ratio_pos p a b]
  simp only [b, hs.2, survives, mem_ofPred_eq]

theorem persists_iff_joint (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i)
    (a : S.Nonempty) :
    Persists (recordChannel F x) S ↔
      ∃ i, 0 < (F i).actionLaw (x i) {s | ∀ j ∈ S, j ∈ survives π F x i s} := by
  rw [Persists, vanishes_iff F x p a, not_forall]
  simp only [ae_iff, not_not, pos_iff_ne_zero]

open scoped Classical in
/-- Almost surely the entire survivor set is one of the groups with
persistent common mass. It may be properly contained in a larger one. -/
theorem ae_persists (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i) (i : Θ) :
    ∀ᵐ s ∂(F i).actionLaw (x i),
      Persists (recordChannel F x) (survives π F x i s).toFinset := by
  classical
  have e (T : Finset Θ) : ∀ᵐ s ∂(F i).actionLaw (x i),
      (survives π F x i s).toFinset = T → Persists (recordChannel F x) T := by
    by_cases h : Persists (recordChannel F x) T
    · exact ae_of_all _ fun _ _ => h
    have a (s) : i ∈ (survives π F x i s).toFinset := Set.mem_toFinset.mpr
      ⟨p i, self_overlap _ _ _⟩
    by_cases t : T.Nonempty
    · filter_upwards [(vanishes_iff F x p t).mp (not_not.mp h) i] with s hs k
      exact (hs fun j b => Set.mem_toFinset.mp (k.symm ▸ b)).elim
    exact ae_of_all _ fun s k => (t ⟨i, k ▸ a s⟩).elim
  filter_upwards [ae_all_iff.mpr e] with s hs
  exact hs _ rfl

/-- Within the family of finite hypotheses, vanishing error at each
state and almost sure eventual success allow exactly the same tasks.
The successful sequences of rules may differ. -/
theorem works_iff_feasible (p : ∀ i, 0 < π i) :
    Works ok (recordChannel F x) ↔ feasible π F x ok := by
  classical
  have _ : Nonempty Θ := ⟨π.exists_pos.choose⟩
  rw [criterion]
  constructor
  · intro h i _
    filter_upwards [ae_persists F x p i] with s hs
    obtain ⟨r, e⟩ := h _ hs
    exact ⟨r, fun j a => e j (Set.mem_toFinset.mpr a)⟩
  intro h S e
  by_contra k
  apply e
  refine (vanishes_iff F x p e.nonempty).mpr fun i => ?_
  filter_upwards [h i (p i)] with s hs t
  obtain ⟨r, a⟩ := hs
  exact k ⟨r, fun j b => a j (t j b)⟩

theorem works_iff_achieves (p : ∀ i, 0 < π i) :
    Works ok (recordChannel F x) ↔ ∃ d, achieves π F x ok d :=
  (works_iff_feasible p).trans feasible_iff

end Rati.SLT.DiscountProbe.ProbePlan
