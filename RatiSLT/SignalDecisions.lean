/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionLearnability

/-! # Decision value of a common probing rule

For a fixed bounded plan a finite menu can reach full information
value in two ways. Either a single action is optimal throughout
the prior support, or the plan grows and each signal class has a
common optimal action. A partial identification region of positive
probability rules out success in every nontrivial problem.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}
open Channel
variable {A : Type*} {w : Θ → A → ℝ} {H : ProbePlan} {u v : ℝ}

theorem stationary_overlap_iff (hb : H.Bounded) :
    s ∈ H.overlapSet u H v ↔ u = v ∨ ¬ H.Growing coord s := by
  by_cases he : u = v
  · subst v
    exact iff_of_true (self_overlap _ _ _) (Or.inl rfl)
  rw [or_iff_right he]
  exact stationary_hellinger_iff hb he _ _

def commonAction (π : ProbDist Θ ℝ) (w : Θ → A → ℝ) :=
  ∃ a, ∀ i, 0 < π i → stateOptimal w i a

def signalOptimal (π : ProbDist Θ ℝ) (x : Θ → ℝ) (w : Θ → A → ℝ) :=
  ∀ i, 0 < π i → ∃ a, ∀ j, 0 < π j → x i = x j → stateOptimal w j a

theorem stationary_compatible_iff (hb : H.Bounded) :
    compatible π (fun _ => H) x w ↔
      commonAction π w ∨ H.FairGrowth ∧ signalOptimal π x w := by
  constructor
  · intro h
    by_cases ha : commonAction π w
    · exact Or.inl ha
    right
    constructor
    · obtain ⟨i, hi⟩ := π.exists_pos
      apply (stationary_growth H (x i)).mp
      filter_upwards [h i hi] with s hs
      by_contra hg
      obtain ⟨a, ho⟩ := hs
      exact ha ⟨a, fun j hj => ho j hj ((stationary_overlap_iff hb).mpr (Or.inr hg))⟩
    intro i hi
    obtain ⟨s, a, hs⟩ := (h i hi).exists
    exact ⟨a, fun j hj he => hs j hj ((stationary_overlap_iff hb).mpr (Or.inl he))⟩
  rintro (⟨a, ha⟩ | ⟨hg, ho⟩) i hi
  · exact ae_of_all _ fun _ => ⟨a, fun j hj _ => ha j hj⟩
  obtain ⟨a, ha⟩ := ho i hi
  filter_upwards [(stationary_growth H (x i)).mpr hg] with s hs
  exact ⟨a, fun j hj hm => ha j hj (((stationary_overlap_iff hb).mp hm).resolve_right
    (not_not.mpr hs))⟩

variable [Fintype A] [Nonempty A]

theorem stationary_decision_iff (hb : H.Bounded) :
    Tendsto (fun n => (recordChannel (fun _ => H) x n).bayesValue π w)
      atTop (𝓝 (informedValue π.prob w)) ↔
        commonAction π w ∨ H.FairGrowth ∧ signalOptimal π x w := by
  rw [decision_success_iff, stationary_compatible_iff hb]

omit [Fintype A] in
theorem stationary_learning_iff [Finite A] (hb : H.Bounded) :
    (∃ d, learnsAction π (fun _ => H) x w d) ↔
      commonAction π w ∨ H.FairGrowth ∧ signalOptimal π x w := by
  rw [← compatible_iff_learns, stationary_compatible_iff hb]

end Rati.SLT.DiscountProbe.ProbePlan
