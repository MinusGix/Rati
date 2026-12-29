/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LearnablePart
import RatiSLT.FeedbackLabels

/-!
# The common part of several action streams

A reader sees a single action stream. Only the marginal laws are
needed. Even the coupling of the readers may be unknown.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Condensation CommonRecovery MeasureTheory Set Filter BinaryEvidence
open scoped Topology

variable {I Θ : Type} (S : Finset I) (H : I → Θ → ProbePlan) (u : I → Θ → ℝ)

/-- Link states whenever a reader's two infinite stream laws fail
to be mutually singular. Connected components allow changes of reader. -/
def sharedLabels := components S fun i x y =>
  ¬ (H i x).actionLaw (u i x) ⟂ₘ (H i y).actionLaw (u i y)

theorem learnable_records :
    learnablePart S (fun i => recordChannel (H i) (u i)) = sharedLabels S H u := by
  apply CommonRecovery.congr
  intro i _ x y
  exact not_congr prefix_variation_iff

theorem common_question [Fintype Θ] [Nonempty Θ] {A : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] (f : Θ → A) :
    (∀ i ∈ S, Tendsto (fun n =>
        (recordChannel (H i) (u i) n).deficiency (Channel.ofDet f)) atTop (𝓝 0)) ↔
      Function.FactorsThrough f (sharedLabels S H u) := by
  rw [← learnable_records]
  exact learns_iff _ _ _

/-- All histories have positive probability in every state. A test
for an exactly common fact at a finite horizon always returns a constant. -/
theorem finite_constant (a : S.Nonempty) (n : ℕ) (x y : Θ) :
    partAt S (fun i => recordChannel (H i) (u i) n) 0 x =
      partAt S (fun i => recordChannel (H i) (u i) n) 0 y := by
  obtain ⟨i, k⟩ := a
  exact CommonRecovery.full_support S _ k (fun _ => false)
    (fun z => (H i z).law_pos _ _) x y

/-- Every sufficiently small fixed positive threshold eventually
recovers the whole common partition of the infinite streams. -/
theorem records_stabilize [Finite Θ] :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      partAt S (fun i => recordChannel (H i) (u i) n) t = sharedLabels S H u := by
  rw [← learnable_records]
  exact stabilizes _ _ fun _ _ => record_refining _ _

open scoped Classical in
theorem common_limit_iff [Fintype Θ] [Nonempty Θ] {i : I} (k : i ∈ S) :
    Channel.LimitExperiment (recordChannel (H i) (u i))
        (Channel.ofDet (sharedLabels S H u)) ↔
      ∀ x y, sharedLabels S H u x = sharedLabels S H u y →
        (H i x).actionLaw (u i x) = (H i y).actionLaw (u i y) := by
  rw [← learnable_records, limit_iff S (fun j => recordChannel (H j) (u j)) k
    (record_refining _ _)]
  simp only [recordChannel, actionLaw_eq_iff]

end Rati.SLT.DiscountProbe.ProbePlan
