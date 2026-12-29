/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ResponseOrder
import RatiSLT.DecisionLearnability

/-! # Surviving response functions and optimal actions

A candidate has positive limiting posterior precisely when it has
positive prior and matches all observable derivatives. Under feedback
the set of orders to match may itself be random.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω}
    {H J : ProbePlan} {f g : ℝ → ℝ} {k : ℕ} {s : Stream} {u v : ℝ}
open Channel
variable {Θ : Type*} [Fintype Θ] {r : Θ → ℝ → ℝ} {i : Θ} {π : ProbDist Θ ℝ}
    {A : Type*} [Fintype A] [Nonempty A] {w : Θ → A → ℝ}

def responses (H : ProbePlan) (r : Θ → ℝ → ℝ) (i : Θ) := H.readout (r i)

theorem response_posterior (ha : ∀ j, AnalyticAt ℝ (r j) 0) (hi : 0 < π i) :
    let F := H.responses r
    ∀ᵐ s ∂(F i).actionLaw 1, Tendsto (H.inputs coord s) atTop (𝓝 0) →
      Tendsto (fun n => (recordPosterior π F (fun _ => 1) s n).prob) atTop
        (𝓝 (limitPosterior π F (fun _ => 1) i hi s).prob) ∧
      ∀ j, 0 < limitPosterior π F (fun _ => 1) i hi s j ↔
        0 < π j ∧ agrees (H.inputs coord s) (r i) (r j) := by
  intro F
  filter_upwards [ae_recordPosterior F (fun _ => 1) hi] with s hs hd
  exact ⟨hs.1, fun j => (hs.2 j).trans (and_congr_right' (readout_overlap hd (ha i) (ha j)))⟩

omit [Fintype A] [Nonempty A] in
theorem response_compatible (ha : ∀ j, AnalyticAt ℝ (r j) 0)
    (hd : ∀ i, 0 < π i → ∀ᵐ s ∂(H.responses r i).actionLaw 1,
      Tendsto (H.inputs coord s) atTop (𝓝 0)) :
    compatible π (H.responses r) (fun _ => 1) w ↔
      ∀ i, 0 < π i → ∀ᵐ s ∂(H.responses r i).actionLaw 1,
        ∃ a, ∀ j, 0 < π j → agrees (H.inputs coord s) (r i) (r j) → stateOptimal w j a := by
  refine forall_congr' fun i => forall_congr' fun hi => eventually_congr ?_
  filter_upwards [hd i hi] with s hs
  simp only [sharedOptimum, responses, readout_overlap hs (ha i) (ha _)]

/-- A deterministic list of visible orders gives the decision criterion
directly on the parameter space. -/
theorem response_value_iff (ha : ∀ j, AnalyticAt ℝ (r j) 0) {V : ℕ → Prop}
    (hd : ∀ s, Tendsto (H.inputs coord s) atTop (𝓝 0))
    (hv : ∀ s k, visible (H.inputs coord s) k ↔ V k) :
    Tendsto (fun n => (recordChannel (H.responses r) (fun _ => 1) n).bayesValue π w)
      atTop (𝓝 (informedValue π.prob w)) ↔
      ∀ i, 0 < π i → ∃ a, ∀ j, 0 < π j →
        (∀ k, V k → iteratedDeriv k (r i) 0 = iteratedDeriv k (r j) 0) → stateOptimal w j a := by
  rw [decision_success_iff, response_compatible ha (fun _ _ => ae_of_all _ hd)]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  simp only [agrees, hv]
  exact ⟨fun h => h.exists.choose_spec, fun h => ae_of_all _ fun _ => h⟩

end Rati.SLT.DiscountProbe.ProbePlan
