/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductMixture
import Rati.Learning.BinaryPrepared
import Rati.Learning.ActionObservation
import Rati.Learning.ChoiceFactors

/-!
# One fresh survey for a family of decisions

The task index is revealed only at decoding time. Both the list
and the policy are fixed before then. Feedback policies need only
act well pointwise. Preassigned surveys here must do so uniformly.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Experiments Panel.RandomReport

variable {Θ B I : Type*} [Fintype B] [Nonempty B] {J Y U : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {u : I → Θ → B → ℝ}

def AdaptiveActions (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (u : I → Θ → B → ℝ) :=
  ∃ H : ∀ i, (Fin (N i) → U i) → ProbDist (Fin (N i) → Y i) ℝ,
    (∀ i, Sequential (K i) (H i)) ∧ ∀ j, ∃ R,
      Acts (fun i x => ((p i x).iid (N i)).bind (H i)) (actionRegret (u j)) R

def PreparedActions (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (J : ℕ → Type*) (u : I → Θ → B → ℝ) :=
  ∃ (b : ∀ i, J i → Channel (U i) Bool ℝ)
    (H : ∀ i, (Fin (N i) → U i) → ProbDist (Fin (N i) → Y i) ℝ),
    (∀ i, FromList (b i) (K i) (H i)) ∧ ∀ j, ∃ R,
      Acts (fun i x => ((p i x).iid (N i)).bind (H i)) (actionRegret (u j)) R

def AssignedActions (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (J : ℕ → Type*) (u : I → Θ → B → ℝ) :=
  ∃ (b : ∀ i, J i → Channel (U i) Bool ℝ) (q : ∀ i, Fin (N i) → J i), ∀ j, ∃ R,
    ActsUniformly (fun i x => receive (K i) (q i) (fun k => (p i x).bind (b i k).kernel))
      (actionRegret (u j)) R

theorem AssignedActions.prepared (h : AssignedActions K p J u) : PreparedActions K p J u := by
  obtain ⟨b, q, hd⟩ := h
  let G (i : ℕ) (j : Fin (N i)) := (K i j).comp (b i (q i j))
  refine ⟨b, fun i w => ProbDist.pi fun j => G i j (w j),
    fun i => FromList.preassign (K i) (b i) (q i), fun j => ?_⟩
  obtain ⟨d, he⟩ := hd j
  simp only [independent_bind]
  simp only [independent, G, Channel.comp, ← ProbDist.bind_assoc]
  exact ⟨d, he.acts (actionRegret_nonneg _)⟩

theorem PreparedActions.adaptive (h : PreparedActions K p J u) : AdaptiveActions K p u := by
  obtain ⟨_, H, hh, hd⟩ := h
  exact ⟨H, fun i => (hh i).sequential, hd⟩

variable [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ] {M : Mixtures Θ}

theorem AdaptiveActions.raw {D : Type*} [MetricSpace D] {F : Θ → D}
    (h : AdaptiveActions K p u) (hp : ∀ i a, M.Affine (fun x => p i x a))
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hf : Continuous F) (hg : FromGaps u F) :
    ∃ T, Consistent (panel p N) F T := by
  obtain ⟨H, _, hd⟩ := h
  exact ((simulate_panel hp N).bind H).read hu ha hd hf hg

theorem Preassigned.actions_of {D : Type*} [MetricSpace D] {F : Θ → D}
    (h : Preassigned K p J F) (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hf : Continuous F) (he : ∀ x y, F x = F y → gapProfile u x = gapProfile u y) :
    AssignedActions K p J u := by
  obtain ⟨b, q, ht⟩ := h
  exact ⟨b, q, uniform_actions_of_factor hu ha hf he ht⟩

theorem AssignedActions.estimate {D : Type*} [MetricSpace D] {F : Θ → D}
    (h : AssignedActions K p J u) (hp : ∀ i a, M.Affine (fun x => p i x a))
    (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hf : Continuous F) (hg : FromGaps u F) : Preassigned K p J F := by
  obtain ⟨b, q, hd⟩ := h
  exact ⟨b, q, (simulate_questions hp K b q).estimate hu ha hd hf hg⟩

variable [Fintype I]

theorem Preassigned.actions (h : Preassigned K p J (gapProfile u))
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a)) :
    AssignedActions K p J u := h.actions_of hu ha (continuous_gapProfile hu) (fun _ _ => id)

theorem AssignedActions.profile (h : AssignedActions K p J u)
    (hp : ∀ i a, M.Affine (fun x => p i x a))
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a)) :
    Preassigned K p J (gapProfile u) :=
  h.estimate hp hu ha (continuous_gapProfile hu) (fromGaps_profile u)

end Rati.Learning.BinaryLink
