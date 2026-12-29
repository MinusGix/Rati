/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.JointOverlap
import Rati.Learning.EmpiricalFrequency

/-!
# A finite menu of possible obstructions to successful decisions

For a task with k allowed actions, choose one counterexample per
action. It suffices to check joint overlaps on sets of size at most
k. At an observation, one action always works on every state above
the sum of these obstructions.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ A Y : Type} (ok : Θ → A → Prop) {S T : Finset Θ}

/-- A single action works simultaneously on the group. -/
def Agrees (S : Finset Θ) := ∃ a, ∀ i ∈ S, ok i a

variable {ok} in
theorem Agrees.subset (h : Agrees ok T) (k : S ⊆ T) : Agrees ok S := by
  obtain ⟨a, l⟩ := h
  exact ⟨a, fun _ e => l _ (k e)⟩

variable [Fintype A]

/-- One witness against each action is enough. -/
theorem small (e : ¬ Agrees ok S) :
    ∃ T ⊆ S, T.card ≤ Fintype.card A ∧ ¬ Agrees ok T := by
  classical
  unfold Agrees at e
  push Not at e
  choose x h k using e
  refine ⟨Finset.univ.image x, ?_, Finset.card_image_le.trans_eq Finset.card_univ, ?_⟩
  · exact Finset.image_subset_iff.mpr fun a _ => h a
  rintro ⟨a, d⟩
  exact k a (d _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))

variable [Fintype Θ]

/-- This list depends only on the decisions and their acceptable actions. -/
def tests : Finset (Finset Θ) := by
  classical
  exact Finset.univ.filter fun S => S.card ≤ Fintype.card A ∧ ¬ Agrees ok S

theorem mem_tests : S ∈ tests ok ↔ S.card ≤ Fintype.card A ∧ ¬ Agrees ok S := by
  classical
  simp [tests]

variable [Fintype Y] (K : Channel Θ Y ℝ)

def allowance (y : Y) := ∑ S ∈ tests ok, floorMass K S y

theorem allowance_nonneg (y : Y) : 0 ≤ allowance ok K y :=
  Finset.sum_nonneg fun _ _ => floor_nonneg _ _ _

theorem total : ∑ y, allowance ok K y = ∑ S ∈ tests ok, mass K S :=
  Finset.sum_comm

variable [Nonempty A]

omit [Fintype A] [Fintype Θ] in
theorem nonempty (e : ¬ Agrees ok S) : S.Nonempty := by
  by_contra a
  exact e ⟨Classical.arbitrary A, fun i k => (a ⟨i, k⟩).elim⟩

theorem action (y : Y) : ∃ a, ∀ i, allowance ok K y < K i y → ok i a := by
  classical
  let L := Finset.univ.filter fun i => allowance ok K y < K i y
  suffices Agrees ok L by
    obtain ⟨a, h⟩ := this
    exact ⟨a, fun i k => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k⟩)⟩
  by_contra h
  obtain ⟨S, k, l, b⟩ := small ok h
  obtain ⟨i, hi, d⟩ := at_min K (y := y) (nonempty ok b)
  have p : floorMass K S y ≤ allowance ok K y :=
    Finset.single_le_sum (fun T _ => floor_nonneg K T y) ((mem_tests ok).mpr ⟨l, b⟩)
  exact (Finset.mem_filter.mp (k hi)).2.not_ge (d.symm.trans_le p)

/-- A deterministic rule with a uniform error bound. -/
theorem decode :
    ∃ d : Y → A, ∀ i, (K i).chance (fun y => ¬ ok i (d y)) ≤
      ∑ S ∈ tests ok, mass K S := by
  classical
  choose d h using action ok K
  refine ⟨d, fun i => ?_⟩
  rw [← total, ProbDist.chance, ProbDist.expect]
  refine Finset.sum_le_sum fun y _ => ?_
  split
  next l => exact (mul_one _).trans_le (le_of_not_gt fun k => l (h y i k))
  exact (mul_zero _).trans_le (allowance_nonneg _ _ _)

end Rati.Learning.Channel.JointOverlap
