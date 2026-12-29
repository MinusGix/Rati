/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.GroupDecision

/-!
# One finite set-valued report for every eventually feasible choice

The report names a group of states with persistent joint overlap.
It contains the true state with probability tending to one. A single
error event suffices for all future tasks, including tasks with
infinite action sets.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ A Y : Type} {Z : ℕ → Type} [∀ n, Fintype (Z n)]
  {F : ∀ n, Channel Θ (Z n) ℝ} {ok : Θ → A → Prop} {S : Finset Θ}

/-- The deterministic obstruction works for any answer type. -/
theorem deterministic_lower [Fintype Y] (K : Channel Θ Y ℝ)
    (a : ¬ Agrees ok S) (d : Y → A) :
    mass K S ≤ ∑ i ∈ S, (K i).chance (fun y => ¬ ok i (d y)) := by
  classical
  unfold ProbDist.chance ProbDist.expect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  have b : ∃ i ∈ S, ¬ ok i (d y) := by
    by_contra! l
    exact a ⟨d y, l⟩
  obtain ⟨i, k, l⟩ := b
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg
    ((K j).nonneg y) (by dsimp only; split <;> norm_num)) k)
  simpa only [ite_eq_left l, mul_one] using floor_le K k y

theorem Works.allows (h : Works ok F) : Allows ok F := by
  obtain ⟨d, e⟩ := h
  intro S l
  by_contra a
  apply l
  apply squeeze_zero (fun n => mass_nonneg (F n) S)
    (fun n => deterministic_lower (F n) a (d n))
  simpa using tendsto_finsetSum S (fun i _ => e i)

/-- A group report may be chosen before specifying the task.
A decoder for a later task works on every group containing the truth. -/
def Covers (H : Finset Θ → Prop) (F : ∀ n, Channel Θ (Z n) ℝ) :=
  Works (fun i (S : Subtype H) => i ∈ S.val) F

variable {H : Finset Θ → Prop}

/-- Coverage forces every persistent group to fit into one report. -/
theorem Covers.contains (h : Covers H F) (a : Persists F S) :
    ∃ T, H T ∧ S ⊆ T := by
  obtain ⟨T, e⟩ := Works.allows h S a
  exact ⟨T, T.property, fun _ k => e _ k⟩

/-- For a fixed report rule, postprocessing chooses a valid action
whenever the true state is in the report. -/
theorem postprocess (h : ∀ S, H S → Agrees ok S) :
    ∃ g : Subtype H → A, ∀ T : Subtype H, ∀ i ∈ T.val, ok i (g T) :=
  ⟨fun T => Classical.choose (h T.val T.property),
    fun T => Classical.choose_spec (h T.val T.property)⟩

theorem Covers.decide (h : Covers H F) (a : ∀ S, H S → Agrees ok S) : Works ok F := by
  obtain ⟨d, e⟩ := h
  obtain ⟨g, b⟩ := postprocess a
  refine ⟨fun n y => g (d n y), fun i => squeeze_zero
    (fun n => ProbDist.chance_nonneg _ _) ?_ (e i)⟩
  exact fun n => ProbDist.chance_mono _ fun y l k => l (b _ i k)

variable [Finite Θ] [Nonempty Θ]

theorem covers_iff :
    Covers H F ↔ ∀ S, Persists F S → ∃ T, H T ∧ S ⊆ T := by
  classical
  refine ⟨fun h _ => h.contains, fun a => ?_⟩
  obtain ⟨T, e, _⟩ := a _ (persists_singleton F (Classical.arbitrary Θ))
  have _ : Nonempty (Subtype H) := ⟨T, e⟩
  have _ : Finite (Finset Θ) := by infer_instance
  apply Allows.works
  intro S h
  obtain ⟨U, b, c⟩ := a S h
  exact ⟨⟨U, b⟩, fun _ k => c k⟩

theorem universal (F : ∀ n, Channel Θ (Z n) ℝ) : Covers (Persists F) F :=
  covers_iff.mpr fun S h => ⟨S, h, fun _ a => a⟩

/-- No finiteness, topology or measurability assumption on the answers. -/
theorem criterion : Works ok F ↔ Allows ok F :=
  ⟨Works.allows, (universal F).decide⟩

/-- Sharp minimum worst-case list size, with arbitrary choices of
which states to report on each observation. -/
theorem list_iff (k : ℕ) :
    Covers (fun S => S.card ≤ k) F ↔ ∀ S, Persists F S → S.card ≤ k := by
  rw [covers_iff]
  constructor
  · intro h S l
    obtain ⟨T, b, e⟩ := h S l
    exact (Finset.card_le_card e).trans b
  exact fun h S l => ⟨S, h S l, fun _ a => a⟩

end Rati.Learning.Channel.JointOverlap
