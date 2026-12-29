/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ObstructionMenu
import Rati.Learning.OverlapComparison

/-!
# Exact criterion for asymptotically successful decisions

A finite answer can be chosen with vanishing worst-state error if
and only if each group with persistent joint overlap has a common
answer. The rule may be randomized. A deterministic rule suffices.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ Y A : Type} [Fintype Y] [Fintype A] (ok : Θ → A → Prop)
  {S : Finset Θ} {K : Channel Θ Y ℝ}

/-- Even a randomized rule pays at least the common mass in total
error over a conflicting group. -/
theorem lower (h : ¬ Agrees ok S) (G : Channel Y A ℝ) :
    mass K S ≤ ∑ i ∈ S, (G.comp K i).chance (fun a => ¬ ok i a) := by
  classical
  apply (post K G S).trans
  unfold ProbDist.chance ProbDist.expect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have b : ∃ i ∈ S, ¬ ok i a := by
    by_contra! l
    exact h ⟨a, l⟩
  obtain ⟨i, k, d⟩ := b
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg
    ((G.comp K j).nonneg a) (by dsimp only; split <;> norm_num)) k)
  simpa only [ite_eq_left d, mul_one] using floor_le (G.comp K) k a

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)] (F : ∀ n, Channel Θ (Z n) ℝ)

def Works : Prop :=
  ∃ d : ∀ n, Z n → A,
    ∀ i, Tendsto (fun n => (F n i).chance (fun y => ¬ ok i (d n y))) atTop (𝓝 0)

def Randomized : Prop :=
  ∃ G : ∀ n, Channel (Z n) A ℝ,
    ∀ i, Tendsto (fun n => ((G n).comp (F n) i).chance (fun a => ¬ ok i a)) atTop (𝓝 0)

def Allows : Prop := ∀ S, Persists F S → Agrees ok S

variable {F ok}

theorem Works.randomized (h : Works ok F) : Randomized ok F := by
  classical
  obtain ⟨d, e⟩ := h
  refine ⟨fun n => Channel.ofDet (d n), fun i => ?_⟩
  simpa only [ProbDist.chance, comp, ofDet, ProbDist.expect_bind, ProbDist.expect_dirac]
    using e i

theorem Randomized.allows (h : Randomized ok F) : Allows ok F := by
  obtain ⟨G, e⟩ := h
  intro S l
  by_contra a
  apply l
  apply squeeze_zero (fun n => mass_nonneg (F n) S)
    (fun n => lower (K := F n) ok a (G n))
  simpa using tendsto_finsetSum S (fun i _ => e i)

variable [Nonempty A]

theorem of_tests [Fintype Θ] (h : ∀ S ∈ tests ok, Tendsto (fun n => mass (F n) S) atTop (𝓝 0)) :
    Works ok F := by
  choose d a using fun n => decode ok (F n)
  refine ⟨d, fun i => squeeze_zero (fun n => ProbDist.chance_nonneg _ _) (fun n => a n i) ?_⟩
  simpa using tendsto_finsetSum (tests ok) h

variable [Finite Θ]

omit [Fintype A] in
theorem Allows.works [Finite A] (h : Allows ok F) : Works ok F := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite Θ
  exact of_tests fun S a => by_contra fun e => ((mem_tests ok).mp a).2 (h S e)

omit [Fintype A] in
theorem works_iff [Finite A] : Works ok F ↔ Allows ok F := by
  let _ := Fintype.ofFinite A
  exact ⟨fun h => h.randomized.allows, Allows.works⟩

theorem random_iff : Randomized ok F ↔ Allows ok F :=
  ⟨Randomized.allows, fun h => h.works.randomized⟩

/-- Tests of size at most the action count already suffice. -/
theorem small_iff :
    Works ok F ↔ ∀ S : Finset Θ, S.card ≤ Fintype.card A → Persists F S → Agrees ok S := by
  let _ := Fintype.ofFinite Θ
  refine ⟨fun h S _ => works_iff.mp h S, fun h => of_tests ?_⟩
  intro S k
  obtain ⟨a, e⟩ := (mem_tests ok).mp k
  exact by_contra fun b => e (h S a b)

end Rati.Learning.Channel.JointOverlap
