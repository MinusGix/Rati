/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FrameMinimal

/-!
# Counting coordinates by successive distinctions

Each new test must make at least one distinction that all its
predecessors miss. If all are preserved by substitution, the
decision has at least this many coordinates.
-/

noncomputable section
namespace Rati.Learning.Experiments.Mixtures
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {M : Mixtures Θ} {F : Θ → D} {x y : Θ}
    {d k : ℕ} {o : Θ} {a : Fin d → Θ} {v : Θ → Fin d → ℝ}

theorem Frame.chain_bound (h : M.Frame F o a v) (u : Fin k → M.Test)
    (hu : ∀ x y, M.Same F x y → ∀ j, (u j).val x = (u j).val y)
    (hc : ∀ j, ∃ x y, (∀ i < j, (u i).val x = (u i).val y) ∧ (u j).val x ≠ (u j).val y) :
    k ≤ d := by
  classical
  by_contra! hk
  let A (j : Fin k) (i : Fin d) := (u j).val (a i) - (u j).val o
  obtain ⟨w, hw, he⟩ := Math.finite_kernel A (by simpa using hk)
  have hz (x : Θ) : ∑ j, w j * ((u j).val x - (u j).val o) = 0 := by
    calc
      _ = ∑ j, ∑ i, v x i * (w j * A j i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h.expand (u j) (fun x y e => hu x y e j), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, he, mul_zero, Finset.sum_const_zero]
  let s := Finset.univ.filter fun i => w i ≠ 0
  have hs : s.Nonempty := by
    by_contra hh
    have hn : w = 0 := by
      funext i
      by_contra! hi
      exact hh ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    simp [hn] at hw
  let j := s.max' hs
  have hj := (Finset.mem_filter.mp (s.max'_mem hs)).2
  obtain ⟨x, y, hp, hn⟩ := hc j
  have e := (hz x).trans (hz y).symm
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single j] at e
  · rw [← mul_sub, sub_sub_sub_cancel_right] at e
    exact mul_ne_zero hj (sub_ne_zero.mpr hn) e
  · intro i hi hij
    by_cases hzero : w i = 0
    · simp [hzero]
    have le : i ≤ j := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hi, hzero⟩)
    rw [hp i (lt_of_le_of_ne le hij), sub_self]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable {I : Type*} [Fintype I]

/-- A single sum of squares remembers the entire list of averages
when the decision must survive substitution in every background. -/
theorem same_squares (u : I → M.Test) :
    M.Same (fun z => ∑ i, ((u i).val z) ^ 2) x y ↔ ∀ i, (u i).val x = (u i).val y := by
  refine ⟨fun h => ?_, fun e z t ht => Finset.sum_congr rfl fun i _ => ?_⟩
  · let F (z) := ∑ i, ((u i).val z) ^ 2
    have hh : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have he : F x = F y := h.eq
    have hm : F (M.mix x y (1/2)) = F x := by
      have h₁ : F (M.mix x x (1/2)) = F x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(u i).property _ _ _ hh]
        ring
      exact (h x _ hh).symm.trans h₁
    have hz : ∑ i, ((u i).val x - (u i).val y) ^ 2 = 0 := by
      calc
        _ = 2 * F x + 2 * F y - 4 * F (M.mix x y (1/2)) := by
          unfold F
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(u i).property _ _ _ hh]
          ring
        _ = 0 := by rw [hm, he]; ring
    intro i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz i (Finset.mem_univ i)))
  rw [(u i).property _ _ _ ht, (u i).property _ _ _ ht, e i]

end Rati.Learning.Experiments.Mixtures
