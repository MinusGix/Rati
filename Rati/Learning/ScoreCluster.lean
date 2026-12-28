/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PathLimits

/-! # Every finite standardized score recurs

Cross a moving level z√t. Increments of size at most one cannot
skip a fixed neighborhood after standardization at large t.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {S T : ℕ → ℝ} {c t : ℝ}

namespace HasLIL

theorem above_root (h : HasLIL S T) (z : ℝ) :
    ∃ᶠ n in atTop, z * Real.sqrt (T n) < S n := by
  have he := (Real.tendsto_sqrt_atTop.comp h.loglog_top).eventually (eventually_gt_atTop z)
  have hu := h.pos 1 ⟨zero_lt_one, (Real.lt_sqrt zero_le_one).mpr (by norm_num)⟩
  refine (hu.and_eventually (he.and (h.grow.eventually (eventually_gt_atTop 0)))).mono
    fun n hn => ?_
  refine lt_of_le_of_lt ?_ hn.1
  rw [one_mul, lilScale, Real.sqrt_mul hn.2.2.le, mul_comm z]
  exact mul_le_mul_of_nonneg_left hn.2.1.le (Real.sqrt_nonneg _)

private theorem cross {f : ℕ → ℝ} {k : ℕ} (h : f k ≤ 0)
    (hp : ∃ᶠ n in atTop, 0 < f n) : ∃ n ≥ k, f n ≤ 0 ∧ 0 < f (n + 1) := by
  by_contra! hn
  obtain ⟨m, hm, hm'⟩ := (hp.and_eventually (eventually_ge_atTop k)).exists
  apply hm.not_ge
  clear hm
  induction m, hm' using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact hn m hm ih

private theorem root_step {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hu : b ≤ a + 1) :
    |Real.sqrt b - Real.sqrt a| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hb)), sub_le_iff_le_add]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith only [hu, Real.sq_sqrt ha, Real.sqrt_nonneg a]⟩

theorem cluster (h : HasLIL S T) (ht : Monotone T)
    (hu : ∀ n, T (n + 1) ≤ T n + 1) (hs : ∀ n, S (n + 1) ≤ S n + 1) (z : ℝ) :
    MapClusterPt z atTop (fun n => S n / Real.sqrt (T n)) := by
  apply mapClusterPt_iff_frequently.mpr
  intro s hs'
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hs'
  let f := fun n => S n - z * Real.sqrt (T n)
  have hp : ∃ᶠ n in atTop, 0 < f n := (h.above_root z).mono fun _ hn => sub_pos.mpr hn
  have hn : ∃ᶠ n in atTop, f n ≤ 0 := (h.flip.above_root (-z)).mono fun n hh => by
    unfold f
    linarith only [hh]
  have he := ((Real.tendsto_sqrt_atTop.comp h.grow).const_mul_atTop hε).eventually
    (eventually_gt_atTop (1 + |z|))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and (h.grow.eventually (eventually_gt_atTop 0)))
  refine frequently_atTop.mpr fun m => ?_
  obtain ⟨k, hk, hk'⟩ := (hn.and_eventually (eventually_ge_atTop (max N m))).exists
  obtain ⟨n, hkn, hf, hf'⟩ := cross hk hp
  have h₀ := hk'.trans hkn
  have h₁ := (le_max_left _ _).trans h₀
  have h₂ := h₁.trans (Nat.le_succ n)
  refine ⟨n + 1, (le_max_right _ _).trans (h₀.trans (Nat.le_succ n)), hε' ?_⟩
  have hr := root_step (hN n h₁).2.le (ht (Nat.le_succ n)) (hu n)
  have hy : -(z * (Real.sqrt (T (n + 1)) - Real.sqrt (T n))) ≤ |z| :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hr)
  have hb : f (n + 1) ≤ 1 + |z| := by
    unfold f at hf ⊢
    linarith only [hs n, hf, hy]
  have hx := Real.sqrt_pos.mpr (hN _ h₂).2
  rw [Metric.mem_ball, Real.dist_eq, div_sub' hx.ne', mul_comm (Real.sqrt _), abs_div,
    abs_of_pos hx, abs_of_pos hf', div_lt_iff₀ hx]
  exact hb.trans_lt (hN _ h₂).1

end HasLIL
end Rati.Learning
