/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EmpiricalFrequency

/-! # High probability events and observables small in mean

Adding a fixed positive cutoff for a nonnegative observable
of vanishing mean preserves probability tending to one.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Filter Set
open scoped Topology

variable {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {Q : ∀ n, ProbDist (Y n) ℝ}
    {z : ∀ n, Y n → ℝ} {A B : ∀ n, Y n → Prop}

theorem chance_small_and (ht : Tendsto (fun n => (Q n).chance (A n)) atTop (𝓝 1))
    (hn : ∀ n y, 0 ≤ z n y)
    (hz : Tendsto (fun n => (Q n).expect (z n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Q n).chance (fun y => z n y < ε ∧ A n y)) atTop (𝓝 1) := by
  have hh := ht.sub (hz.div_const ε)
  rw [zero_div, sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh ht ?_
    (fun n => (Q n).chance_mono fun _ h => h.2)
  intro n
  simp only [ProbDist.chance, div_eq_mul_inv, ← ProbDist.expect_mul_const,
    ← ProbDist.expect_sub]
  apply ProbDist.expect_mono
  intro y
  have hn := hn n y
  by_cases h : z n y < ε
  · have hu := mul_nonneg hn (inv_nonneg.mpr hε.le)
    split <;> split <;> first | tauto | linarith
  have hu : 1 ≤ z n y * ε⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hε]
    exact le_of_not_gt h
  split <;> split <;> linarith

theorem chance_one_of_imp (ht : Tendsto (fun n => (Q n).chance (A n)) atTop (𝓝 1))
    (h : ∀ n y, 0 < Q n y → A n y → B n y) :
    Tendsto (fun n => (Q n).chance (B n)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    simp only [chance, expect]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases ((Q n).nonneg y).eq_or_lt with hn|hn
    · rw [← hn, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ hn.le
    split
    · rename_i hy
      exact (ite_eq_left (h n y hn hy)).symm.le
    split <;> norm_num
  intro n
  exact ((Q n).expect_mono (g := fun _ => 1)
    (fun y => by split <;> norm_num)).trans_eq ((Q n).expect_const _)

end Rati.Learning.ProbDist
