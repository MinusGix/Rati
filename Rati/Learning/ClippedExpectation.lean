/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EmpiricalFrequency

/-! # Both extreme limits of a clipped expectation

The alphabet and its law can change with the index. The raw
observations have no uniform integrability assumption.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Filter Set
open scoped Topology

variable {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {Q : ∀ n, ProbDist (Y n) ℝ}
    {z : ∀ n, Y n → ℝ} {a : ℝ}

theorem clipped_zero_iff (ha : 0 < a) (hz : ∀ᶠ n in atTop, ∀ y, 0 ≤ z n y) :
    Tendsto (fun n => (Q n).expect (fun y => min a (z n y))) atTop (𝓝 0) ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n => (Q n).chance (fun y => ε ≤ z n y)) atTop (𝓝 0) := by
  constructor
  · intro h ε hε
    have hp := lt_min ha hε
    have ht := h.div_const (min a ε)
    rw [zero_div] at ht
    refine squeeze_zero' (.of_forall fun n => (Q n).chance_nonneg _) ?_ ht
    filter_upwards [hz] with n hn
    rw [le_div_iff₀ hp, chance, ← expect_mul_const]
    apply expect_mono
    intro y
    split
    · rename_i h
      rw [one_mul]
      exact min_le_min le_rfl h
    rw [zero_mul]
    exact le_min ha.le (hn y)
  intro h
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hz] with n hn
    exact hb.trans_le (Finset.sum_nonneg fun y _ => mul_nonneg ((Q n).nonneg y)
      (le_min ha.le (hn y)))
  have ht := ((h (b / 2) (half_pos hb)).const_mul a).const_add (b / 2)
  rw [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_lt_self hb))] with n hn
  apply lt_of_le_of_lt _ hn
  rw [chance, ← expect_const_mul, ← (Q n).expect_const (b / 2), ← expect_add]
  apply expect_mono
  intro y
  split
  · rw [mul_one]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (half_pos hb).le)
  rename_i he
  rw [expect_const] at he
  rw [mul_zero, add_zero]
  exact (min_le_right _ _).trans (le_of_not_ge he)

theorem clipped_cap_iff (ha : 0 < a) (hz : ∀ᶠ n in atTop, ∀ y, 0 ≤ z n y) :
    Tendsto (fun n => (Q n).expect (fun y => min a (z n y))) atTop (𝓝 a) ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n => (Q n).chance (fun y => z n y ≤ a - ε)) atTop (𝓝 0) := by
  let r := fun n y => a - min a (z n y)
  have hr : ∀ᶠ n in atTop, ∀ y, 0 ≤ r n y :=
    .of_forall fun n y => sub_nonneg.mpr (min_le_left _ _)
  have he : (fun n => (Q n).expect (fun y => min a (r n y))) =ᶠ[atTop]
      fun n => a - (Q n).expect (fun y => min a (z n y)) := by
    filter_upwards [hz] with n hn
    have hx : ∀ y, min a (r n y) = r n y := fun y =>
      min_eq_right (sub_le_self a (le_min ha.le (hn y)))
    simp only [hx, r, expect_sub, expect_const]
  have ht := clipped_zero_iff (Q := Q) ha hr
  rw [tendsto_congr' he] at ht
  have hh (ε : ℝ) (hε : 0 < ε) (n) :
      (fun y => ε ≤ r n y) = (fun y => z n y ≤ a - ε) := by
    funext y
    apply propext
    rw [show r n y = a - min a (z n y) from rfl, le_sub_comm, min_le_iff]
    exact or_iff_right (by linarith)
  refine Iff.trans ?_ (ht.trans (forall_congr' fun ε => forall_congr' fun hε => ?_))
  swap
  · simp_rw [hh ε hε]
  constructor
  · intro h
    simpa only [sub_self] using h.const_sub a
  intro h
  simpa only [sub_sub_cancel, sub_zero] using h.const_sub a

end Rati.Learning.ProbDist
