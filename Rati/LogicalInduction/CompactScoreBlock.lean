/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScore

/-!
# Extracting finite witnesses to failure of domination

Where a proposed multiplier falls short, restrict to a first finite
block of target mass at least one. The bounded individual weights
limit the overshoot, so the controlling loss can be made arbitrarily
small on the same block.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g x : ℕ → R} {w : ℕ → ℕ → R} {i j k m n : ℕ}

private theorem segment (unit : UnitRange g) (large : ¬ FiniteCost g) (s : ℕ) :
    ∃ e, 1 ≤ ∑ t ∈ Ico s e, g t ∧ (∑ t ∈ Ico s e, g t) ≤ 2 := by
  have cross : ∃ e, 1 ≤ ∑ t ∈ Ico s e, g t := by
    by_contra! small
    exact large (FiniteCost.of_tail (m := s) (d := 1)
      (fun _ => (unit _).1) fun n _ => (small n).le)
  have first := Nat.find_spec cross
  have later : s < Nat.find cross := by
    by_contra! le
    rw [Ico_eq_empty_of_le le, sum_empty] at first
    exact not_le_of_gt zero_lt_one first
  obtain ⟨m, eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt later))
  have prev := lt_of_not_ge (Nat.find_min cross (m := m) (by omega))
  refine ⟨_, first, ?_⟩
  rw [eq, sum_Ico_succ_top (show s ≤ m by omega)]
  linarith only [prev, (unit m).2]

theorem witness (nn : ∀ t, 0 ≤ f t) (unit : UnitRange g) (fail : ¬ Controls f g)
    {δ : R} (pos : 0 < δ) (s : ℕ) :
    ∃ F : Finset ℕ, (∀ t ∈ F, s ≤ t) ∧ 1 ≤ ∑ t ∈ F, g t ∧ (∑ t ∈ F, f t) ≤ δ := by
  let C := 2 / δ
  have cp : 0 < C := by unfold C; positivity
  let v (t) := if C * f t < g t then g t else 0
  have vv : UnitRange v := by
    intro t
    unfold v
    split
    · exact unit t
    exact ⟨le_rfl, zero_le_one⟩
  have large : ¬ FiniteCost v := by
    intro cap
    apply fail
    refine ⟨C, cp.le, cap.of_eventually_le (fun _ => le_max_left ..) ⟨0, fun t _ => ?_⟩⟩
    apply max_le (vv t).1
    unfold v
    split
    · exact sub_le_self _ (mul_nonneg cp.le (nn _))
    next miss => exact sub_nonpos.mpr (not_lt.mp miss)
  obtain ⟨e, hi, lo⟩ := segment vv large s
  let F := (Ico s e).filter (fun t => C * f t < g t)
  have mass : ∑ t ∈ F, g t = ∑ t ∈ Ico s e, v t := sum_filter _ _
  refine ⟨F, fun t ht => (mem_Ico.mp (mem_filter.mp ht).1).1, hi.trans_eq mass.symm, ?_⟩
  apply le_of_mul_le_mul_left _ cp
  rw [mul_sum, show C * δ = 2 from div_mul_cancel₀ _ pos.ne']
  exact (sum_le_sum fun _ ht => (mem_filter.mp ht).2.le).trans (mass.trans_le lo)

end Score

end Rati.LogicalInduction.Compact
