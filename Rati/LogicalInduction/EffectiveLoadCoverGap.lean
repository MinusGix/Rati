/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCover
import Rati.LogicalInduction.EffectiveLoadCost

/-!
# Nonattainment of the optimal cover weight

In world `(m, d)` with `0 < d ≤ 1`, claim `m` pays zero and the previous
claim pays `d`. This world disappears on day `m + 1`. The first two
claims can sustain losses arbitrarily close to two in a single mark,
but no mark realizes both losses in full. The packing optimum is one
and the possible cover weights form the open ray above one.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load.CoverGap

open Finset

def stream : WorldStream (ℕ × ℚ) where
  atDay n := {w | w.2 = 0 ∨ n ≤ w.1 ∧ 0 < w.2 ∧ w.2 ≤ 1}
  anti _ _ le _ hw := hw.imp_right fun h => ⟨le.trans h.1, h.2⟩

def pay (w : ℕ × ℚ) (i : ℕ) : ℚ :=
  if w.2 = 0 then 1 else if i = w.1 then 0 else if i + 1 = w.1 then w.2 else 1

theorem live : stream.limit.Nonempty :=
  ⟨(0, 0), Set.mem_iInter.mpr (fun _ => Or.inl rfl)⟩

theorem days : OpenDays stream pay where
  unit n w hw := by
    rcases hw with hz | ⟨_, lo, hi⟩
    · simp [pay, hz]
    unfold pay
    split_ifs <;> first | exact ⟨lo.le, hi⟩ | simp
  zero n := ⟨(n, 1), Or.inr ⟨le_rfl, one_pos, le_rfl⟩, by simp [pay]⟩

theorem two_days (i : ℕ) (w : ℕ × ℚ) (hw : w ∈ stream.atDay (i + 2)) : pay w i = 1 := by
  rcases hw with hz | ⟨late, _⟩
  · simp [pay, hz]
  simp [pay, show i ≠ w.1 by omega, show i + 1 ≠ w.1 by omega]

theorem settled : Settles stream pay := fun i => ⟨i + 2, two_days i⟩

private theorem packed {x : ℕ → ℚ} (hx : Feasible stream pay x) : x 0 + x 1 ≤ 1 := by
  by_contra! large
  let d := (x 0 + x 1 - 1) / 2
  have pos : 0 < d := half_pos (sub_pos.mpr large)
  have small : d ≤ 1 := by
    unfold d
    linarith only [hx.le_one days 0, hx.le_one days 1]
  have loss := hx.2 1 (1, d) (Or.inr ⟨le_rfl, pos, small⟩)
  norm_num [sum_range_succ, pay, pos.ne'] at loss
  have bound := mul_le_of_le_one_right pos.le (hx.le_one days 0)
  unfold d at loss bound
  linarith only [large, loss, bound]

theorem optimum :
    IsGreatest {y : ℚ | ∃ x, Feasible stream pay x ∧ x 0 + x 1 = y} 1 := by
  refine ⟨⟨_, days.single 0, by simp⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact packed hx

private theorem row_lt (p : ℕ × ℕ × ℚ) (hp : p.2 ∈ stream.atDay p.1) :
    row pay p 0 + row pay p 1 < 2 := by
  by_cases n : p.1 = 0
  · have zero : row pay p 1 = 0 := by simp [row, n]
    linarith only [zero, (days.row_unit p hp 0).2]
  have pos : 0 < pay p.2 0 := by
    rcases hp with hz | ⟨le, lo, _⟩
    · simp [pay, hz]
    unfold pay
    rw [ite_eq_right lo.ne', ite_eq_right (show 0 ≠ p.2.1 by omega)]
    split
    · exact lo
    exact one_pos
  have first : row pay p 0 < 1 := by
    rw [row, ite_eq_left (Nat.zero_le _)]
    exact sub_lt_self _ pos
  linarith only [first, (days.row_unit p hp 1).2]

theorem total_gt (z : Cover stream pay {0, 1} (fun _ => 1)) : 1 < z.total := by
  have base : 1 ≤ z.total := by simpa using z.bounds days (days.single 0)
  have pos : 0 < z.size := by
    by_contra! le
    norm_num [Cover.total, Nat.eq_zero_of_le_zero le] at base
  have weight : 0 < z.weight := by
    by_contra! le
    norm_num [Cover.total, le_antisymm le z.nn] at base
  have both := add_le_add (z.covers 0 (by simp)) (z.covers 1 (by simp))
  rw [← sum_add_distrib] at both
  have lt : (1 : ℚ) + 1 < ∑ _j : Fin z.size, z.weight * 2 := by
    apply both.trans_lt
    apply sum_lt_sum_of_nonempty ⟨⟨0, pos⟩, mem_univ _⟩
    intro j _
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left (row_lt _ (z.live j)) weight
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lt
  unfold Cover.total
  linarith only [lt]

theorem cover_iff (H : ℚ) :
    (∃ z : Cover stream pay {0, 1} (fun _ => 1), z.total = H) ↔ 1 < H := by
  constructor
  · rintro ⟨z, rfl⟩
    exact total_gt z
  intro slack
  apply (finite_duality days).mp _ H slack
  exact fun x hx => by simpa using packed hx

end Rati.LogicalInduction.Universal.Effective.Load.CoverGap
