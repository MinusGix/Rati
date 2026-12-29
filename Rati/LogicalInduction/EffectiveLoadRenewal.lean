/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCost

/-!
# How much risk must be released?

If a positive fraction `r` eventually becomes available after every finite
position, append `r` times an arbitrary continuation to a prefix within
`r * ε` of optimality. This gives a single cutoff for all continuations.
A claim may still have a lasting, strictly positive potential loss.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {a b x y : ℕ → ℚ} {r : ℚ}

theorem Settles.renews (settle : Settles W pay) : Renews W pay := by
  choose date final using settle
  refine ⟨1, one_pos, le_rfl, fun x _ k =>
    ⟨max k ((range k).sup date), le_max_left .., fun w hw => ?_⟩⟩
  rw [sub_self]
  apply le_of_eq
  exact sum_eq_zero fun i hi => by
    rw [final i w (W.anti ((le_sup (f := date) hi).trans (le_max_right ..)) hw)]
    simp

/-- Keep the prefix, wait, then buy a fixed fraction of a second portfolio. -/
theorem Feasible.resume (hx : Feasible W pay x) (hy : Feasible W pay y)
    (h : OpenDays W pay) (pos : 0 < r) {k n : ℕ} (le : k ≤ n)
    (room : ∀ w ∈ W.atDay n, ∑ i ∈ range k, x i * (1 - pay w i) ≤ 1 - r) :
    Feasible W pay (fun i => if i < k then x i else if n ≤ i then r * y i else 0) := by
  simp only [Feasible]
  refine ⟨fun i => ?_, fun t w hw => ?_⟩
  · split
    · exact hx.1 i
    split
    · exact mul_nonneg pos.le (hy.1 i)
    exact le_rfl
  rcases lt_or_ge t n with early | late
  · refine (sum_le_sum ?_).trans (hx.2 t w hw)
    intro i hi
    have it := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [ite_eq_right (it.trans_lt early).not_ge]
    apply mul_le_mul_of_nonneg_right _ (h.loss hw it).1
    split
    · exact le_rfl
    exact hx.1 i
  rw [← sum_range_add_sum_Ico _ (le.trans (Nat.le_succ_of_le late))]
  refine le_trans (add_le_add ?_ ?_) (sub_add_cancel (1 : ℚ) r).le
  · refine le_trans (sum_le_sum ?_) (room w (W.anti late hw))
    intro i hi
    rw [ite_eq_left (mem_range.mp hi)]
  have cost : r * (∑ i ∈ range (t + 1), y i * (1 - pay w i)) ≤ r :=
    mul_le_of_le_one_right pos.le (hy.2 t w hw)
  rw [mul_sum] at cost
  refine le_trans ?_ cost
  have sub : Ico k (t + 1) ⊆ range (t + 1) := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro i hi
    have nn := (h.loss hw (Nat.le_of_lt_succ (mem_Ico.mp hi).2)).1
    rw [ite_eq_right (mem_Ico.mp hi).1.not_gt, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ nn
    split
    · exact le_rfl
    exact mul_nonneg pos.le (hy.1 i)
  exact fun i hi _ => mul_nonneg pos.le
    (mul_nonneg (hy.1 i) (h.loss hw (Nat.le_of_lt_succ (mem_range.mp hi))).1)

/-- The waiting time depends on the near optimizer, never on a subsequent
choice of portfolio. No real-valued supremum or limiting world is needed. -/
theorem Cost.tails (cost : Cost W pay a) (h : OpenDays W pay)
    (renew : Renews W pay) : Tails W pay a := by
  refine ⟨cost, fun m ε pos => ?_⟩
  obtain ⟨r, rp, _, free⟩ := renew
  let S := {v : ℚ | ∃ y, Feasible W pay y ∧ ∃ k, v = ∑ i ∈ range k, y i * a i}
  have live : S.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => le_rfl, by simp⟩, 0, by simp⟩
  obtain ⟨nn, B, cap⟩ := cost
  have bound : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, hy, k, rfl⟩
    exact cap y hy k
  obtain ⟨_, ⟨y, hy, k, rfl⟩, best⟩ := near_max live bound (mul_pos rp pos)
  obtain ⟨l, kl, room⟩ := free y hy k
  let n := max l m
  have kn : k ≤ n := kl.trans (le_max_left ..)
  refine ⟨n, le_max_right .., fun x hx t ht => ?_⟩
  let z i := if i < k then y i else if n ≤ i then r * x i else 0
  have hz : Feasible W pay z :=
    hy.resume hx h rp kn fun w hw => room w (W.anti (le_max_left ..) hw)
  have improve := best _ ⟨z, hz, t, rfl⟩
  have first : (∑ i ∈ range k, y i * a i) ≤ ∑ i ∈ range n, z i * a i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono kn)
      fun i _ _ => mul_nonneg (hz.1 i) (nn i))
    exact sum_le_sum fun i hi => by simp [z, mem_range.mp hi]
  have last : r * (∑ i ∈ Ico n t, x i * a i) = ∑ i ∈ Ico n t, z i * a i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have le := (mem_Ico.mp hi).1
    simp [z, (kn.trans le).not_gt, le, mul_assoc]
  have joined := add_le_add first last.le
  rw [sum_range_add_sum_Ico _ ht] at joined
  exact le_of_mul_le_mul_left (le_of_add_le_add_left (joined.trans improve)) rp

theorem Tails.scale (tails : Tails W pay a) (nn : 0 < r) :
    Tails W pay (fun n => r * a n) := by
  refine ⟨tails.1.scale nn.le, fun m ε pos => ?_⟩
  obtain ⟨n, after, small⟩ := tails.2 m (div_pos pos nn)
  refine ⟨n, after, fun x hx t le => ?_⟩
  simp only [mul_left_comm (x _) r, ← mul_sum]
  exact (le_div_iff₀' nn).mp (small x hx t le)

end Rati.LogicalInduction.Universal.Effective.Load
