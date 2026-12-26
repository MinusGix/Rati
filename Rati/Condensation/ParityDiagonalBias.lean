/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDiagonalRoot

/-!
# A single scalar equation directly in the common bias
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set TwoReader

variable (n : Noise) {q : ℝ}

/-- Compare a proposed common mark directly against both constraints.
The second slack is I(X;Y) - I(S;X), with X first in the order. -/
def slack (q : ℝ) := min (binEntropy n.p / 2 - side n.p q)
    ((log 2 - binEntropy n.p) - (entropy n.p q q - left n.p q q))

/-- One bias, obtained without any inversion by finding the zero of `slack`. -/
def bias := firstMark n (value n)

theorem bias_mem : bias n ∈ Ioo (0 : ℝ) 1 :=
  ⟨(first_zero n).symm.trans_lt (first_strict n (start_mem n) (mem n) (pos n)),
    (first_spec n (mem n)).1.2⟩

theorem side_bias : side n.p (bias n) = value n := (first_spec n (mem n)).2

theorem slack_eq (q : ℝ) :
    slack n q = min (binEntropy n.p / 2) (joint n.p q q) - side n.p q := by
  rw [slack,← min_sub_sub_right,joint]
  congr 1
  ring

theorem slack_zero : slack n (bias n) = 0 := by
  rw [slack_eq,side_bias,sub_eq_zero]
  exact (fixed n).symm

theorem below (hq : q ∈ Icc (0 : ℝ) 1) (lt : q < bias n) :
    side n.p q < value n ∧ value n < joint n.p q q := by
  have h := bias_mem n
  have a := joint_strict_right n (lt.trans h.2) hq.2 h.2.le lt
  have b := joint_strict_left n h.2 hq.2 h.2.le lt
  exact ⟨lt_of_not_ge fun le => lt.not_ge ((first_le_iff n (mem n) hq).mpr le),
    ((le_value n (mem n)).mp le_rfl).trans_lt (b.trans a)⟩

theorem above (hq : q ∈ Icc (0 : ℝ) 1) (lt : bias n < q) :
    value n < side n.p q ∧ min (binEntropy n.p / 2) (joint n.p q q) ≤ value n := by
  refine ⟨lt_of_not_ge fun le => lt.not_ge (le_first n (mem n) hq le),?_⟩
  rcases hq.2.eq_or_lt with e|p
  · subst q
    rw [joint_one]
    exact (min_le_right _ _).trans (pos n).le
  have h := bias_mem n
  have a := joint_strict_left n p h.2.le hq.2 lt
  have b := joint_strict_right n h.2 h.2.le hq.2 lt
  exact (min_le_min_left _ (a.trans b).le).trans_eq (fixed n).symm

theorem sign_bias (hq : q ∈ Icc (0 : ℝ) 1) :
    (0 < slack n q ↔ q < bias n) ∧ (slack n q = 0 ↔ q = bias n) ∧
      (slack n q < 0 ↔ bias n < q) := by
  rcases lt_trichotomy q (bias n) with low|e|high
  · obtain ⟨a,b⟩ := below n hq low
    have h : 0 < slack n q := by
      rw [slack_eq]
      exact sub_pos.mpr (a.trans_le (le_min (mem n).2 b.le))
    simp [low,h,h.ne',h.not_gt,low.ne,low.not_gt]
  · simp [e,slack_zero]
  obtain ⟨a,b⟩ := above n hq high
  have h : slack n q < 0 := by rw [slack_eq]; exact sub_neg.mpr (b.trans_lt a)
  simp [high,h,h.ne,h.not_gt,high.ne',high.not_gt]

/-- The least cost with the old solution still available can be
found by solving a single equation on the whole unit interval. -/
theorem unique_bias : ∃! q, q ∈ Icc (0 : ℝ) 1 ∧ slack n q = 0 :=
  ⟨_,⟨Ioo_subset_Icc_self (bias_mem n),slack_zero n⟩,
    fun _ h => (sign_bias n h.1).2.1.mp h.2⟩

theorem bias_before (low : n.p ≤ crossing.p) : bias n = gateMark n := by
  symm
  apply (sign_bias n (Ioo_subset_Icc_self ⟨gateMark_pos n,gateMark_lt n⟩)).2.1.mp
  have h := not_lt.mp (mt (sign n).mp low.not_gt)
  change binEntropy n.p / 2 - joint n.p (gateMark n) (gateMark n) ≤ 0 at h
  rw [slack_eq,(gateMark_spec n).2,min_eq_left (sub_nonpos.mp h),sub_self]

theorem joint_bias (high : crossing.p ≤ n.p) :
    joint n.p (bias n) (bias n) = value n := by
  rcases high.eq_or_lt with e|lt
  · have eq : crossing = n := by
      generalize crossing = m at *
      cases n
      cases m
      cases e
      rfl
    rw [← side_bias,bias_before n e.ge,← eq,(gateMark_spec crossing).2]
    exact costs_match.2
  have a := ((value_lt_iff n).mpr ((sign n).mpr lt)).trans_le (min_le_left _ _)
  have h := fixed n
  exact (min_eq_right (show jointAt n (value n) ≤ binEntropy n.p / 2 by
    by_contra! bad
    exact a.ne (h.trans (min_eq_left bad.le)))).symm.trans h.symm

/-- At and above the crossing the optimal common bias is unique
among equal marks. The cost comparison includes both endpoints. -/
theorem optimal_iff (high : crossing.p ≤ n.p) (hq : q ∈ Icc (0 : ℝ) 1) :
    cost n.p q q = value n ↔ q = bias n := by
  rw [cost_eq n hq]
  constructor
  · intro e
    obtain ⟨a,b⟩ := max_le_iff.mp e.le
    exact le_antisymm (le_first n (mem n) hq a)
      (le_of_not_gt fun lt => b.not_gt (below n hq lt).2)
  rintro rfl
  rw [side_bias,joint_bias n high,max_self]

/-- Only the information shared with the first reader needs to
match. The budget bound selects the relevant part of the curve. -/
theorem optimal_iff_info (high : crossing.p ≤ n.p)
    {U : Type} [Fintype U] (μ : Law U) (u : U → Bool) :
    let ρ := law n μ μ
    let s := priority u u
    worst ρ obs (raw obs s) = value n ↔
      ρ.given s (obs true) ≤ binEntropy n.p / 2 ∧
      ρ.H s - ρ.given s (obs false) = info ρ obs := by
  dsimp only
  have hq := unit_mass μ u
  rw [worst_eq,optimal_iff n high hq,given_right,H_eq,given_left,info_eq]
  constructor
  · intro e
    rw [e,side_bias]
    have k := joint_bias n high
    rw [joint,side_bias] at k
    exact ⟨(mem n).2,by linarith only [k]⟩
  rintro ⟨a,b⟩
  apply (sign_bias n hq).2.1.mp
  rw [slack,b,sub_self,min_eq_right (sub_nonneg.mpr a)]

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
