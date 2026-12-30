/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffBlockCash

/-!
# Inventories in a block of trades on one copy

Continuation requires a full sale at the preceding slot. The opening
sale covers any ordinary repurchase. All internal sales together
cover even the larger repurchase on the final day. As a result the
auxiliary account never needs capital for a net long position.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Tape

open Finset
open Relay (lot lot_pos stake stake_pos)

variable {k i : ℕ} {u : Tape} {f : ℚ}

private theorem prior_left (ok : u.Valid k f) (le : i ≤ u.stop k) :
    ∑ j ∈ range i, u.shares k j .left = 0 := by
  apply sum_eq_zero
  intro j hj
  have lt := (mem_range.mp hj).trans_le le
  obtain ⟨early, next⟩ := before lt
  have miss : j ≠ middle k + 1 := by unfold length at early; omega
  have sale := ok.sale (lt.trans (u.inside k)) next
  simp [shares, part, assign, miss, sale, max_eq_left (neg_nonpos.mpr (lot_pos k).le)]

theorem Valid.left (ok : u.Valid k f) (_pos : 0 < f) (j : ℕ) (le : j ≤ u.stop k + 1) :
    ∑ i ∈ range j, u.shares k i .left ≤ 1 := by
  cases j with
  | zero => simp
  | succ i =>
    have hit := Nat.le_of_succ_le_succ le
    rw [sum_range_succ, prior_left ok hit, zero_add]
    by_cases first : i = 0
    · simpa [shares, part, assign, mult, factor, first] using
        (ok _ (hit.trans_lt (u.inside k))).left.2
    by_cases last : i = middle k + 1
    · have nn := div_nonneg (stake_pos k).le (lot_pos k).le
      simp only [shares, mult, part, assign, factor, last, ↓reduceIte, reduceCtorEq]
      exact (mul_nonpos_of_nonneg_of_nonpos nn (min_le_left ..)).trans zero_le_one
    simp [shares, part, assign, first, last]

theorem Valid.right (ok : u.Valid k f) (_pos : 0 < f) (i : ℕ) (le : i ≤ u.stop k) :
    u.shares k i .right ≤ 1 := by
  simpa [shares, mult, part, assign] using (ok _ (le.trans_lt (u.inside k))).right.2

/-- The auxiliary inventory after the initial sale and `i` internal
sales, before any repurchase. -/
private theorem prior_aux (ok : u.Valid k f) (lt : i < u.stop k) :
    ∑ j ∈ range (i + 1), u.shares k j .aux = -lot k - i * lot k * lot k := by
  induction i with
  | zero =>
    have sale := ok.sale (lt.trans (u.inside k)) (before lt).2
    simp [shares, mult, part, assign, factor, sale, min_eq_right (neg_nonpos.mpr (lot_pos k).le)]
  | succ i ih =>
    obtain ⟨early, next⟩ := before lt
    have miss : i ≠ middle k := by unfold length at early; omega
    have sale := ok.sale (lt.trans (u.inside k)) next
    rw [sum_range_succ, ih (Nat.lt_of_succ_lt lt)]
    simp only [shares, mult, part, assign, factor, Nat.succ_ne_zero, Nat.succ.injEq, miss,
      reduceCtorEq, ↓reduceIte, sale, Nat.cast_succ]
    ring

private theorem cover (k : ℕ) : middle k * lot k * lot k = stake k / lot k := by
  have pos := stake_pos k
  simp only [middle, lot, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  change (512 * stake k) ^ 3 * stake k * (1 / (512 * stake k)) * (1 / (512 * stake k)) =
    stake k / (1 / (512 * stake k))
  field_simp

/-- Every repurchase is covered in units of the same copy. -/
theorem Valid.auxiliary (ok : u.Valid k f) (_pos : 0 < f) (j : ℕ)
    (le : j ≤ u.stop k + 1) : ∑ i ∈ range j, u.shares k i .aux ≤ 0 := by
  match j with
  | 0 => simp
  | 1 => simp [shares, part, assign, mult, factor]
  | i + 2 =>
    have hit := Nat.le_of_succ_le_succ le
    have size := (ok _ (hit.trans_lt (u.inside k))).left.2
    have pos := lot_pos k
    rw [sum_range_succ, prior_aux ok hit]
    by_cases last : i = middle k
    · subst i
      rw [cover]
      have nn := div_nonneg (stake_pos k).le pos.le
      have purchase : u.shares k (middle k + 1) .aux ≤ stake k / lot k := by
        simp only [shares, part, assign, mult, factor, Nat.succ_ne_zero, ↓reduceIte, reduceCtorEq]
        exact mul_le_of_le_one_right nn (max_le zero_le_one size)
      linarith only [pos, purchase]
    have purchase : u.shares k (i + 1) .aux ≤ lot k := by
      simpa [shares, part, assign, mult, factor, last] using mul_le_of_le_one_right pos.le size
    have nn : 0 ≤ (i : ℚ) * lot k * lot k := by positivity
    linarith only [nn, purchase]

/-- Even when all intermediate sales were made by the auxiliary account,
one of the two permanent accounts has the full short on an advance. -/
theorem Valid.peak (ok : u.Valid k f) (_pos : 0 < f) (up : u.Advance k) :
    u.shares k (u.stop k) .right = -stake k ∨
      ∑ i ∈ range (u.stop k + 1), u.shares k i .left ≤ -stake k := by
  rcases up with right | more
  · exact .inl (by simpa [shares, mult, part, assign] using right)
  right
  have final : u.stop k = middle k + 1 := by
    have hit := u.inside k
    have endpt : ¬u.stop k + 1 < length k := fun early => u.ends k ⟨early, more⟩
    unfold length at hit endpt
    omega
  have sale := ok.sale (u.inside k) more
  rw [sum_range_succ, prior_left ok le_rfl, zero_add]
  rw [final] at sale ⊢
  simp [shares, mult, part, assign, factor, sale, min_eq_right (neg_nonpos.mpr (lot_pos k).le),
    div_mul_cancel₀ _ (lot_pos k).ne']

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Tape
