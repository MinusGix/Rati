/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionMarket

/-!
# One blind schedule for locally comparable discounts

One share is bought each day except at a cube k³, where k are sold.
The preceding block contains quadratically many purchases. If the
discount at the sale is no more than a constant times each discount
in that block, these purchases eventually fund the sale. No positive
lower bound, summability hypothesis or quote access is needed.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Rati.LogicalInduction Forecast Finset

/-- A one-sided regularity condition. Fast decreases are allowed. -/
def NoSpike (d : Pay) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ i ≥ N, ∀ j, i ≤ j → j ≤ 8 * i → d j ≤ C * d i

def blind (n : ℕ) : ℝ := Calendar.schedule n

theorem efficient_blind : Efficient blind :=
  ⟨_, Calendar.fast_schedule, fun n => by simp [blind]⟩

theorem sell (k : ℕ) : blind (k ^ 3) = -(k:ℝ) := by simp [blind, Calendar.sale]

theorem buy_inside {i k : ℕ} (lo : k ^ 3 < i) (hi : i < (k + 1) ^ 3) : blind i = 1 := by
  have h (j : ℕ) : j ^ 3 ≠ i := by
    rcases le_or_gt j k with e|e
    · exact ((Nat.pow_le_pow_left e 3).trans_lt lo).ne
    · exact (hi.trans_le (Nat.pow_le_pow_left e 3)).ne'
  simp [blind, Calendar.buy h]

theorem cap (n : ℕ) : blind n ≤ 1 := by
  unfold blind
  exact_mod_cast Calendar.shares_le n

variable {d : Pay}

theorem block (hd : ∀ n, 0 ≤ d n) {C : ℝ} (hc : 0 < C) {N k : ℕ}
    (reg : ∀ i ≥ N, ∀ j, i ≤ j → j ≤ 8 * i → d j ≤ C * d i)
    (hk : N ≤ k) (large : C ≤ k) (pos : 1 ≤ k) :
    profit d blind (k ^ 3+1) ≤ profit d blind ((k + 1) ^ 3+1) := by
  let u := k ^ 3+1
  let v := (k + 1) ^ 3
  have uv : u ≤ v := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide : 3 ≠ 0)
  have terms (i : ℕ) (hi : i ∈ Ico u v) : d v ≤ C * (blind i * d i) := by
    obtain ⟨li, ti⟩ := mem_Ico.mp hi
    rw [buy_inside (k := k) li ti, one_mul]
    have l : k ^ 3 ≤ i := (Nat.le_succ _).trans li
    refine reg i (hk.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) k).trans l)) v ti.le ?_
    have a : v ≤ (2*k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow] at a
    exact a.trans (Nat.mul_le_mul_left _ l)
  have h := Finset.sum_le_sum terms
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, ← mul_sum, sum_Ico_eq_sub _ uv] at h
  have cnt : v-u = 3*k*(k + 1) := by
    rw [Nat.sub_eq_iff_eq_add uv]
    unfold v u
    ring
  have many : C * ((k:ℝ)+1) ≤ ((v-u:ℕ):ℝ) := by
    rw [cnt]
    push_cast
    gcongr
    linarith
  have mul := (mul_le_mul_of_nonneg_right many (hd v)).trans h
  change C * (k + 1 : ℝ) * d v ≤ C * (profit d blind v - profit d blind u) at mul
  rw [mul_assoc] at mul
  have le := le_of_mul_le_mul_left mul hc
  change profit d blind u ≤ profit d blind (v+1)
  rw [profit_succ d blind v, show blind v = -((k:ℝ)+1) by simp [v, sell]]
  linarith

theorem lower (hd : ∀ n, 0 ≤ d n) (h : NoSpike d) : ∃ A : ℝ, ∀ n, A ≤ profit d blind n := by
  obtain ⟨C, hc, N, reg⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let L := max (max N m) 1
  obtain ⟨r, _, hr⟩ := (range ((L+1) ^ 3+1)).exists_min_image (profit d blind)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  refine ⟨profit d blind r, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n ((L+1) ^ 3) with early|late
    · exact hr n (mem_range.mpr (Nat.lt_succ_of_le early))
    rcases n with _|n
    · omega
    by_cases h : ∃ j, j ^ 3 = n
    · obtain ⟨j, rfl⟩ := h
      have big : L+1 ≤ j := le_of_not_gt fun bad =>
        (Nat.not_lt.mpr (Nat.pow_lt_pow_left bad (by decide : 3 ≠ 0))) late
      rcases j with _|k
      · omega
      have eq : m ≤ k := by unfold L at big; omega
      have l : C ≤ k := hm.le.trans (Nat.cast_le.mpr eq)
      have a : k ^ 3 < (k + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
      exact (ih (k ^ 3+1) (by omega)).trans
        (block hd hc reg (by unfold L at big; omega) l (by unfold L at big; omega))
    · rw [profit_succ, show blind n = 1 by simp [blind, Calendar.buy (not_exists.mp h)]]
      exact (ih n (Nat.lt_succ_self _)).trans (le_add_of_nonneg_right (by simpa using hd n))

/-- A fixed, price-independent, polynomial-time exploit. Its large
marks may all disappear at the next disclosure. -/
theorem blind_exploits (hd : ∀ n, 0 ≤ d n) (h : NoSpike d) : Exploit d blind := by
  obtain ⟨A, ha⟩ := lower hd h
  constructor
  · apply funded_iff.mpr
    exact ⟨1-A, fun n => by constructor <;> linarith [ha (n+1), cap n]⟩
  · intro M
    obtain ⟨k, hk⟩ := exists_nat_gt (M-A)
    obtain ⟨w, hw, ew⟩ := possible truth (k ^ 3) false
    refine ⟨k ^ 3, w, hw, ?_⟩
    rw [mark _ _ hw, ew, sell]
    norm_num
    linarith [ha (k ^ 3+1)]

end Rati.SLT.Disclosure
