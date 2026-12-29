/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerBooks
import Rati.LogicalInduction.EffectiveCornerHorizonLedger
import Rati.LogicalInduction.Worldless

/-!
# Pricing unresolved copies with a fixed trading horizon

A copy can first be traded `H` days before its own date. Unresolved
copies have weights between `8⁻ᴴ` and one. Each weight shrinks by a
factor of eight overnight, then vanishes when the bit is confirmed.
The two observed quotes depend on separate parameters.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Horizon

open Finset OpenFrontier

variable {H n : ℕ} {a b : ℚ} {P : Prices} {T : Trader Claim ℚ}

/-- A limit on trade destinations. Expressions may read other prices. -/
def Listed (H : ℕ) (T : Trader Claim ℚ) : Prop :=
  ∀ n j, n + H < j → T n (some j) = 0

def weight (H n : ℕ) : Claim → ℚ
  | none => 0
  | some j => if n ≤ j then scale (n + H - j) else 0

theorem weight_unit (H n : ℕ) (j : Claim) :
    0 ≤ weight H n j ∧ weight H n j ≤ 1 := by
  cases j with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some j =>
    rw [weight]
    split
    · exact ⟨(scale_pos _).le, scale_le _⟩
    exact ⟨le_rfl, zero_le_one⟩

theorem weight_low {j : ℕ} (unresolved : n ≤ j) : scale H ≤ weight H n (some j) := by
  rw [weight, ite_eq_left unresolved]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (show n + H - j ≤ H by omega)

theorem rolls {j : ℕ} (listed : j ≤ n + H) (later : n < j) :
    8 * weight H (n + 1) (some j) = weight H n (some j) := by
  rw [weight, weight, ite_eq_left (show n + 1 ≤ j from later), ite_eq_left later.le,
    show n + 1 + H - j = n + H - j + 1 by omega]
  unfold scale
  rw [pow_succ]
  ring

/-- The common price is shifted on the same scale as the earliest unresolved copy. -/
def row (H n : ℕ) (a b : ℚ) : Claim → ℚ :=
  (1 / 2 + shift H a) • payout all - gap a b • weight H n

theorem quote (H n : ℕ) (a b : ℚ) (j : Claim) :
    row H n a b j = 1 / 2 + shift H a - gap a b * weight H n j := by
  simp [row, top]

theorem reference (H n : ℕ) (a b : ℚ) : row H n a b none = 1 / 2 + shift H a := by
  simp [quote, weight]

theorem current (H n : ℕ) (a b : ℚ) : row H n a b (some n) = 1 / 2 - shift H b := by
  simp [quote, weight, shift, gap]
  ring

theorem row_unit (H n : ℕ) (ha : Box a) (hb : Box b) (j : Claim) :
    0 ≤ row H n a b j ∧ row H n a b j ≤ 1 := by
  rw [quote]
  obtain ⟨nn, le, cap⟩ := sizes H ha hb
  obtain ⟨lo, hi⟩ := weight_unit H n j
  constructor <;> linarith only [nn, le, cap, mul_nonneg (nn.trans le) lo,
    mul_le_of_le_one_right (nn.trans le) hi]

/-- The value of outstanding positions using the current weights. -/
noncomputable def exposure (H : ℕ) (T : Trader Claim ℚ) (n : ℕ) : ℚ :=
  value (weight H n) (holdings T n)

/-- Before the first trade the book is empty. -/
noncomputable def carry (H : ℕ) (T : Trader Claim ℚ) (n : ℕ) : ℚ :=
  value (weight H n) (∑ i ∈ range n, T i)

theorem exposure_eq (H : ℕ) (T : Trader Claim ℚ) (n : ℕ) :
    exposure H T n = carry H T n + value (weight H n) (T n) := by
  simp only [exposure, carry, holdings, sum_range_succ, value_add]

theorem Listed.support (listed : Listed H T) {j : ℕ}
    (held : some j ∈ (holdings T n).support) : j ≤ n + H := by
  by_contra! late
  apply Finsupp.mem_support_iff.mp held
  rw [holdings, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun i hi => listed i j
    ((Nat.add_le_add_right (Nat.le_of_lt_succ (mem_range.mp hi)) _).trans_lt late)

/-- Fail exactly the unresolved copies with positive holdings. This bounds
the value of every fractional loss vector supported on unresolved copies. -/
theorem loss_bound (ok : Funded P T) (p : Claim → ℚ) (off : p none = 0)
    (past : ∀ i < n, p (some i) = 0)
    (box : ∀ j ∈ (holdings T n).support, 0 ≤ p j ∧ p j ≤ 1) :
    value p (holdings T n) ≤ (start P T (n + 1)).top + 3 := by
  let w : ℕ → Bool := fun j => decide (j < n ∨ holdings T n (some j) ≤ 0)
  have live : some w ∈ stream.atDay n :=
    Spread.some_mem.mpr (fun _ lt => decide_eq_true (.inl lt))
  have bound : value p (holdings T n) ≤
      value (payout all - payout (some w)) (holdings T n) := by
    apply sum_le_sum
    intro j hj
    simp only [Pi.sub_apply, top]
    cases j with
    | none => simp [off, payout, Spread.pay]
    | some i =>
      by_cases lt : i < n
      · simp [past i lt, payout, Spread.pay, bitPayoff, w, lt]
      rcases le_or_gt (holdings T n (some i)) 0 with neg | pos
      · simpa [payout, Spread.pay, bitPayoff, w, neg] using
          mul_nonpos_of_nonpos_of_nonneg neg (box _ hj).1
      simpa [payout, Spread.pay, bitPayoff, w, lt, pos.not_ge] using
        mul_le_of_le_one_right pos.le (box _ hj).2
  have low := ok n _ live
  rw [value_sub_left] at bound
  rw [start_eq]
  simp only [Worldless.profit] at low ⊢
  linarith only [bound, low]

theorem weighted (H : ℕ) (ok : Funded P T) (n : ℕ) :
    -3 ≤ (start P T (n + 1)).top - exposure H T n := by
  have bound := loss_bound (n := n) ok (weight H n) rfl
    (fun i lt => by simp [weight, lt.not_ge]) (fun j _ => weight_unit _ _ j)
  unfold exposure
  linarith only [bound]

/-- Removing the newly settled copy costs at most the top mark plus the reserve. -/
theorem roll_bound (listed : Listed H T) (ok : Funded P T) (n : ℕ) :
    exposure H T n - 8 * carry H T (n + 1) ≤ (start P T (n + 1)).top + 3 := by
  let p := weight H n - (8 : ℚ) • weight H (n + 1)
  have bound : value p (holdings T n) ≤ (start P T (n + 1)).top + 3 := by
    apply loss_bound ok
    · simp [p, weight]
    · intro i lt
      simp [p, weight, lt.not_ge, (lt.trans (Nat.lt_succ_self n)).not_ge]
    intro j hj
    cases j with
    | none => simp [p, weight]
    | some i =>
      rcases lt_or_ge n i with later | early
      · simp [p, rolls (listed.support hj) later]
      have zero : weight H (n + 1) (some i) = 0 := by
        simp [weight, (Nat.lt_succ_of_le early).not_ge]
      simpa only [p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero, mul_zero, sub_zero] using
        weight_unit H n (some i)
  unfold p at bound
  rw [value_sub_left, value_smul_left] at bound
  change exposure H T n - 8 * carry H T (n + 1) ≤ _ at bound
  exact bound

/-- The carry differs from one eighth of yesterday's exposure only
through the expired copy. Its positive holdings cost at most 12. -/
theorem overnight (listed : Listed H T) (ok : Funded P T)
    (ready : (start P T (n + 1)).ready) (low : -512 ≤ exposure H T n) :
    -66 ≤ carry H T (n + 1) := by
  have bound := roll_bound listed ok n
  linarith only [low, bound, ready.2.2]

theorem entry (ok : Funded P T) (prices : P n = row H n a b)
    (ha : Box a) (hb : Box b) (low : -66 ≤ carry H T n) :
    Entry H (start P T n) (start P T (n + 1)) a b (exposure H T n) := by
  refine ⟨ok.start_ok _, weighted H ok _, ?_⟩
  have zero : value (payout none) (T n) = 0 := by simp [value, payout, Spread.pay]
  obtain ⟨nn, le, _⟩ := sizes H ha hb
  rw [exposure_eq]
  simp only [Balance.mean, start, sum_range_succ, dayProfit, profit_value, prices, row,
    value_sub_left, value_smul_left, zero]
  linarith only [mul_le_mul_of_nonneg_left low (nn.trans le)]

/-- Subtract the minimum weight on the unresolved copies that fail in
one given world. The remainder is still a fractional loss vector. -/
theorem upper_of {B : ℚ} (ok : Funded P T) (ready : (start P T (n + 1)).ready)
    (low : -B ≤ exposure H T n) (w : State) (hw : w ∈ stream.atDay n) :
    worldProfit P payout T w n ≤ 9 + (B + 12) / scale H := by
  have nn : 0 ≤ B + 12 := by linarith only [low, weighted H ok n, ready.2.2]
  have pos := scale_pos H
  cases w with
  | none =>
    have bound : worldProfit P payout T none n ≤ 9 := ready.2.1
    exact bound.trans (le_add_of_nonneg_right (by positivity))
  | some w =>
    let p := weight H n - scale H • (payout all - payout (some w))
    have past : ∀ j < n, w j = true := Spread.some_mem.mp hw
    have bound : value p (holdings T n) ≤ (start P T (n + 1)).top + 3 := by
      apply loss_bound ok
      · simp [p, weight, all, payout, Spread.pay]
      · intro j lt
        simp [p, weight, lt.not_ge, payout, Spread.pay, bitPayoff, all, past j lt]
      intro j _
      cases j with
      | none => simp [p, weight, all, payout, Spread.pay]
      | some i =>
        obtain ⟨lo, hi⟩ := weight_unit H n (some i)
        cases eq : w i with
        | true =>
          simpa [p, payout, Spread.pay, bitPayoff, all, eq] using And.intro lo hi
        | false =>
          have later : n ≤ i := le_of_not_gt fun lt => Bool.noConfusion ((past i lt).symm.trans eq)
          have lb := weight_low (H := H) later
          simpa [p, payout, Spread.pay, all, bitPayoff, eq] using
            And.intro (sub_nonneg.mpr lb) ((sub_le_self _ pos.le).trans hi)
    unfold p at bound
    rw [value_sub_left, value_smul_left, value_sub_left] at bound
    have high : worldProfit P payout T all n ≤ 9 := ready.2.2
    have paid : exposure H T n - scale H *
        (worldProfit P payout T all n - worldProfit P payout T (some w) n) ≤ 12 := by
      simp only [Worldless.profit, sub_sub_sub_cancel_right, exposure]
      linarith only [bound, ready.2.2]
    rw [← sub_le_iff_le_add', le_div_iff₀ pos]
    linarith only [low, paid, mul_le_mul_of_nonneg_left high pos.le]

theorem upper (ok : Funded P T) (ready : (start P T (n + 1)).ready)
    (low : -512 ≤ exposure H T n) (w : State) (hw : w ∈ stream.atDay n) :
    worldProfit P payout T w n ≤ 9 + 524 / scale H := by
  convert upper_of ok ready low w hw using 1
  norm_num

end Rati.LogicalInduction.Universal.Effective.Corner.Horizon
