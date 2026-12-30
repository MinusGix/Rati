/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixedPositions

/-!
# Combining the two types of orders in a single ledger

Test an earlier order against today's weights. On a day with one
leg pinned, their value at the pin is zero today. The mean change
therefore pays directly for that position. On the other dates the
overlap bound pays instead. The mean changes telescope across all
dates, regardless of the switching pattern.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Calendar Existence Adaptive Reader Finset

variable {g h : ℕ → ℕ} {K n i : ℕ} {P Q : Prices} {l r : Team h} {T : Trader Claim ℚ}

theorem no_pin_cost (g : ℕ → ℕ) (K : ℕ) (lt : i < n) (pin : Bool) :
    weight g K n (leg pin i) = 0 := by
  cases pin <;> simp [weight, leg, lt.not_ge]

theorem Prefix.daily (pre : Prefix g K l r P n) (prices : UnitPrices P) (lt : i < n) :
    4 * (mean l r P (i + 1) - mean l r P i) - 4 * eps i - charge g K n i ≤
      value (weight g K n) (total l r P i) := by
  rcases pre i lt with ⟨same, gain, low, other⟩ | ⟨pin, test⟩
  · have list (s : Bool) (m : Team h) : ∀ j, g i < j → book s m P i (some j) = 0 :=
      fun j late => (Calendar.Menu.desk s m).listed _ _ j (same ▸ late)
    obtain ⟨x, y⟩ := (pre.restrict lt.le).maxed prices
    obtain ⟨a, b⟩ := (pre.restrict (Nat.succ_le_of_lt lt)).maxed prices
    have left := earlier_debit lt (list false l) (raised prices false l) x a low
    have right := earlier_debit lt (list true r) (raised prices true r) y b other
    rw [total, value_add]
    linarith only [left, right, eps_pos i, gain]
  have cost := test (weight g K n) (weight_unit g K n)
  rw [no_pin_cost g K lt, zero_mul, sub_zero] at cost
  linarith only [cost, charge_nonneg g K n i]

theorem Prefix.joint (pre : Prefix g K l r P n) (prices : UnitPrices P) (cap : Bounded g K) :
    -158 ≤ carry g K (book false l P) n + carry g K (book true r P) n := by
  have paid := sum_le_sum (s := range n) fun i hi => pre.daily prices (mem_range.mp hi)
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, telescope] at paid
  simp only [total, value_add, sum_add_distrib] at paid
  rw [carry, carry, value_finset_sum, value_finset_sum]
  linarith only [paid, mean_low prices l r n, eps_total n, charges cap n]

theorem Prefix.inherit_positions (pre : Prefix g K l r P n)
    (prices : UnitPrices P) (cap : Bounded g K) :
    -264 ≤ carry g K (book false l P) n ∧ -264 ≤ carry g K (book true r P) n := by
  have both := pre.joint prices cap
  obtain ⟨lo, hi⟩ := pre.maxed prices
  constructor
  · linarith only [both, carry_high (raised prices true r) hi g K]
  linarith only [both, carry_high (raised prices false l) lo g K]

/-- On the current day the test can have nonzero value on the pin.
The total order's change of payoff between the two permanent worlds
bounds this extra term independently of the number of open claims. -/
theorem Prefix.final_cost (pre : Prefix g K l r P (n + 1)) (prices : UnitPrices P)
    {pin : Bool} (tested : Checks l r P n pin (eps n)) :
    -88 ≤ value (weight g K n) (total l r P n) := by
  have cost := tested (weight g K n) (weight_unit g K n)
  obtain ⟨low, high⟩ := weight_unit g K n (leg pin n)
  have fee := mul_le_mul_of_nonneg_left (pre.change prices) low
  linarith only [fee, high, cost, mean_low prices l r (n+1), eps_le n,
    (pre.restrict (Nat.le_succ _)).budget]

theorem Prefix.closing (pre : Prefix g K l r P (n + 1)) (prices : UnitPrices P)
    (cap : Bounded g K) :
    -2048 ≤ exposure g K (book false l P) n ∧ -2048 ≤ exposure g K (book true r P) n := by
  rcases pre n (Nat.lt_succ_self n) with main | ⟨pin, test⟩
  · exact main.2.2
  have joint := (pre.restrict (Nat.le_succ _)).joint prices cap
  have valueNow := pre.final_cost prices test
  rw [total, value_add] at valueNow
  have cost :
      -246 ≤ exposure g K (book false l P) n + exposure g K (book true r P) n := by
    rw [exposure_eq, exposure_eq]
    linarith only [joint, valueNow]
  obtain ⟨left, right⟩ := pre.maxed prices
  constructor
  · linarith only [cost, closing_credit (raised prices true r) right g K]
  linarith only [cost, closing_credit (raised prices false l) left g K]

open Horizon (scale scale_pos)
open OpenFrontier (bitPayoff)

/-- A finite cap uniform over trading dates and plausible worlds. -/
def limit (K : ℕ) := 11 + 2062 / scale ((K+1) * K)

theorem upper (ok : Funded P T) (high : Maxed P T (n + 1)) (cap : Bounded g K)
    (low : -2048 ≤ exposure g K T n) (w : State) (hw : w ∈ stream.atDay n) :
    worldProfit P payout T w n ≤ limit K := by
  have pos := scale_pos ((K + 1) * K)
  cases w with
  | none =>
    have bound : worldProfit P payout T none n ≤ 11 := high.1
    exact bound.trans (le_add_of_nonneg_right (by positivity))
  | some w =>
    let z := scale ((K + 1) * K) • (payout all - payout (some w))
    have past : ∀ j < n, w j = true := Spread.some_mem.mp hw
    have fits : ∀ j, 0 ≤ z j ∧ z j ≤ weight g K n j := by
      rintro (_ | j)
      · simp [z, payout, Spread.pay, all, weight]
      cases eq : w j with
      | true =>
        simpa [z, payout, Spread.pay, all, bitPayoff, eq] using (weight_unit g K n (some j)).1
      | false =>
        have late : n ≤ j := le_of_not_gt fun lt => Bool.noConfusion ((past j lt).symm.trans eq)
        simpa [z, payout, Spread.pay, all, bitPayoff, eq] using
          And.intro pos.le (weight_low cap late)
    have paid := debit ok high low fits
    unfold z at paid
    rw [value_smul_left, value_sub_left] at paid
    have topMark : worldProfit P payout T all n ≤ 11 := high.2
    rw [limit, ← sub_le_iff_le_add', le_div_iff₀ pos]
    rw [Worldless.profit] at topMark ⊢
    linarith only [paid, mul_le_mul_of_nonneg_left topMark pos.le]

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed
