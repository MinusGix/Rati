/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCalendarRates

/-!
# The cost of carrying earlier orders

At each date the firm has a lower bound on the weighted value of
its closing position. Solvency also bounds every fractional loss on
the unresolved claims. Together these statements bound the weight of
an earlier order at today's prices, even when a copy was unavailable
for many intervening dates.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Calendar

open Finset OpenFrontier
open Horizon (scale scale_pos scale_le shift gap)

variable {h : ℕ → ℕ} {K n i : ℕ} {P : Prices} {T : Trader Claim ℚ}

/-- Weighted holdings after the orders on day `n`. -/
noncomputable def exposure (h : ℕ → ℕ) (K : ℕ) (T : Trader Claim ℚ) (n : ℕ) : ℚ :=
  value (weight h K n) (holdings T n)

/-- The opening holdings valued at the weights for day `n`. -/
noncomputable def carry (h : ℕ → ℕ) (K : ℕ) (T : Trader Claim ℚ) (n : ℕ) : ℚ :=
  value (weight h K n) (∑ i ∈ range n, T i)

theorem exposure_eq (h : ℕ → ℕ) (K : ℕ) (T : Trader Claim ℚ) (n : ℕ) :
    exposure h K T n = carry h K T n + value (weight h K n) (T n) := by
  simp only [exposure, carry, holdings, sum_range_succ, value_add]

/-- A fractional test dominated by today's weights is also a valid
loss test on every earlier date. -/
theorem credit (ok : Funded P T) (earlier : i ≤ n)
    {p : Claim → ℚ} (fits : ∀ j, 0 ≤ p j ∧ p j ≤ weight h K n j) :
    value p (holdings T i) ≤ (start P T (i + 1)).top + 3 := by
  apply Horizon.loss_bound ok
  · exact le_antisymm (fits none).2 (fits none).1
  · intro j lt
    apply le_antisymm _ (fits _).1
    exact (fits _).2.trans_eq (by simp [weight, (lt.trans_le earlier).not_ge])
  exact fun j _ => ⟨(fits j).1, (fits j).2.trans (weight_unit _ _ _ _).2⟩

/-- The two bounds that the market maker maintains at each close. -/
structure Cleared (h : ℕ → ℕ) (K : ℕ) (P : Prices) (T : Trader Claim ℚ) (n : ℕ) : Prop where
  ready : (start P T (n + 1)).ready
  low : -512 ≤ exposure h K T n

/-- Subtract a fractional test from the original weights. The remaining
test costs at most twelve, so removing it lowers the book by at most twelve. -/
theorem Cleared.debit (closed : Cleared h K P T n) (ok : Funded P T)
    {p : Claim → ℚ} (fits : ∀ j, 0 ≤ p j ∧ p j ≤ weight h K n j) :
    -524 ≤ value p (holdings T n) := by
  have bound := credit (h := h) (K := K) ok (le_refl n) (p := weight h K n - p)
    (fun j => ⟨sub_nonneg.mpr (fits j).2, sub_le_self _ (fits j).1⟩)
  rw [value_sub_left] at bound
  have low := closed.low
  unfold exposure at low
  linarith only [closed.ready.2.2, low, bound]

/-- If only the order at i obeys the listing, later weights on
its support are still a discounted fractional test at i. -/
theorem discount_order (h : ℕ → ℕ) (K : ℕ) (lt : i < n) (order : Portfolio Claim ℚ)
    (listed : ∀ j, h i < j → order (some j) = 0) :
    ∃ p : Claim → ℚ, (∀ j, 0 ≤ p j ∧ p j ≤ weight h K i j) ∧
      value (weight h K n) order = scale (K + 1) * value p order := by
  let p : Claim → ℚ := fun j => j.elim 0 fun t =>
    if t ≤ h i then weight h K n (some t) / scale (K + 1) else 0
  have pos := scale_pos (K + 1)
  have fits : ∀ j, 0 ≤ p j ∧ p j ≤ weight h K i j := by
    rintro (_ | j)
    · exact ⟨le_rfl, le_rfl⟩
    by_cases le : j ≤ h i
    · simp only [p, Option.elim, ite_eq_left le]
      exact ⟨div_nonneg (weight_unit _ _ _ _).1 pos.le,
        (div_le_iff₀' pos).mpr (discount lt le)⟩
    simp only [p, Option.elim, ite_eq_right le]
    exact ⟨le_rfl, (weight_unit _ _ _ _).1⟩
  have eq : value (weight h K n) order = scale (K + 1) * value p order := by
    rw [← value_smul_left]
    apply value_congr
    rintro (_ | j) mem
    · simp [weight, p]
    have le := le_of_not_gt fun late => Finsupp.mem_support_iff.mp mem (listed j late)
    simp [p, le, mul_div_cancel₀ _ pos.ne']
  exact ⟨p, fits, eq⟩

/-- Control an entire earlier order by comparing the book before and
after it. One full discount applies on its complete unresolved support. -/
theorem earlier_order (listed : Listed h T) (ok : Funded P T)
    (closed : ∀ d < n, Cleared h K P T d) (lt : i < n) :
    -(536 * scale (K + 1)) ≤ value (weight h K n) (T i) := by
  obtain ⟨p, fits, eq⟩ := discount_order h K lt (T i) (listed i)
  have pos := scale_pos (K + 1)
  have before : value p (∑ d ∈ range i, T d) ≤ 12 := by
    cases i with
    | zero => norm_num
    | succ d =>
      have bound := credit ok (Nat.le_succ d) fits
      change value p (holdings T d) ≤ 12
      linarith only [bound, (closed d (Nat.lt_of_succ_lt lt)).ready.2.2]
  have after := (closed i lt).debit ok fits
  rw [holdings, sum_range_succ, value_add] at after
  have charge : -536 ≤ value p (T i) := by linarith only [before, after]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left charge pos.le]

theorem cleared_order (listed : Listed h T) (past : h i < n) (K : ℕ) :
    value (weight h K n) (T i) = 0 := by
  have eq : value (weight h K n) (T i) = value 0 (T i) := by
    apply value_congr
    rintro (_ | j) mem
    · rfl
    have le : j ≤ h i := le_of_not_gt fun late =>
      Finsupp.mem_support_iff.mp mem (listed i j late)
    simp [weight, (le.trans_lt past).not_ge]
  simpa [value, Finsupp.sum] using eq

/-- Sum over the earlier dates reaching today's unresolved tail.
The distances to those dates play no role. -/
theorem opening (bound : Bounded h K) (listed : Listed h T) (ok : Funded P T)
    (closed : ∀ d < n, Cleared h K P T d) : -66 ≤ carry h K T n := by
  rw [carry, value_finset_sum]
  have rest : ∀ i ∈ range n, i ∉ prior h n n → value (weight h K n) (T i) = 0 := by
    intro i hi miss
    exact cleared_order listed (lt_of_not_ge fun hle => miss (mem_filter.mpr ⟨hi, hle⟩)) K
  rw [← sum_subset (filter_subset _ _) rest]
  refine le_trans ?_ (sum_le_sum (s := prior h n n) (fun i hi =>
    earlier_order listed ok closed (mem_range.mp (mem_filter.mp hi).1)))
  rw [sum_const, nsmul_eq_mul]
  have card : ((prior h n n).card : ℚ) ≤ K := by exact_mod_cast bound n
  linarith only [mul_le_mul_of_nonneg_right card (scale_pos (K + 1)).le, small K]

/-- The minimum weight is strictly positive and depends only on overlap. -/
def ceiling (K : ℕ) := 9 + 524 / scale ((K + 1) * K)

theorem Cleared.upper (closed : Cleared h K P T n) (bound : Bounded h K) (ok : Funded P T)
    (w : State) (hw : w ∈ stream.atDay n) : worldProfit P payout T w n ≤ ceiling K := by
  have pos := scale_pos ((K + 1) * K)
  cases w with
  | none =>
    have high : worldProfit P payout T none n ≤ 9 := closed.ready.2.1
    exact high.trans (le_add_of_nonneg_right (by positivity))
  | some w =>
    let p := scale ((K + 1) * K) • (payout all - payout (some w))
    have past : ∀ j < n, w j = true := Spread.some_mem.mp hw
    have fits : ∀ j, 0 ≤ p j ∧ p j ≤ weight h K n j := by
      rintro (_ | j)
      · simp [p, payout, Spread.pay, all, weight]
      cases eq : w j with
      | true =>
        simpa [p, payout, Spread.pay, all, bitPayoff, eq] using (weight_unit h K n (some j)).1
      | false =>
        have late : n ≤ j := le_of_not_gt fun lt => Bool.noConfusion ((past j lt).symm.trans eq)
        simpa [p, payout, Spread.pay, all, bitPayoff, eq] using
          And.intro pos.le (weight_low bound late)
    have paid := closed.debit ok fits
    unfold p at paid
    rw [value_smul_left, value_sub_left] at paid
    have high : worldProfit P payout T all n ≤ 9 := closed.ready.2.2
    rw [ceiling, ← sub_le_iff_le_add', le_div_iff₀ pos]
    rw [Worldless.profit] at high ⊢
    linarith only [paid, mul_le_mul_of_nonneg_left high pos.le]

variable {a b : ℚ}

/-- The common shift uses the weight of today's copy. Each reader's
observed price then depends on just its own parameter. -/
def row (h : ℕ → ℕ) (K n : ℕ) (a b : ℚ) : Claim → ℚ :=
  (1 / 2 + shift (level h K n n) a) • payout all - gap a b • weight h K n

theorem quote (h : ℕ → ℕ) (K n : ℕ) (a b : ℚ) (j : Claim) :
    row h K n a b j = 1 / 2 + shift (level h K n n) a - gap a b * weight h K n j := by
  simp [row, top]

theorem reference (h : ℕ → ℕ) (K n : ℕ) (a b : ℚ) :
    row h K n a b none = 1 / 2 + shift (level h K n n) a := by
  simp [quote, weight]

theorem current (h : ℕ → ℕ) (K n : ℕ) (a b : ℚ) :
    row h K n a b (some n) = 1 / 2 - shift (level h K n n) b := by
  simp [quote, weight, shift, gap]
  ring

theorem row_unit (h : ℕ → ℕ) (K n : ℕ) (ha : Box a) (hb : Box b) (j : Claim) :
    0 ≤ row h K n a b j ∧ row h K n a b j ≤ 1 := by
  rw [quote]
  obtain ⟨nn, le, cap⟩ := Horizon.sizes (level h K n n) ha hb
  obtain ⟨lo, hi⟩ := weight_unit h K n j
  constructor <;> linarith only [nn, le, cap, mul_nonneg (nn.trans le) lo,
    mul_le_of_le_one_right (nn.trans le) hi]

theorem entry (ok : Funded P T) (prices : P n = row h K n a b)
    (ha : Box a) (hb : Box b) (low : -66 ≤ carry h K T n) :
    Horizon.Entry (level h K n n) (start P T n) (start P T (n + 1)) a b (exposure h K T n) := by
  refine ⟨ok.start_ok _, ?_, ?_⟩
  · have bound := credit (h := h) (K := K) ok (le_refl n) (p := weight h K n)
      (fun j => ⟨(weight_unit h K n j).1, le_rfl⟩)
    unfold exposure
    linarith only [bound]
  have zero : value (payout none) (T n) = 0 := by simp [value, payout, Spread.pay]
  obtain ⟨nn, le, _⟩ := Horizon.sizes (level h K n n) ha hb
  rw [exposure_eq]
  simp only [Balance.mean, start, sum_range_succ, dayProfit, profit_value, prices, row,
    value_sub_left, value_smul_left, zero]
  linarith only [mul_le_mul_of_nonneg_left low (nn.trans le)]

end Rati.LogicalInduction.Universal.Effective.Corner.Calendar
