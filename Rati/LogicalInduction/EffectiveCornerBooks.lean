/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerLedger
import Rati.LogicalInduction.EffectiveSpread
import Rati.LogicalInduction.UniversalAffine

/-!
# Books with one new claim each day

The common claim can trade from the start. Each copy can trade once
listed, and remains tradable forever. Any past claim is now equivalent
to the common claim, so earlier positions have only two possible marks.
A reader may use unlisted quotes in expressions.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open OpenFrontier Existence Finset

abbrev Claim := Option ℕ
abbrev State := Option (ℕ → Bool)
abbrev Prices := Market Claim ℚ

def stream := Spread.worlds bits
def payout := Spread.pay bitPayoff
def all : State := some (fun _ => true)
def fails (n : ℕ) : State := some (fun i => decide (i ≠ n))

theorem none_live (n : ℕ) : none ∈ stream.atDay n := Spread.bottom_mem _ _

theorem all_live (n : ℕ) : all ∈ stream.atDay n :=
  Spread.some_mem.mpr (fun _ _ => rfl)

theorem fails_live (n : ℕ) : fails n ∈ stream.atDay n :=
  Spread.some_mem.mpr (fun _ lt => decide_eq_true lt.ne)

theorem binary (w : State) (_ : w ∈ stream.atDay 0) (j : Claim) :
    payout w j = 0 ∨ payout w j = 1 := by
  cases w <;> cases j <;> simp [payout, Spread.pay, bitPayoff]

theorem unit (w : State) (hw : w ∈ stream.atDay 0) (j : Claim) :
    0 ≤ payout w j ∧ payout w j ≤ 1 := by
  rcases binary w hw j with h | h <;> rw [h] <;> norm_num

noncomputable def projection := FiniteProjectionStream.ofBoolean binary

theorem top (j : Claim) : payout all j = 1 := by
  cases j <;> simp [payout, all, Spread.pay, bitPayoff]

theorem failed (n : ℕ) : payout (fails n) = payout all - Pi.single (some n) 1 := by
  funext j
  by_cases same : j = some n
  · simp [same, fails, payout, Spread.pay, bitPayoff, all]
  rw [Pi.sub_apply, Pi.single_eq_of_ne same, sub_zero, top]
  cases j <;> simp_all [payout, fails, Spread.pay, bitPayoff]

/-- A proposed price row. Unlisted quotes are set to the common quote. -/
def row (n : ℕ) (a b : ℚ) (j : Claim) : ℚ :=
  if j = some n then 1/2 - b else 1/2 + a

theorem row_unit (n : ℕ) {a b : ℚ} (ha : Box a) (hb : Box b) (j : Claim) :
    0 ≤ row n a b j ∧ row n a b j ≤ 1 := by
  unfold row
  split <;> constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

theorem row_eq (n : ℕ) (a b : ℚ) :
    row n a b = (1/2 + a) • payout all - Pi.single (some n) (a + b) := by
  funext j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, top, mul_one]
  by_cases same : j = some n
  · simp [same, row]
    ring
  rw [Pi.single_eq_of_ne same, sub_zero, row, ite_eq_right same]

/-- No position in a copy can be opened before it is listed. -/
def Listed (T : Trader Claim ℚ) : Prop :=
  ∀ n j, n < j → T n (some j) = 0

variable {P Q : Prices} {T U : Trader Claim ℚ} {n : ℕ} {a b : ℚ}

theorem mark (listed : Listed T) :
    worldProfit P payout T (fails n) n = worldProfit P payout T all n - T n (some n) := by
  have day (i : ℕ) :
      dayProfit P payout T (fails n) i = dayProfit P payout T all i - T i (some n) := by
    rw [dayProfit, dayProfit, profit_value, profit_value, failed, value_sub_left, value_single_left]
    ring
  simp only [worldProfit, day]
  rw [sum_sub_distrib, sum_range_succ (f := fun i => T i (some n)),
    sum_eq_zero (fun i hi => listed i n (mem_range.mp hi)), zero_add]

/-- At the close the book has exactly three kinds of marks. -/
theorem three_marks (listed : Listed T) (w : State) (hw : w ∈ stream.atDay n) :
    worldProfit P payout T w n = worldProfit P payout T none n ∨
    worldProfit P payout T w n = worldProfit P payout T all n ∨
    worldProfit P payout T w n = worldProfit P payout T (fails n) n := by
  cases w with
  | none => exact .inl rfl
  | some w =>
    have past : ∀ i < n, w i = true := Spread.some_mem.mp hw
    let z := if w n then all else fails n
    have agree (i) (le : i ≤ n) (j) (hj : j ∈ (T i).support) :
        payout (some w) j = payout z j := by
      cases j with
      | none => unfold z; split <;> rfl
      | some j =>
        have valid : j ≤ n := le_of_not_gt fun lt =>
          Finsupp.mem_support_iff.mp hj (listed i j (le.trans_lt lt))
        rcases valid.eq_or_lt with rfl | lt
        · cases h : w j <;> simp [z, h, payout, Spread.pay, all, fails, bitPayoff]
        have same := past j lt
        unfold z
        split <;> simp [payout, Spread.pay, all, fails, bitPayoff, same, lt.ne]
    have eq : worldProfit P payout T (some w) n = worldProfit P payout T z n := by
      apply sum_congr rfl
      intro i hi
      rw [dayProfit, dayProfit, profit_value, profit_value,
        value_congr (agree i (Nat.le_of_lt_succ (mem_range.mp hi)))]
    right
    unfold z at eq
    split at eq <;> tauto

/-- Two balances just before day `n`. -/
def start (P : Prices) (T : Trader Claim ℚ) (n : ℕ) : Balance :=
  ⟨∑ i ∈ range n, dayProfit P payout T none i,
    ∑ i ∈ range n, dayProfit P payout T all i⟩

theorem start_eq (P : Prices) (T : Trader Claim ℚ) (n : ℕ) :
    start P T (n + 1) = ⟨worldProfit P payout T none n, worldProfit P payout T all n⟩ := rfl

def Funded (P : Prices) (T : Trader Claim ℚ) : Prop :=
  ∀ n, ∀ w ∈ stream.atDay n, -3 ≤ worldProfit P payout T w n

theorem Funded.start_ok (ok : Funded P T) (n : ℕ) : (start P T n).funded := by
  cases n with
  | zero => norm_num [Balance.funded, start]
  | succ n => exact ⟨ok n _ (none_live n), ok n _ (all_live n)⟩

theorem entry (prices : P n = row n a b) (listed : Listed T) (ok : Funded P T) :
    Entry (start P T n) (start P T (n + 1)) a b (T n (some n)) := by
  refine ⟨ok.start_ok _, ?_, ?_⟩
  · rw [start_eq]
    simpa only [mark listed] using ok n _ (fails_live n)
  have zero : value (payout none) (T n) = 0 := by simp [value, payout, Spread.pay]
  simp only [start, sum_range_succ, dayProfit, profit_value, prices, row_eq, value_sub_left,
    value_single_left, value_smul_left, zero]
  ring

theorem upper (listed : Listed T) (ready : (start P T (n + 1)).ready)
    (bound : -241 ≤ T n (some n)) (w : State) (hw : w ∈ stream.atDay n) :
    worldProfit P payout T w n ≤ 250 := by
  have low : worldProfit P payout T none n ≤ 9 := ready.2.1
  have high : worldProfit P payout T all n ≤ 9 := ready.2.2
  rcases three_marks (P := P) listed w hw with one | two | three
  · linarith only [one, low]
  · linarith only [two, high]
  rw [three, mark listed]
  linarith only [bound, high]

end Rati.LogicalInduction.Universal.Effective.Corner
