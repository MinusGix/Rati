/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixed

/-!
# Accounting on the two types of trading date

The total of the firms' two mean balances decreases on a date with
two fine observations. On the other dates, where we can hold one
price fixed, use a summable allowance for approximate clearing.
Both permanent marks of each firm stay between minus three and eleven.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Calendar Existence Adaptive Reader Finset

variable {g h : ℕ → ℕ} {K n i : ℕ} {P Q : Prices} {l r : Team h} {T : Trader Claim ℚ}

def eps (i : ℕ) := (1 / 2 : ℚ) ^ (i + 1)

theorem eps_pos (i : ℕ) : 0 < eps i := by
  unfold eps
  positivity

theorem eps_le (i : ℕ) : eps i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem eps_total (n : ℕ) : ∑ i ∈ range n, eps i ≤ 1 := by
  have eq : ∑ i ∈ range n, eps i = 1 - (1 / 2 : ℚ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, eps, pow_succ]; ring
  rw [eq]
  exact sub_le_self _ (by positivity)

def Maxed (P : Prices) (T : Trader Claim ℚ) (n : ℕ) : Prop :=
  (start P T n).bottom ≤ 11 ∧ (start P T n).top ≤ 11

/-- On a date where both readers can change their order discontinuously,
g agrees with the actual trade calendar h. -/
def ClearedDay (g : ℕ → ℕ) (K : ℕ) (l r : Team h) (P : Prices) (i : ℕ) : Prop :=
  (g i = h i ∧ mean l r P (i + 1) ≤ mean l r P i ∧
    -2048 ≤ exposure g K (book false l P) i ∧ -2048 ≤ exposure g K (book true r P) i) ∨
    ∃ pin, Checks l r P i pin (eps i)

def Prefix (g : ℕ → ℕ) (K : ℕ) (l r : Team h) (P : Prices) (n : ℕ) : Prop :=
  ∀ i < n, ClearedDay g K l r P i

theorem Prefix.restrict (pre : Prefix g K l r P n) (le : i ≤ n) : Prefix g K l r P i :=
  fun j lt => pre j (lt.trans_le le)

theorem raised (prices : UnitPrices P) (s : Bool) (m : Team h) : Funded P (book s m P) :=
  (Calendar.Menu.desk s m).funded P prices

theorem mean_low (prices : UnitPrices P) (l r : Team h) (n : ℕ) : -6 ≤ mean l r P n := by
  have x := (raised prices false l).start_ok n
  have y := (raised prices true r).start_ok n
  unfold mean Balance.mean
  linarith only [x.1, x.2, y.1, y.2]

theorem ClearedDay.step (day : ClearedDay g K l r P i) :
    mean l r P (i + 1) - mean l r P i ≤ eps i := by
  rcases day with main | ⟨pin, test⟩
  · linarith only [main.2.1, eps_pos i]
  have baseline := test 0 (fun _ => ⟨le_rfl, zero_le_one⟩)
  simpa [value, Finsupp.sum] using baseline

theorem telescope (l r : Team h) (P : Prices) (n : ℕ) :
    ∑ i ∈ range n, (mean l r P (i + 1) - mean l r P i) = mean l r P n := by
  rw [sum_range_sub]
  simp [mean, Balance.mean, start]

theorem Prefix.budget (pre : Prefix g K l r P n) : mean l r P n ≤ 1 := by
  rw [← telescope]
  exact (sum_le_sum fun i hi => (pre i (mem_range.mp hi)).step).trans (eps_total n)

theorem limits (prices : UnitPrices P) (budget : mean l r P n ≤ 1) :
    Maxed P (book false l P) n ∧ Maxed P (book true r P) n := by
  have x := (raised prices false l).start_ok n
  have y := (raised prices true r).start_ok n
  unfold mean Balance.mean at budget
  unfold Maxed
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [budget, x.1, x.2, y.1, y.2]

theorem Prefix.maxed (pre : Prefix g K l r P n) (prices : UnitPrices P) :
    Maxed P (book false l P) n ∧ Maxed P (book true r P) n :=
  limits prices pre.budget

theorem price_change (ok : Funded P T) (before : Maxed P T n) (after : Maxed P T (n + 1)) :
    -28 ≤ value (payout all) (T n) := by
  have flat : value (payout none) (T n) = 0 := by simp [value, payout, Spread.pay]
  have eq : (start P T (n + 1)).top - (start P T (n + 1)).bottom =
      (start P T n).top - (start P T n).bottom + value (payout all) (T n) := by
    simp only [start, sum_range_succ, dayProfit, profit_value, flat]
    ring
  linarith only [eq, (ok.start_ok (n + 1)).2, (ok.start_ok n).1, after.1, before.2]

theorem Prefix.change (pre : Prefix g K l r P (n + 1)) (prices : UnitPrices P) :
    -56 ≤ value (payout all) (total l r P n) := by
  obtain ⟨oldL, oldR⟩ := (pre.restrict (Nat.le_succ n)).maxed prices
  obtain ⟨newL, newR⟩ := pre.maxed prices
  rw [total, value_add]
  linarith only [price_change (raised prices false l) oldL newL,
    price_change (raised prices true r) oldR newR]

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed
