/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingExact
import Rati.LogicalInduction.UniversalInterval

/-!
# A one-claim market with an exact gross budget of four

For each parameter r between one half and two thirds, the initial
interval runs from -1 to 1/(1-r). On day one it shrinks to the interval
from -1 to 4r-1 and stays there. Evidence takes the union over a
nonempty family of parameters. The quote drops from one to zero.

A possible terminal world selects one parameter r. The initial risk
bound for this same parameter leaves at most 1/r in cash, and the
gross terminal payout per unit of cash is at most 4r. This argument
never needs a largest parameter or even its supremum in the field.
-/

namespace Rati.LogicalInduction.Universal.FundingGap

open Rati.LogicalInduction.Universal.Interval

/-- A normalized family of parameters, with no closure assumption. -/
structure Family (R : Type*) [Field R] [LinearOrder R] where
  points : Set R
  live : points.Nonempty
  lower : ∀ r ∈ points, 1 / 2 ≤ r
  upper : ∀ r ∈ points, r ≤ 2 / 3

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (A : Family R) {r w : R} {n : ℕ}

def prices (R : Type*) [Field R] : Market Unit R :=
  fun i => payoff (if i = 0 then 1 else 0)

namespace Family

theorem below_one (hr : r ∈ A.points) : 0 < 1 - r := by linarith [A.upper r hr]

theorem first_bounds (hr : r ∈ A.points) : 2 ≤ 1 / (1 - r) ∧ 1 / (1 - r) ≤ 3 := by
  rw [le_div_iff₀ (A.below_one hr), div_le_iff₀ (A.below_one hr)]
  constructor <;> linarith [A.lower r hr, A.upper r hr]

theorem later_bounds (hr : r ∈ A.points) : 1 ≤ 4 * r - 1 ∧ 4 * r - 1 ≤ 2 := by
  constructor <;> linarith [A.lower r hr, A.upper r hr]

def stream : WorldStream R where
  atDay i := {z | -1 ≤ z ∧ ∃ t ∈ A.points, z ≤ if i = 0 then 1 / (1 - t) else 4 * t - 1}
  anti := by
    apply antitone_nat_of_succ_le
    rintro i z ⟨lo, t, ht, hi⟩
    refine ⟨lo, t, ht, ?_⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hi
    split
    · exact hi.trans ((A.later_bounds ht).2.trans (A.first_bounds ht).1)
    exact hi

theorem initial (hw : w ∈ A.stream.atDay 0) :
    -1 ≤ w ∧ ∃ r ∈ A.points, w ≤ 1 / (1 - r) := hw

theorem later (hw : w ∈ A.stream.atDay (n + 1)) :
    -1 ≤ w ∧ ∃ r ∈ A.points, w ≤ 4 * r - 1 := hw

theorem common (n : ℕ) (lo : -1 ≤ w) (hi : w ≤ 1) : w ∈ A.stream.atDay n := by
  obtain ⟨t, ht⟩ := A.live
  refine ⟨lo, t, ht, ?_⟩
  split
  · exact hi.trans (le_trans (by norm_num) (A.first_bounds ht).1)
  exact hi.trans (A.later_bounds ht).1

theorem nonempty (n : ℕ) : (A.stream.atDay n).Nonempty :=
  ⟨0, A.common n (by norm_num) zero_le_one⟩

theorem bounded (hw : w ∈ A.stream.atDay n) : |w| ≤ 3 := by
  obtain ⟨lo, t, ht, hi⟩ := A.initial (A.stream.anti (Nat.zero_le _) hw)
  exact abs_le.mpr ⟨by linarith, hi.trans (A.first_bounds ht).2⟩

theorem admissible : Admissible A.stream payoff (prices R) := by
  intro i q b low _
  exact low _ (A.common i (w := if i = 0 then 1 else 0) (by split <;> norm_num)
    (by split <;> norm_num))

theorem first_end (hr : r ∈ A.points) : 1 / (1 - r) ∈ A.stream.atDay 0 :=
  ⟨le_trans (by norm_num) (A.first_bounds hr).1, r, hr, le_rfl⟩

theorem later_end (hr : r ∈ A.points) : 4 * r - 1 ∈ A.stream.atDay (n + 1) :=
  ⟨le_trans (by norm_num) (A.later_bounds hr).1, r, hr, le_rfl⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem account (T : Trader Unit R) (w : R) (n : ℕ) :
    worldProfit (prices R) payoff T w n =
      (∑ i ∈ Finset.range (n + 1), T i ()) * w - T 0 () := by
  simp [worldProfit, dayProfit, profit_value, scalar_value, prices, payoff,
    Finset.sum_sub_distrib, Finset.sum_mul]

/-- Uniform over all horizons and schedules, including immediate settlement. -/
theorem wealth : WealthAt A.stream payoff (prices R) 0 (4 - 1) := by
  intro T _ n risk w hw
  have first (z) (hz : z ∈ A.stream.atDay 0) : -1 ≤ T 0 () * (z - 1) := by
    simpa [account, mul_sub] using risk 0 (Nat.zero_le n) z hz
  cases n with
  | zero =>
    obtain ⟨t, ht⟩ := A.live
    have two : (2 : R) ∈ A.stream.atDay 0 :=
      ⟨by norm_num, t, ht, (A.first_bounds ht).1⟩
    have q : |T 0 ()| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [first 2 two, first (-1) (A.common 0 le_rfl (by norm_num))]
    have dist : |w - 1| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(A.initial hw).1, (abs_le.mp (A.bounded hw)).2]
    have le := mul_le_mul q dist (abs_nonneg _) zero_le_one
    rw [← abs_mul] at le
    simp [account]
    linarith [(abs_le.mp le).2]
  | succ n =>
    let shares := ∑ i ∈ Finset.range (n + 1 + 1), T i ()
    have final (z) (hz : z ∈ A.stream.atDay (n + 1)) : -1 ≤ shares * z - T 0 () := by
      simpa only [account] using risk (n + 1) le_rfl z hz
    have size : |shares| ≤ 1 - T 0 () := by
      rw [abs_le]
      constructor <;> linarith [final (-1) (A.common _ le_rfl (by norm_num)),
        final 1 (A.common _ (by norm_num) le_rfl)]
    obtain ⟨lo, r, hr, hi⟩ := A.later hw
    have width : |w| ≤ 4 * r - 1 :=
      abs_le.mpr ⟨by linarith [(A.later_bounds hr).1], hi⟩
    have paid := first _ (A.first_end hr)
    have ratio : 1 / (1 - r) - 1 = r / (1 - r) := by
      have pos := A.below_one hr
      field_simp
      ring
    rw [ratio, ← mul_div_assoc, le_div_iff₀ (A.below_one hr)] at paid
    have le := mul_le_mul size width (abs_nonneg _) ((abs_nonneg _).trans size)
    rw [← abs_mul] at le
    rw [account]
    change shares * w - T 0 () ≤ _
    linarith only [paid, (abs_le.mp le).2]

end Family

end Rati.LogicalInduction.Universal.FundingGap
