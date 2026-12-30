/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingApproxRates

/-!
# Controlling the cost of approximate discounts through any horizon

Each approximate discount satisfies the exact financing inequality.
The approximation appears only in the recovered terminal guarantee,
where the cost is at most the product of the local factors. The same
discounts work for all horizons and all retrospectively tested budgets.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
  {r d : ℕ → R} {n : ℕ} {a b G H : R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem capital_update (P : Market Φ R) (T : Trader Φ R) (n : ℕ) (q : Portfolio Φ R) :
    capital P (Function.update T n q) n = capital P T n := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

/-- Remove one night at a time from the family of reinvestment tests. -/
theorem ApproxRates.bound (rates : ApproxRates W eval P d r) (ok : Admissible W eval P)
    (live : (W.atDay n).Nonempty) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cap : ∀ T : Trader Φ R, (∀ i < n, UnitRisk W eval P i (T i)) →
      (∀ i < n, 0 ≤ tick P i (T i)) → capital P T n * a ≤ b) :
    a ≤ b * balance d n * balance r n := by
  induction n generalizing a with
  | zero => simpa using cap 0 (by simp) (by simp)
  | succ n ih =>
    have here := live.mono (W.anti (Nat.le_succ _))
    have nn : 0 ≤ b * balance d n * balance r n :=
      mul_nonneg (mul_nonneg hb (zero_le_one.trans (rates.one_le n))) (rates.nonneg n)
    rw [balance_succ, balance_succ]
    refine le_trans ((rates n).bound (ok n) here ha nn ?_) (le_of_eq (by ring))
    intro q risk up
    apply ih here (mul_nonneg ha (add_nonneg zero_le_one up))
    intro T unit grows
    have valid (i) (hi : i < n + 1) : UnitRisk W eval P i (Function.update T n q i) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | lt
      · subst i
        rwa [Function.update_self]
      rw [Function.update_of_ne lt.ne]
      exact unit i lt
    have rise (i) (hi : i < n + 1) : 0 ≤ tick P i (Function.update T n q i) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | lt
      · subst i
        rwa [Function.update_self]
      rw [Function.update_of_ne lt.ne]
      exact grows i lt
    have lim := cap _ valid rise
    rw [capital_succ, capital_update, Function.update_self] at lim
    rwa [mul_comm a, ← mul_assoc]

/-- A budget at this date alone controls its depth after adjusting for
the balance and the approximation factors. -/
theorem ApproxRates.center_at (rates : ApproxRates W eval P d r) (ok : Admissible W eval P)
    (one : 1 ≤ G) (cap : GrossAt W eval P n G) :
    Centered (W.atDay n) eval (P n) (G * balance d n * balance r n - 1) := by
  intro q risk w hw
  have settle : 0 ≤ 1 + portfolioProfit P eval q w n :=
    neg_le_iff_add_nonneg'.mp (risk w hw)
  rw [le_sub_iff_add_le, add_comm]
  apply rates.bound ok ⟨w, hw⟩ settle (zero_le_one.trans one)
  intro T unit up
  have valid (i) (hi : i ≤ n) : UnitRisk W eval P i (Function.update T n q i) := by
    rcases hi.eq_or_lt with eq | lt
    · subst i
      rw [Function.update_self]
      exact risk
    rw [Function.update_of_ne lt.ne]
    exact unit i lt
  have lim := cap (reinvest P (Function.update T n q)) (by
    intro i hi v hv
    rw [neg_le_iff_add_nonneg', reinvest_value]
    apply mul_nonneg _ (neg_le_iff_add_nonneg'.mp (valid i hi v hv))
    refine Finset.prod_nonneg fun j hj => ?_
    have lt := (Finset.mem_range.mp hj).trans_le hi
    rw [Function.update_of_ne lt.ne]
    exact add_nonneg zero_le_one (up j lt)) w hw
  rwa [reinvest_value, capital_update, Function.update_self] at lim

/-- One-date recovery, with the permitted budget H specified externally. -/
theorem ApproxRates.pays_at (rates : ApproxRates W eval P d r) (ok : Admissible W eval P)
    (one : 1 ≤ G) (cap : GrossAt W eval P n G) (room : G * balance d n ≤ H) :
    PaysAt W eval P n (balance r n) (1 / H) := by
  have pos := zero_lt_one.trans_le
    ((one_le_mul_of_one_le_of_one_le one (rates.one_le n)).trans room)
  have center : Centered (W.atDay n) eval (P n) (H * balance r n - 1) :=
    fun q risk w hw => (rates.center_at ok one cap q risk w hw).trans
      (sub_le_sub (mul_le_mul_of_nonneg_right room (rates.nonneg n)) le_rfl)
  intro q b low w hw
  have paid := centered_floor_iff.mp center q b low w hw
  rw [sub_add_cancel, mul_assoc] at paid
  rwa [one_div, inv_mul_eq_div, div_le_iff₀' pos]

theorem ApproxRates.funded (rates : ApproxRates W eval P d r) (ok : Admissible W eval P)
    (one : 1 ≤ G) (cap : WealthAt W eval P 0 (G - 1)) (room : ∀ n, G * balance d n ≤ H) :
    Funded W eval P (balance r) (1 / H) :=
  ⟨rates.nonneg, fun _ _ _ low => rates.carry low,
    fun i => rates.pays_at ok one (cap.gross i) (room i)⟩

end Rati.LogicalInduction.Universal
