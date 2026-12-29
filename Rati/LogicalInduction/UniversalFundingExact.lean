/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFunding

/-!
# Exact recovery of the capital certificate

A global upper bound on reinvested wealth forces the terminal payoff
inequality at the balance obtained from the largest admissible overnight
fractions. No assumption of attainment by the worst trade is needed.
If greatest fractions exist, this recovers an exact linear certificate
on the given price path in the original field.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}

private def replaceAt (H : Trader Φ R) (n : ℕ) (q : Portfolio Φ R) : Trader Φ R :=
  fun i => if i = n then q else H i

section
omit [LinearOrder R] [IsStrictOrderedRing R]

private theorem replace_capital (P : Market Φ R) (H : Trader Φ R) (q : Portfolio Φ R)
    (n : ℕ) : capital P (replaceAt H n q) n = capital P H n := by
  unfold capital
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [replaceAt, ite_eq_right (Finset.mem_range.mp hi).ne]

end

/-- Test every reinvestment sequence through night `n-1` and a terminal
factor `a`. Peel off each night using the greatest fraction property. -/
theorem Rates.bound (best : Rates W eval P r) (ok : Admissible W eval P)
    (live : (W.atDay n).Nonempty) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cap : ∀ H : Trader Φ R, (∀ i < n, UnitRisk W eval P i (H i)) →
      (∀ i < n, 0 ≤ tick P i (H i)) → capital P H n * a ≤ b) :
    a ≤ b * balance r n := by
  induction n generalizing a with
  | zero => simpa using cap 0 (by simp) (by simp)
  | succ n ih =>
    have here := live.mono (W.anti (Nat.le_succ _))
    rw [balance_succ, ← mul_assoc]
    apply (best n).bound (ok n) here ha (mul_nonneg hb (best.nonneg n))
    intro q risk up
    apply ih here (mul_nonneg ha (add_nonneg zero_le_one up))
    intro H unit grows
    have valid (i) (hi : i < n + 1) : UnitRisk W eval P i (replaceAt H n q i) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | lt
      · subst i; simpa [replaceAt] using risk
      simpa [replaceAt, lt.ne] using unit i lt
    have rise (i) (hi : i < n + 1) : 0 ≤ tick P i (replaceAt H n q i) := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | lt
      · subst i; simpa [replaceAt] using up
      simpa [replaceAt, lt.ne] using grows i lt
    have lim := cap _ valid rise
    rw [capital_succ, replace_capital, show replaceAt H n q n = q by simp [replaceAt]] at lim
    rwa [mul_comm a, ← mul_assoc]

/-- Gross wealth on one specified date. Risk is checked through the
entire history up to and including that date. -/
def GrossAt (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (n : ℕ) (G : R) : Prop :=
  ∀ T : Trader Φ R, (∀ i ≤ n, ∀ w ∈ W.atDay i, -1 ≤ worldProfit P eval T w i) →
    ∀ w ∈ W.atDay n, 1 + worldProfit P eval T w n ≤ G

theorem WealthAt.gross (cap : WealthAt W eval P 0 (G - 1)) (n : ℕ) :
    GrossAt W eval P n G := by
  intro T risk w hw
  rw [add_comm, ← le_sub_iff_add_le]
  exact cap T (by simp) n risk w hw

theorem Rates.center_at (best : Rates W eval P r) (ok : Admissible W eval P)
    (one : 1 ≤ G) (cap : GrossAt W eval P n G) :
    Centered (W.atDay n) eval (P n) (G * balance r n - 1) := by
  intro q risk w hw
  have settle : 0 ≤ 1 + portfolioProfit P eval q w n :=
    neg_le_iff_add_nonneg'.mp (risk w hw)
  rw [le_sub_iff_add_le, add_comm]
  apply best.bound ok ⟨w, hw⟩ settle (zero_le_one.trans one)
  intro H unit up
  have valid (i) (hi : i ≤ n) : UnitRisk W eval P i (replaceAt H n q i) := by
    rcases hi.eq_or_lt with eq | lt
    · subst i; simpa [replaceAt, UnitRisk, profit_value] using risk
    simpa [replaceAt, lt.ne] using unit i lt
  have rise (i) (hi : i < n) : 0 ≤ tick P i (replaceAt H n q i) := by
    simpa [replaceAt, hi.ne] using up i hi
  have lim := cap (reinvest P (replaceAt H n q)) (by
    intro i hi v hv
    rw [neg_le_iff_add_nonneg', reinvest_value]
    apply mul_nonneg _ (neg_le_iff_add_nonneg'.mp (valid i hi v hv))
    exact Finset.prod_nonneg fun j hj => add_nonneg zero_le_one
      (rise _ ((Finset.mem_range.mp hj).trans_le hi))) w hw
  rwa [reinvest_value, replace_capital, show replaceAt H n q n = q by simp [replaceAt]] at lim

/-- The same sequence of discounts works regardless of which capital
guarantee is invoked in retrospect. -/
theorem Rates.center (best : Rates W eval P r) (ok : Admissible W eval P)
    (one : 1 ≤ G) (cap : WealthAt W eval P 0 (G - 1)) (n : ℕ) :
    Centered (W.atDay n) eval (P n) (G * balance r n - 1) :=
  best.center_at ok one (cap.gross n)

theorem Rates.funded (best : Rates W eval P r) (ok : Admissible W eval P)
    (one : 1 ≤ G) (cap : WealthAt W eval P 0 (G - 1)) :
    Funded W eval P (balance r) (1 / G) := by
  refine ⟨best.nonneg, fun _ _ _ h => best.carry h, fun i q b low w hw => ?_⟩
  have paid := centered_floor_iff.mp (best.center ok one cap i) q b low w hw
  rw [sub_add_cancel, mul_assoc] at paid
  rwa [one_div, inv_mul_eq_div, div_le_iff₀' (zero_lt_one.trans_le one)]

/-- Exact criterion for a fixed gross budget from the first day. -/
theorem Rates.wealth_iff (best : Rates W eval P r) (ok : Admissible W eval P)
    (one : 1 ≤ G) :
    WealthAt W eval P 0 (G - 1) ↔ Funded W eval P (balance r) (1 / G) := by
  refine ⟨best.funded ok one, fun cert => ?_⟩
  have pos := zero_lt_one.trans_le one
  simpa only [balance_zero, one_div, inv_inv] using cert.wealth
    (one_div_pos.mpr pos) (by rw [balance_zero]; exact (div_le_one pos).mpr one)

/-- A certificate using adjacent quotes suffices over any price field.
Existence of the best rates for the converse follows from completeness. -/
theorem wealth_iff_funded (lub : HasSuprema R) (live : ∀ n, (W.atDay n).Nonempty)
    (one : 1 ≤ G) :
    WealthAt W eval P 0 (G - 1) ↔
      ∃ u, u 0 = 1 ∧ Funded W eval P u (1 / G) := by
  have pos := zero_lt_one.trans_le one
  constructor
  · intro cap
    have ok : Admissible W eval P := by
      intro i
      exact (one_day_of_wealth cap (Nat.zero_le i)).respects (sub_nonneg.mpr one)
        (Within.refl _ _ _ (one_div_nonneg.mpr (by linarith)))
    obtain ⟨r, best⟩ := ok.rates live lub
    exact ⟨_, balance_zero r, best.funded ok one cap⟩
  rintro ⟨u, first, cert⟩
  simpa only [first, one_div, inv_inv] using cert.wealth
    (one_div_pos.mpr pos) (by rw [first]; exact (div_le_one pos).mpr one)

end Rati.LogicalInduction.Universal
