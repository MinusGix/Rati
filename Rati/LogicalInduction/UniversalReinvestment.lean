/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Universal

/-!
# Exact finite wealth through reinvestment

Buy an independent unit-risk position every day, with no loss in its
overnight mark. Reinvest the entire account. The attainable worst-case
upper bound on cumulative wealth is exactly the bound on these products,
including the final payout in a plausible world.

This is an equality at a specified start and horizon, over any ordered
field. Full knowledge of the tested prices permits skipping overnight
losses. No trader implementation or bound on its running time is assumed.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {m n : ℕ} {K : R} {H Q : Trader Φ R}

/-- A normalized purchase. Its worst payoff including one unit of backing
cash is nonnegative. -/
def UnitRisk (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (i : ℕ) (q : Portfolio Φ R) : Prop :=
  ∀ w ∈ W.atDay i, -1 ≤ portfolioProfit P eval q w i

/-- The capital before trading on day `n` if each day the whole account
backs a new normalized position. -/
def capital (P : Market Φ R) (Q : Trader Φ R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (1 + tick P i (Q i))

/-- A finite product test starting on day `m`. Terminal wealth is
evaluated in each live world, not at the terminal quote. -/
def GrowthAt (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (m : ℕ) (K : R) : Prop :=
  ∀ n ≥ m, ∀ Q : Trader Φ R, (∀ i < m, Q i = 0) →
    (∀ i ≤ n, UnitRisk W eval P i (Q i)) → (∀ i < n, 0 ≤ tick P i (Q i)) →
    ∀ w ∈ W.atDay n, capital P Q n * (1 + portfolioProfit P eval (Q n) w n) ≤ 1 + K

section Account
omit [LinearOrder R] [IsStrictOrderedRing R]

@[simp] theorem capital_zero (P : Market Φ R) (Q : Trader Φ R) :
    capital P Q 0 = 1 := by simp [capital]

theorem capital_succ (P : Market Φ R) (Q : Trader Φ R) (i : ℕ) :
    capital P Q (i+1) = capital P Q i * (1 + tick P i (Q i)) :=
  Finset.prod_range_succ ..

/-- Finance each trade by selling yesterday's position. -/
noncomputable def reinvest (P : Market Φ R) (Q : Trader Φ R) : Trader Φ R :=
  rebalance fun i => capital P Q i • Q i

theorem reinvest_value (P : Market Φ R) (eval : World → Φ → R) (Q : Trader Φ R)
    (w : World) (n : ℕ) :
    1 + worldProfit P eval (reinvest P Q) w n =
      capital P Q n * (1 + portfolioProfit P eval (Q n) w n) := by
  let G : Trader Φ R := fun i => capital P Q i • Q i
  have eq (k : ℕ) : 1 + ∑ i ∈ Finset.range k, tick P i (G i) = capital P Q k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, capital_succ]
      change _ + tick P k (capital P Q k • Q k) = _
      rw [tick_smul, mul_add, mul_one]
  change 1 + worldProfit P eval (rebalance G) w n = _
  rw [accounting, ← add_assoc, eq]
  unfold G
  rw [portfolioProfit_smul, mul_add, mul_one]

end Account

theorem GrowthAt.of_wealth (bound : WealthAt W eval P m K) : GrowthAt W eval P m K := by
  intro n _ Q late risk up w hw
  rw [← reinvest_value]
  apply add_le_add_right
  refine bound (reinvest P Q) (rebalance_quiet (H := fun i => capital P Q i • Q i)
    (fun i hi => by simp [late i hi])) n ?_ w hw
  intro i hi v hv
  rw [neg_le_iff_add_nonneg', reinvest_value]
  apply mul_nonneg _ (neg_le_iff_add_nonneg'.mp (risk i hi v hv))
  exact Finset.prod_nonneg fun j hj =>
    add_nonneg zero_le_one (up _ ((Finset.mem_range.mp hj).trans_le hi))

/-- An account that ignores losing nights. This only increases the amount
of backing available to an arbitrary tested schedule. -/
private def backing (P : Market Φ R) (H : Trader Φ R) (i : ℕ) : R :=
  1 + ∑ j ∈ Finset.range i, max 0 (tick P j (H j))

private theorem backing_pos (P : Market Φ R) (H : Trader Φ R) (i : ℕ) : 0 < backing P H i :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => le_max_left ..)

private theorem backing_le (P : Market Φ R) (H : Trader Φ R) (i : ℕ) :
    1 + ∑ j ∈ Finset.range i, tick P j (H j) ≤ backing P H i :=
  add_le_add_right (Finset.sum_le_sum fun _ _ => le_max_right ..) _

private noncomputable def normalize (P : Market Φ R) (H : Trader Φ R) (n : ℕ) :
    Trader Φ R := fun i =>
  if i = n ∨ 0 ≤ tick P i (H i) then (backing P H i)⁻¹ • H i else 0

private theorem norm_capital (P : Market Φ R) (H : Trader Φ R) {i : ℕ} (hi : i ≤ n) :
    capital P (normalize P H n) i = backing P H i := by
  induction i with
  | zero => simp [backing]
  | succ i ih =>
    have lt : i < n := hi
    rw [capital_succ, ih lt.le]
    have eq : backing P H (i+1) = backing P H i + max 0 (tick P i (H i)) := by
      simp [backing, Finset.sum_range_succ, add_assoc]
    rw [eq, normalize]
    split
    · next h =>
      rw [max_eq_right (h.resolve_left lt.ne), tick_smul, mul_add, mul_one,
        mul_inv_cancel_left₀ (backing_pos P H i).ne']
    · next h =>
      rw [max_eq_left (le_of_not_ge fun t => h (.inr t)), tick_zero, add_zero, mul_one, add_zero]

/-- No general strategy does better at unit risk than some sequence of
daily normalized purchases with reinvestment. -/
theorem GrowthAt.wealth (test : GrowthAt W eval P m K) (nn : 0 ≤ K) :
    WealthAt W eval P m K := by
  intro T late n risk w hw
  rcases lt_or_ge n m with early | hn
  · rwa [quiet late early]
  let H := holdings T
  let Q := normalize P H n
  have eq : rebalance H = T := rebalance_holdings T
  rw [← eq] at risk ⊢
  have quietQ (i) (hi : i < m) : Q i = 0 := by
    have z : H i = 0 := holdings_quiet late i hi
    simp [Q, normalize, z]
  have one (i) (hi : i ≤ n) : UnitRisk W eval P i (Q i) := by
    intro v hv
    unfold Q normalize
    split
    · rw [portfolioProfit_smul, inv_mul_eq_div, le_div_iff₀ (backing_pos P H i)]
      have h := risk i hi v hv
      rw [accounting] at h
      linarith [backing_le P H i]
    · simp
  have up (i) (hi : i < n) : 0 ≤ tick P i (Q i) := by
    unfold Q normalize
    split
    · next h =>
      rw [tick_smul]
      exact mul_nonneg (inv_nonneg.mpr (backing_pos P H i).le) (h.resolve_left hi.ne)
    · simp
  have bound := test n hn Q quietQ one up w hw
  have finalQ : Q n = (backing P H n)⁻¹ • H n :=
    ite_eq_left (.inl rfl)
  rw [finalQ, portfolioProfit_smul, show capital P Q n = backing P H n from
    norm_capital P H le_rfl, mul_add, mul_one, mul_inv_cancel_left₀ (backing_pos P H n).ne']
    at bound
  rw [accounting]
  linarith [backing_le P H n]

theorem wealth_iff_growth (nn : 0 ≤ K) :
    WealthAt W eval P m K ↔ GrowthAt W eval P m K :=
  ⟨GrowthAt.of_wealth, fun test => test.wealth nn⟩

/-- A product test by itself characterizes safety, with the additional
one-day obstruction for unbounded payoffs. -/
theorem growth_iff [Archimedean R] :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
        ∃ m K, 0 ≤ K ∧ GrowthAt W eval P m K := by
  constructor
  · intro safe
    obtain ⟨m, B, pos, bound⟩ := tail_bound (allowed := fun _ => Set.univ)
      (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) (W := W) (eval := eval) (P := P)
      (fun T _ => safe T trivial)
    exact ⟨(unrestricted_iff.mp safe).1, m, B, zero_le_one.trans pos,
      GrowthAt.of_wealth (fun T => bound T (fun _ => trivial))⟩
  rintro ⟨cap, _, _, nn, test⟩
  exact (test.wealth nn).protects cap

end Rati.LogicalInduction.Universal
