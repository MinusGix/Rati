/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDiscount

/-!
# A linear certificate for an entire trading history

Treat a quote with weight `u` as pricing each affine portfolio at `u`
times its original cost. If weighted costs never increase across a
night for portfolios with a certified floor, and at each possible
settlement cover a fixed fraction `a` of the true value above that
floor, the gross capital factor is at most `u 0 / a`. Such certificates
can be added, including certificates with `a = 0` for experts that
eventually fail.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}

/-- All expressions are linear in the pair (weight, weighted prices). -/
structure Funded (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (u : ℕ → R) (a : R) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  carry : ∀ i q b, (∀ w ∈ W.atDay i, b ≤ value (eval w) q) →
    u (i + 1) * (value (P (i + 1)) q - b) ≤ u i * (value (P i) q - b)
  settle : ∀ i q b, (∀ w ∈ W.atDay i, b ≤ value (eval w) q) →
    ∀ w ∈ W.atDay i, a * (value (eval w) q - b) ≤ u i * (value (P i) q - b)

theorem Funded.antitone (cert : Funded W eval P u a) : Antitone u :=
  antitone_nat_of_succ_le (fun i => by simpa using cert.carry i 0 (-1) (by simp))

theorem Funded.floor (cert : Funded W eval P u a) (live : (W.atDay i).Nonempty) :
    a ≤ u i := by
  obtain ⟨w, hw⟩ := live
  simpa using cert.settle i 0 (-1) (by simp) w hw

theorem Funded.scale (cert : Funded W eval P u a) (nn : 0 ≤ c) :
    Funded W eval P (fun i => c * u i) (c * a) := by
  refine ⟨fun i => mul_nonneg nn (cert.nonneg i), ?_, ?_⟩
  · intro i q b low
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cert.carry i q b low) nn
  intro i q b low w hw
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cert.settle i q b low w hw) nn

theorem Funded.overnight (cert : Funded W eval P u a) (risk : UnitRisk W eval P i q) :
    u (i + 1) * (1 + tick P i q) ≤ u i := by
  have low (w) (hw : w ∈ W.atDay i) : value (P i) q - 1 ≤ value (eval w) q := by
    have floor := risk w hw
    rw [profit_value] at floor
    linarith
  unfold tick
  linarith [cert.carry _ _ _ low]

theorem Funded.payout (cert : Funded W eval P u a) (risk : UnitRisk W eval P i q)
    {w} (hw : w ∈ W.atDay i) :
    a * (1 + portfolioProfit P eval q w i) ≤ u i := by
  have low (v) (hv : v ∈ W.atDay i) : value (P i) q - 1 ≤ value (eval v) q := by
    have floor := risk v hv
    rw [profit_value] at floor
    linarith
  rw [profit_value]
  linarith [cert.settle _ _ _ low w hw]

/-- The marked capital is bounded after multiplying by the remaining weight. -/
theorem Funded.capital_bound (cert : Funded W eval P u a) (H : Trader Φ R)
    (risk : ∀ i < n, UnitRisk W eval P i (H i)) (up : ∀ i < n, 0 ≤ tick P i (H i)) :
    capital P H n * u n ≤ u 0 := by
  induction n with
  | zero => simp
  | succ i ih =>
    have nn : 0 ≤ capital P H i := Finset.prod_nonneg fun j hj =>
      add_nonneg zero_le_one (up _ ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self i)))
    rw [capital_succ, mul_assoc, mul_comm _ (u (i + 1))]
    exact (mul_le_mul_of_nonneg_left (cert.overnight (risk i (Nat.lt_succ_self _))) nn).trans
      (ih (fun _ h => risk _ (Nat.lt_succ_of_lt h)) (fun _ h => up _ (Nat.lt_succ_of_lt h)))

theorem Funded.wealth (cert : Funded W eval P u a) (pos : 0 < a) (initial : a ≤ u 0) :
    WealthAt W eval P 0 (u 0 / a - 1) := by
  apply GrowthAt.wealth _ (sub_nonneg.mpr ((one_le_div pos).mpr initial))
  intro n _ H _ risk up w hw
  have nn : 0 ≤ capital P H n := Finset.prod_nonneg fun i hi =>
    add_nonneg zero_le_one (up i (Finset.mem_range.mp hi))
  rw [add_sub_cancel, le_div_iff₀ pos, mul_assoc, mul_comm _ a]
  exact (mul_le_mul_of_nonneg_left (cert.payout (risk _ le_rfl) hw) nn).trans
    (cert.capital_bound H (fun i hi => risk i hi.le) up)

/-- Remaining weight from one initial unit, using completed nights only. -/
def balance (r : ℕ → R) (i : ℕ) : R := ∏ j ∈ Finset.range i, r j

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp] theorem balance_zero (r : ℕ → R) : balance r 0 = 1 := by simp [balance]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem balance_succ (r : ℕ → R) (i : ℕ) :
    balance r (i+1) = balance r i * r i := Finset.prod_range_succ ..

/-- The sequence of best admissible fractions. -/
def Rates (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) (r : ℕ → R) : Prop :=
  ∀ i, BestCarry (W.atDay i) eval (P i) (P (i + 1)) (r i)

/-- All dates respect every certified payoff floor. -/
def Admissible (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∀ i, Respects (W.atDay i) eval (P i)

theorem Admissible.rates (ok : Admissible W eval P) (live : ∀ i, (W.atDay i).Nonempty)
    (lub : HasSuprema R) : ∃ r, Rates W eval P r := by
  choose r h using fun i => bestCarry_exists (P := P) lub (ok i) (live i)
  exact ⟨r, h⟩

theorem Rates.nonneg (best : Rates W eval P r) (i : ℕ) : 0 ≤ balance r i :=
  Finset.prod_nonneg fun j _ => (best j).1.1

theorem Rates.carry (best : Rates W eval P r)
    (low : ∀ w ∈ W.atDay i, b ≤ value (eval w) q) :
    balance r (i + 1) * (value (P (i + 1)) q - b) ≤ balance r i * (value (P i) q - b) := by
  rw [balance_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((best i).1.2 q b low) (best.nonneg i)

/-- Even a forecaster with no known wealth guarantee can participate
as long as each of its quotes is feasible. -/
theorem Rates.funded_zero (best : Rates W eval P r) (ok : Admissible W eval P) :
    Funded W eval P (balance r) 0 := by
  refine ⟨best.nonneg, fun _ _ _ h => best.carry h, fun i q b low w hw => ?_⟩
  rw [zero_mul]
  exact mul_nonneg (best.nonneg i) (sub_nonneg.mpr (ok i _ _ low ⟨w, hw⟩))

end Rati.LogicalInduction.Universal
