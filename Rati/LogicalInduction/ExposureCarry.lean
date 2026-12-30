/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ExposureTransfer

/-!
# One-dimensional carry between consecutive trading days

Each day has one tradable portfolio `X n`. On the next day's live worlds its
payoff, net of the settlement quote, is `a n` times the new portfolio's.
The portfolio may change completely overnight. Setting `a n = 0` settles a block
of correlated claims, whereas `0 < |a n| < 1` models gradual resolution.

Orders are independently constrained each day, with a uniform interval around
zero always available. We give exact accounting in terms of the resulting
*position* and the price increments `p n - a n * p (n+1)`. This is the two-sided
analogue of charging each order separately in a one-sided menu.
-/

namespace Rati.LogicalInduction.Exposure.Carry

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WorldStream World} {v : World → Φ → R} {K : Rules Φ R} {A P : Market Φ R}
    {X : Trader Φ R} {a p q : ℕ → R} {s N : ℕ} {w : World}

/-- The permitted order sets lie on the lines spanned by `X` and contain a
uniform neighborhood of zero there. No upper bound on order size is needed. -/
structure Trades (K : Rules Φ R) (X : Trader Φ R) : Prop where
  only : ∀ n, ∀ t ∈ K.orders n, ∃ r : R, t = r • X n
  small : ∃ d : R, 0 < d ∧ ∀ n (r : R), |r| ≤ d → r • X n ∈ K.orders n

/-- Trading any multiple of today's portfolio, including arbitrarily large orders. -/
def unlimited (X : Trader Φ R) : Rules Φ R where
  orders n := {t | ∃ r : R, t = r • X n}
  zero n := ⟨0, by simp⟩
  neg n _ h := by
    obtain ⟨r, rfl⟩ := h
    exact ⟨-r, by simp⟩
  scale n _ h c _ _ := by
    obtain ⟨r, rfl⟩ := h
    exact ⟨c * r, (mul_smul c r _).symm⟩

theorem trades_unlimited (X : Trader Φ R) : Trades (unlimited X) X :=
  ⟨fun _ _ h => h, 1, zero_lt_one, fun _ r _ => ⟨r, rfl⟩⟩

/-- The current net payoff ranges between attainable extremes `±1`.
The carry equation holds on the smaller of two consecutive world sets. -/
structure Chain (W : WorldStream World) (v : World → Φ → R) (A : Market Φ R)
    (X : Trader Φ R) (a : ℕ → R) : Prop where
  within : ∀ n, ∀ w ∈ W.atDay n, |portfolioProfit A v (X n) w n| ≤ 1
  high : ∀ n, ∃ w ∈ W.atDay n, portfolioProfit A v (X n) w n = 1
  low : ∀ n, ∃ w ∈ W.atDay n, portfolioProfit A v (X n) w n = -1
  carry : ∀ n, ∀ w ∈ W.atDay (n+1), portfolioProfit A v (X n) w n =
    a n * portfolioProfit A v (X (n+1)) w (n+1)

/-- The coefficient of today's net payoff after all trades to date. -/
def position (a q : ℕ → R) : ℕ → R
  | 0 => q 0
  | n+1 => a n * position a q n + q (n+1)

/-- The orders realizing a prescribed path of net exposure. -/
def rebalance (a h : ℕ → R) : ℕ → R
  | 0 => h 0
  | n+1 => h (n+1) - a n * h n

/-- The deviation from the settlement quote for one normalized order. -/
def premium (X : Trader Φ R) (A P : Market Φ R) (n : ℕ) : R :=
  portfolioProfit A P (X n) n n

/-- The cost of holding exposure for one day and reversing it tomorrow. -/
def step (a p : ℕ → R) (n : ℕ) : R := p n - a n * p (n+1)

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp] theorem position_rebalance (a h : ℕ → R) :
    position a (rebalance a h) = h := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp [position, rebalance, ih]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem accounting (X : Trader Φ R) (A P : Market Φ R) (a q : ℕ → R) (N : ℕ) :
    difference A P (fun n => q n • X n) N =
      (∑ n ∈ Finset.range N, position a q n * step a (premium X A P) n) +
      position a q N * premium X A P N := by
  unfold difference
  induction N with
  | zero => simp [position, portfolioProfit_smul, premium]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, position, step]
    simp only [portfolioProfit_smul, premium]
    ring

section
omit [IsStrictOrderedRing R]

theorem Chain.contracts (c : Chain W v A X a) (i : ℕ) : |a i| ≤ 1 := by
  obtain ⟨w, hw, ht⟩ := c.high (i+1)
  have h := c.within i w (W.anti (Nat.le_succ i) hw)
  rwa [c.carry i w hw, ht, mul_one] at h

theorem Chain.profit (c : Chain W v A X a) (q : ℕ → R) (hw : w ∈ W.atDay N) :
    worldProfit A v (fun n => q n • X n) w N =
      position a q N * portfolioProfit A v (X N) w N := by
  induction N with
  | zero => simp only [worldProfit_zero, dayProfit, portfolioProfit_smul, position]
  | succ N ih =>
    rw [worldProfit_succ, ih (W.anti (Nat.le_succ N) hw), c.carry N w hw, dayProfit,
      portfolioProfit_smul, position]
    ring

/-- Positions can be read off directly from profits at the upper extreme. -/
theorem Chain.position_eq (c : Chain W v A X a) (q : ℕ → R) (N : ℕ) :
    ∃ w ∈ W.atDay N, position a q N = worldProfit A v (fun n => q n • X n) w N := by
  obtain ⟨w, hw, ht⟩ := c.high N
  exact ⟨w, hw, by rw [c.profit q hw, ht, mul_one]⟩

theorem Trades.decompose (k : Trades K X) {T : Trader Φ R} (ht : T ∈ K.traders) :
    ∃ q : ℕ → R, T = fun n => q n • X n := by
  choose q h using fun n => k.only n _ (ht n)
  exact ⟨q, funext h⟩

end

/-- The settlement market is protected even before we assume that each
individual position eventually loses its exposure. -/
theorem Chain.protects (c : Chain W v A X a) (k : Trades K X) :
    IsLogicalInductorStream W v K.traders A := by
  intro T ht expl
  obtain ⟨q, rfl⟩ := k.decompose ht
  obtain ⟨⟨B, low⟩, high⟩ := expl
  obtain ⟨N, w, hw, gt⟩ := high B
  obtain ⟨u, hu, up⟩ := c.high N
  obtain ⟨t, ht, down⟩ := c.low N
  have lo := low N u hu
  have hi := low N t ht
  rw [c.profit q hu, up, mul_one] at lo
  rw [c.profit q ht, down, mul_neg_one] at hi
  rw [c.profit q hw] at gt
  have bound : |position a q N| ≤ B := abs_le.mpr ⟨lo, by linarith⟩
  apply gt.not_ge
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (c.within N w hw)).trans bound

/-- It suffices to check resolution for the normalized portfolios, even when
orders can have unbounded coefficients. -/
theorem Trades.settles (k : Trades K X)
    (pay : ∀ n, ∀ ε : R, 0 < ε →
      ∃ m, ∀ w ∈ W.atDay m, |portfolioProfit A v (X n) w n| ≤ ε) :
    Settles W v K A := by
  intro n t ht ε pos
  obtain ⟨r, rfl⟩ := k.only n _ ht
  obtain ⟨m, hm⟩ := pay n (ε / (|r| + 1)) (by positivity)
  refine ⟨m, fun w hw => ?_⟩
  rw [portfolioProfit_smul, abs_mul, mul_comm]
  apply le_trans _ ((le_div_iff₀ (by positivity : 0 < |r| + 1)).mp (hm w hw))
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

end Rati.LogicalInduction.Exposure.Carry
