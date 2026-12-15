/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Rat.Denumerable
import Rati.LogicalInduction.Existence

/-!
# Stateful `ExprStrategy` Combinators & Unconditional End-to-End `LIA` over `ℚ`

This module closes §2.4 of `docs/MODAL_AND_LI_DIRECTIONS.md`, uniting `Rati.LogicalInduction.Core`,
`Features`, and `Existence` into a **single zero-hypothesis existence theorem** over `ℚ`:

## Main Results

1. **§1 Algebraic Cone & Causal Stateful Recurrence Combinators on `ExprStrategy`**:
   * `DayStrategy.zero`, `DayStrategy.add`, `DayStrategy.scale`, `DayStrategy.constScale`,
     `DayStrategy.neg` with exact `toPortfolio` and `rank` laws.
   * `ExprStrategy.zero`, `ExprStrategy.add`, `ExprStrategy.constScale`, `ExprStrategy.neg`,
     `ExprStrategy.shift`.
   * `causalRecFeature`: general causal stateful recurrence combinator building a day-`n`
     `ExpressibleFeature Φ R` of rank `≤ n` from an initial feature and a causal step combinator.
   * `linearRampLongStrategy`: dual lower-bound linear-constraint strategy inside `ExprStrategy`
     (`eventually_linear_ge_expr`).

2. **§2 Continuous Stateful Oscillation Transducer (`ctsOscStrategy`)**:
   * Replaces the discontinuous `decide`-based `oscillationTrader` of `Core.lean` with a **100%
     continuous, stateful `ExprStrategy`** built via `causalRecFeature`.
   * Proves `ctsOsc_profit_invariant`, `ctsOsc_sell_sum_unbounded`, `expr_no_oscillation`, and
     **Cauchy Belief Convergence over `ℚ` (`expr_belief_cauchy`)**.

3. **§3 Continuous Stateful Non-Dogmatism Transducers (`ctsNonDogBuyer`, `ctsNonDogSeller`)**:
   * Multi-scale geometric-budget continuous transducers inside `ExprStrategy` with uniform
     downside bound `≥ -1` in every `[0, 1]`-valued world and unbounded profit whenever `P n φ`
     approaches `0` (resp. `1`) on a claim true (resp. false) in some limit world.
   * Directly proves strict eventual non-dogmatism floors/ceilings inside `ExprStrategy`:
     `expr_nonDogmatism_pos` (`∃ c > 0, ∃ N, ∀ n ≥ N, c ≤ P n φ`) and
     `expr_nonDogmatism_lt_one` (`∃ c > 0, ∃ N, ∀ n ≥ N, P n φ ≤ 1 - c`).

4. **§4 Concrete Countable `EfficiencyClass` & Unconditional End-to-End `LIA` Theorems**:
   * `completeEfficiencyClass [Countable Φ]`: concrete `EfficiencyClass Φ ℚ` containing all
     rational linear-ramp short/long strategies, continuous stateful oscillation strategies, and
     continuous non-dogmatism buyer/seller strategies.
   * `SatisfiesCompleteLIA W eval P`: bundled record of all 10 unconditional epistemic properties.
   * **`unconditional_lia_exists_of_finiteProjection`** (for ANY `FiniteProjectionStream`),
     **`unconditional_lia_exists_over_rat`** (for ANY Boolean `WorldStream`), and
     **`unconditional_lia_exists_finite_worlds`** (for ANY `[Finite World]` `[0, 1]`-valued
     stream) — zero trader-membership hypotheses, 100% `ℝ`-free over `ℚ`!
-/

namespace Rati.LogicalInduction

open scoped BigOperators
open Rati.LogicalInduction.Existence Rati.Math

/-! ## §1 Algebraic Cone & Causal Stateful Recurrence Combinators -/

section Combinators

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Zero day strategy (no orders). -/
def DayStrategy.zero : DayStrategy Φ R := ⟨[]⟩

/-- Sum of two day strategies (order list concatenation). -/
def DayStrategy.add (s₁ s₂ : DayStrategy Φ R) : DayStrategy Φ R :=
  ⟨s₁.orders ++ s₂.orders⟩

/-- Scale every order of a `DayStrategy` by an `ExpressibleFeature`. -/
def DayStrategy.scale (f : ExpressibleFeature Φ R) (s : DayStrategy Φ R) : DayStrategy Φ R :=
  ⟨s.orders.map fun p => (p.1, .mul f p.2)⟩

/-- Scale every order of a `DayStrategy` by a constant `c : R`. -/
def DayStrategy.constScale (c : R) (s : DayStrategy Φ R) : DayStrategy Φ R :=
  s.scale (.const c)

/-- Negate every order of a `DayStrategy`. -/
def DayStrategy.neg (s : DayStrategy Φ R) : DayStrategy Φ R :=
  s.constScale (-1)

omit [IsStrictOrderedRing R] in
theorem DayStrategy.toPortfolio_zero (P : Market Φ R) :
    (DayStrategy.zero (Φ := Φ) (R := R)).toPortfolio P = 0 := rfl

omit [IsStrictOrderedRing R] in
theorem DayStrategy.toPortfolio_add (s₁ s₂ : DayStrategy Φ R) (P : Market Φ R) :
    (s₁.add s₂).toPortfolio P = s₁.toPortfolio P + s₂.toPortfolio P := by
  rcases s₁ with ⟨o₁⟩
  rcases s₂ with ⟨o₂⟩
  unfold DayStrategy.add DayStrategy.toPortfolio
  induction o₁ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.cons_append, List.foldr_cons, ih, add_assoc]

omit [IsStrictOrderedRing R] in
theorem DayStrategy.toPortfolio_scale (f : ExpressibleFeature Φ R) (s : DayStrategy Φ R)
    (P : Market Φ R) :
    (s.scale f).toPortfolio P = (f.eval P) • s.toPortfolio P := by
  rcases s with ⟨o⟩
  unfold DayStrategy.scale DayStrategy.toPortfolio
  induction o with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons, ExpressibleFeature.eval, smul_add, ih,
      Finsupp.smul_single, smul_eq_mul]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem DayStrategy.rank_zero : (DayStrategy.zero (Φ := Φ) (R := R)).rank = 0 := rfl

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem DayStrategy.rank_add (s₁ s₂ : DayStrategy Φ R) :
    (s₁.add s₂).rank = max s₁.rank s₂.rank := by
  rcases s₁ with ⟨o₁⟩
  rcases s₂ with ⟨o₂⟩
  unfold DayStrategy.add DayStrategy.rank
  induction o₁ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.cons_append, List.foldr_cons, ih, max_assoc]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem DayStrategy.rank_scale_le (f : ExpressibleFeature Φ R) (s : DayStrategy Φ R) {n : ℕ}
    (hf : f.rank ≤ n) (hs : s.rank ≤ n) :
    (s.scale f).rank ≤ n := by
  rcases s with ⟨o⟩
  unfold DayStrategy.rank at hs
  unfold DayStrategy.scale DayStrategy.rank
  induction o with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons, ExpressibleFeature.rank, max_le_iff] at hs ⊢
    exact ⟨⟨hf, hs.1⟩, ih hs.2⟩

/-- Zero `ExprStrategy`. -/
def ExprStrategy.zero : ExprStrategy Φ R where
  day _ := DayStrategy.zero
  causal _ := Nat.zero_le _

/-- Sum of two `ExprStrategy`s (algebraic cone closure). -/
def ExprStrategy.add (S₁ S₂ : ExprStrategy Φ R) : ExprStrategy Φ R where
  day n := (S₁.day n).add (S₂.day n)
  causal n := by
    rw [DayStrategy.rank_add]
    exact max_le (S₁.causal n) (S₂.causal n)

/-- Constant scalar multiple of an `ExprStrategy`. -/
def ExprStrategy.constScale (c : R) (S : ExprStrategy Φ R) : ExprStrategy Φ R where
  day n := (S.day n).constScale c
  causal n := DayStrategy.rank_scale_le (.const c) (S.day n) (Nat.zero_le n) (S.causal n)

/-- Negation of an `ExprStrategy`. -/
def ExprStrategy.neg (S : ExprStrategy Φ R) : ExprStrategy Φ R :=
  S.constScale (-1)

/-- Time-shifted `ExprStrategy` (`0` for `n < t`, `S.day n` for `t ≤ n`). -/
def ExprStrategy.shift (t : ℕ) (S : ExprStrategy Φ R) : ExprStrategy Φ R where
  day n := if t ≤ n then S.day n else DayStrategy.zero
  causal n := by
    split_ifs
    · exact S.causal n
    · exact Nat.zero_le n

theorem ExprStrategy.toTrader_add (S₁ S₂ : ExprStrategy Φ R) (P : Market Φ R) (n : ℕ) :
    (S₁.add S₂).toTrader P n = S₁.toTrader P n + S₂.toTrader P n :=
  DayStrategy.toPortfolio_add (S₁.day n) (S₂.day n) P

theorem ExprStrategy.toTrader_constScale (c : R) (S : ExprStrategy Φ R) (P : Market Φ R) (n : ℕ) :
    (S.constScale c).toTrader P n = c • S.toTrader P n :=
  DayStrategy.toPortfolio_scale (.const c) (S.day n) P

theorem ExprStrategy.toTrader_shift (t : ℕ) (S : ExprStrategy Φ R) (P : Market Φ R) (n : ℕ) :
    (S.shift t).toTrader P n = shiftTrader t (S.toTrader P) n := by
  by_cases h : t ≤ n
  · simp [ExprStrategy.shift, ExprStrategy.toTrader, shiftTrader, h]
  · simp [ExprStrategy.shift, ExprStrategy.toTrader, shiftTrader, h, DayStrategy.toPortfolio_zero]

end Combinators

end Rati.LogicalInduction

namespace Rati.LogicalInduction.Complete

open scoped BigOperators
open Rati.LogicalInduction Rati.LogicalInduction.Existence Rati.Math

section RecurrenceAndLong

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Causal Stateful Recurrence Combinator (`causalRecFeature`)**:
Builds a sequence of `ExpressibleFeature`s of causal rank `≤ n` from an initial rank-`0` feature
`f₀` and a step combinator `step n prev`! -/
def causalRecFeature (f₀ : ExpressibleFeature Φ R)
    (step : ℕ → ExpressibleFeature Φ R → ExpressibleFeature Φ R) : ℕ → ExpressibleFeature Φ R
  | 0 => f₀
  | n + 1 => step n (causalRecFeature f₀ step n)

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem causalRecFeature_rank_le (f₀ : ExpressibleFeature Φ R)
    (step : ℕ → ExpressibleFeature Φ R → ExpressibleFeature Φ R)
    (h0 : f₀.rank = 0)
    (hstep : ∀ n prev, prev.rank ≤ n → (step n prev).rank ≤ n + 1) (n : ℕ) :
    (causalRecFeature f₀ step n).rank ≤ n := by
  induction n with
  | zero => simp [causalRecFeature, h0]
  | succ n ih => exact hstep n _ ih

/-- Dual lower-bound continuous linear-ramp strategy: buys `terms` whenever `∑ c * P n φ` drops
below `bound - ε / 2` (starting on day `t`), implemented directly via `linearRampShortStrategy`
on negated coefficients! -/
def linearRampLongStrategy (terms : List (Φ × R)) (bound ε : R) (t : ℕ) : ExprStrategy Φ R :=
  linearRampShortStrategy (terms.map fun p => (p.1, -p.2)) (-bound) ε t

/-- **Dual Linear-Constraint Lower Bound inside `ExprStrategy` (`eventually_linear_ge_expr`)**:
If `bound ≤ ∑ c * eval w φ` on `W.atDay n` (`n ≥ t`), then eventually
`bound - ε < ∑ c * P n φ`! -/
theorem eventually_linear_ge_expr {World : Type*} [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (terms : List (Φ × R)) (bound : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, bound ≤ (terms.map fun p => p.2 * eval w p.1).sum)
    {ε : R} (hε : 0 < ε)
    (hmem : linearRampLongStrategy terms bound ε t ∈ E.strategies) :
    ∃ N : ℕ, ∀ n ≥ N, bound - ε < (terms.map fun p => p.2 * P n p.1).sum := by
  have hmap_neg : ∀ (ls : List (Φ × R)) (val : Φ → R),
      ((ls.map fun p => (p.1, -p.2)).map fun p => p.2 * val p.1).sum =
      -(ls.map fun p => p.2 * val p.1).sum := fun ls val => by
    induction ls with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hworld' : ∀ n ≥ t, ∀ w ∈ W.atDay n,
      ((terms.map fun p => (p.1, -p.2)).map fun p => p.2 * eval w p.1).sum ≤ -bound := by
    intro n hn w hw
    rw [hmap_neg]
    linarith [hworld n hn w hw]
  obtain ⟨N, hN⟩ := eventually_linear_le_expr hW hLI (terms.map fun p => (p.1, -p.2))
    (-bound) t hworld' hε hmem
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [hmap_neg] at h1
  linarith

end RecurrenceAndLong

/-! ## §2 Continuous Stateful Oscillation Transducer (`ctsOscStrategy`) & Cauchy Convergence -/

section ContinuousOscillation

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Ramp width `δ = (b - a) / 3` for the continuous stateful oscillation transducer on `[a, b]`. -/
def oscRamp (a b : R) : R := (b - a) / 3

/-- Continuous buy-step feature given current holding feature `h`:
`buy_n = ctsIndLt δ (P n φ) (a + δ) * (1 - h)`. -/
def ctsOscBuyFeat (φ : Φ) (a b : R) (n : ℕ) (h : ExpressibleFeature Φ R) :
    ExpressibleFeature Φ R :=
  .mul (ExpressibleFeature.ctsIndLtFeature (oscRamp a b) (.price n φ) (.const (a + oscRamp a b)))
    (ExpressibleFeature.sub (.const 1) h)

/-- Continuous sell-step feature given current holding feature `h`:
`sell_n = ctsIndGt δ (P n φ) (b - δ) * h`. -/
def ctsOscSellFeat (φ : Φ) (a b : R) (n : ℕ) (h : ExpressibleFeature Φ R) :
    ExpressibleFeature Φ R :=
  .mul (ExpressibleFeature.ctsIndGtFeature (oscRamp a b) (.price n φ) (.const (b - oscRamp a b))) h

/-- Stateful continuous holding level `h_n ∈ [0, 1]` at the start of day `n`, built via
`causalRecFeature`: `h_0 = 0`, `h_{n+1} = h_n + buy_n - sell_n`. -/
def ctsOscHoldFeat (φ : Φ) (a b : R) : ℕ → ExpressibleFeature Φ R :=
  causalRecFeature (.const 0) fun n h =>
    ExpressibleFeature.sub (.add h (ctsOscBuyFeat φ a b n h)) (ctsOscSellFeat φ a b n h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ctsOscHoldFeat_rank_le (φ : Φ) (a b : R) (n : ℕ) :
    (ctsOscHoldFeat φ a b n).rank ≤ n := by
  refine causalRecFeature_rank_le (.const 0) _ rfl (fun k prev hprev => ?_) n
  simp only [ExpressibleFeature.rank_sub, ExpressibleFeature.rank, ctsOscBuyFeat, ctsOscSellFeat,
    ctsOscSellFeat, ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature,
    max_le_iff]
  omega

/-- **Continuous Stateful Buy-Low / Sell-High Oscillation Strategy (`ctsOscStrategy`)**:
100% inside `ExprStrategy Φ R`! Trades `(buy_n - sell_n)` shares of `φ` on day `n`. -/
def ctsOscStrategy (φ : Φ) (a b : R) : ExprStrategy Φ R where
  day n :=
    let h := ctsOscHoldFeat φ a b n
    ⟨[(φ, ExpressibleFeature.sub (ctsOscBuyFeat φ a b n h) (ctsOscSellFeat φ a b n h))]⟩
  causal n := by
    have hr := ctsOscHoldFeat_rank_le φ a b n
    simp only [DayStrategy.rank, List.foldr_cons, List.foldr_nil, ExpressibleFeature.rank_sub,
      ExpressibleFeature.rank, ctsOscBuyFeat, ctsOscSellFeat, ExpressibleFeature.ctsIndLtFeature,
      ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
    omega

/-- Evaluated holding state `h_n(P) = (ctsOscHoldFeat φ a b n).eval P`. -/
def ctsOscHold (P : Market Φ R) (φ : Φ) (a b : R) (n : ℕ) : R :=
  (ctsOscHoldFeat φ a b n).eval P

/-- Evaluated buy volume on day `n`. -/
def ctsOscBuy (P : Market Φ R) (φ : Φ) (a b : R) (n : ℕ) : R :=
  ctsIndLt (oscRamp a b) (P n φ) (a + oscRamp a b) * (1 - ctsOscHold P φ a b n)

/-- Evaluated sell volume on day `n`. -/
def ctsOscSell (P : Market Φ R) (φ : Φ) (a b : R) (n : ℕ) : R :=
  ctsIndGt (oscRamp a b) (P n φ) (b - oscRamp a b) * ctsOscHold P φ a b n

omit [IsStrictOrderedRing R] in
theorem ctsOscHold_zero (P : Market Φ R) (φ : Φ) (a b : R) :
    ctsOscHold P φ a b 0 = 0 := rfl

theorem ctsOscHold_succ (P : Market Φ R) (φ : Φ) (a b : R) (n : ℕ) :
    ctsOscHold P φ a b (n + 1) =
      ctsOscHold P φ a b n + ctsOscBuy P φ a b n - ctsOscSell P φ a b n := by
  change (ExpressibleFeature.sub
    (.add (ctsOscHoldFeat φ a b n) (ctsOscBuyFeat φ a b n (ctsOscHoldFeat φ a b n)))
    (ctsOscSellFeat φ a b n (ctsOscHoldFeat φ a b n))).eval P = _
  simp only [ExpressibleFeature.eval_sub, ExpressibleFeature.eval, ctsOscBuyFeat, ctsOscSellFeat,
    ExpressibleFeature.eval_ctsIndLtFeature, ExpressibleFeature.eval_ctsIndGtFeature]
  rfl

theorem ctsOscStrategy_dayProfit (P : Market Φ R) (eval : World → Φ → R)
    (φ : Φ) (a b : R) (w : World) (n : ℕ) :
    dayProfit P eval ((ctsOscStrategy φ a b).toTrader P) w n =
      (ctsOscBuy P φ a b n - ctsOscSell P φ a b n) * (eval w φ - P n φ) := by
  unfold dayProfit ExprStrategy.toTrader ctsOscStrategy DayStrategy.toPortfolio
  simp only [List.foldr_cons, List.foldr_nil, add_zero, portfolioProfit_single,
    ExpressibleFeature.eval_sub, ctsOscBuyFeat, ctsOscSellFeat, ExpressibleFeature.eval,
    ExpressibleFeature.eval_ctsIndLtFeature, ExpressibleFeature.eval_ctsIndGtFeature]
  rfl

/-- Mutual exclusion of continuous buy and sell ramps when `a < b`:
since `a + δ < b - δ` (`δ = (b - a) / 3`), at least one of `ctsIndLt` / `ctsIndGt` is `0`! -/
theorem ctsOsc_buy_or_sell_zero {a b : R} (hab : a < b) (x : R) :
    ctsIndLt (oscRamp a b) x (a + oscRamp a b) = 0 ∨
    ctsIndGt (oscRamp a b) x (b - oscRamp a b) = 0 := by
  have hδ : 0 < oscRamp a b := by unfold oscRamp; linarith
  have hsep : a + oscRamp a b < b - oscRamp a b := by unfold oscRamp; linarith
  by_cases h : x ≤ b - oscRamp a b
  · exact Or.inr (ctsIndGt_eq_zero_of_le hδ h)
  · left
    have hge : a + oscRamp a b ≤ x := by linarith
    exact ctsIndGt_eq_zero_of_le hδ hge

/-- **Holding-Level Invariant**: `ctsOscHold P φ a b n ∈ [0, 1]` on EVERY day `n`! -/
theorem ctsOscHold_bounds (P : Market Φ R) (φ : Φ) {a b : R} (hab : a < b) (n : ℕ) :
    0 ≤ ctsOscHold P φ a b n ∧ ctsOscHold P φ a b n ≤ 1 := by
  induction n with
  | zero => rw [ctsOscHold_zero]; exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    rw [ctsOscHold_succ]
    unfold ctsOscBuy ctsOscSell
    have hB0 : 0 ≤ ctsIndLt (oscRamp a b) (P n φ) (a + oscRamp a b) := ctsIndGt_nonneg ..
    have hB1 : ctsIndLt (oscRamp a b) (P n φ) (a + oscRamp a b) ≤ 1 := ctsIndGt_le_one ..
    have hS0 : 0 ≤ ctsIndGt (oscRamp a b) (P n φ) (b - oscRamp a b) := ctsIndGt_nonneg ..
    have hS1 : ctsIndGt (oscRamp a b) (P n φ) (b - oscRamp a b) ≤ 1 := ctsIndGt_le_one ..
    rcases ctsOsc_buy_or_sell_zero hab (P n φ) with hBz | hSz
    · rw [hBz, zero_mul, add_zero]
      constructor
      · nlinarith [ih.1, hS1]
      · nlinarith [ih.1, ih.2, hS0]
    · rw [hSz, zero_mul, sub_zero]
      constructor
      · nlinarith [ih.1, ih.2, hB0]
      · nlinarith [ih.2, hB1]

theorem ctsOscBuy_nonneg (P : Market Φ R) (φ : Φ) {a b : R} (hab : a < b) (n : ℕ) :
    0 ≤ ctsOscBuy P φ a b n :=
  mul_nonneg (ctsIndGt_nonneg ..) (by linarith [(ctsOscHold_bounds P φ hab n).2])

theorem ctsOscSell_nonneg (P : Market Φ R) (φ : Φ) {a b : R} (hab : a < b) (n : ℕ) :
    0 ≤ ctsOscSell P φ a b n :=
  mul_nonneg (ctsIndGt_nonneg ..) (ctsOscHold_bounds P φ hab n).1

/-- **Exact Telescoping Profit Invariant for `ctsOscStrategy` (`ctsOsc_profit_invariant`)**:
On every day `N` and in every world `w`:
`ctsOscHold (N + 1) * (eval w φ - (a + δ)) + δ * (∑_{n ≤ N} ctsOscSell n) ≤ worldProfit`! -/
theorem ctsOsc_profit_invariant (P : Market Φ R) (eval : World → Φ → R)
    (φ : Φ) {a b : R} (hab : a < b) (w : World) (N : ℕ) :
    ctsOscHold P φ a b (N + 1) * (eval w φ - (a + oscRamp a b)) +
        oscRamp a b * (∑ n ∈ Finset.range (N + 1), ctsOscSell P φ a b n) ≤
      worldProfit P eval ((ctsOscStrategy φ a b).toTrader P) w N := by
  have hδ : 0 < oscRamp a b := by unfold oscRamp; linarith
  have hgap : (b - oscRamp a b) - (a + oscRamp a b) = oscRamp a b := by
    unfold oscRamp; ring
  have hday : ∀ n,
      (ctsOscHold P φ a b (n + 1) - ctsOscHold P φ a b n) * (eval w φ - (a + oscRamp a b)) +
        oscRamp a b * ctsOscSell P φ a b n ≤
      dayProfit P eval ((ctsOscStrategy φ a b).toTrader P) w n := by
    intro n
    rw [ctsOscStrategy_dayProfit, ctsOscHold_succ]
    have hdiff : ctsOscHold P φ a b n + ctsOscBuy P φ a b n - ctsOscSell P φ a b n -
        ctsOscHold P φ a b n = ctsOscBuy P φ a b n - ctsOscSell P φ a b n := by ring
    rw [hdiff]
    rcases ctsOsc_buy_or_sell_zero hab (P n φ) with hBz | hSz
    · have hB0 : ctsOscBuy P φ a b n = 0 := by unfold ctsOscBuy; rw [hBz, zero_mul]
      rw [hB0, zero_sub]
      by_cases hSpos : 0 < ctsIndGt (oscRamp a b) (P n φ) (b - oscRamp a b)
      · have hgt : b - oscRamp a b < P n φ := lt_of_ctsIndGt_pos hδ hSpos
        have hSnn := ctsOscSell_nonneg P φ hab n
        nlinarith [hgap]
      · have hSz' : ctsIndGt (oscRamp a b) (P n φ) (b - oscRamp a b) = 0 :=
          le_antisymm (not_lt.mp hSpos) (ctsIndGt_nonneg ..)
        have hS0 : ctsOscSell P φ a b n = 0 := by unfold ctsOscSell; rw [hSz', zero_mul]
        simp [hS0]
    · have hS0 : ctsOscSell P φ a b n = 0 := by unfold ctsOscSell; rw [hSz, zero_mul]
      rw [hS0, sub_zero, mul_zero, add_zero]
      by_cases hBpos : 0 < ctsIndLt (oscRamp a b) (P n φ) (a + oscRamp a b)
      · have hlt : P n φ < a + oscRamp a b :=
          lt_of_ctsIndGt_pos hδ (by simpa [ctsIndLt] using hBpos)
        have hBnn := ctsOscBuy_nonneg P φ hab n
        nlinarith
      · have hBz' : ctsIndLt (oscRamp a b) (P n φ) (a + oscRamp a b) = 0 :=
          le_antisymm (not_lt.mp hBpos) (ctsIndGt_nonneg ..)
        have hB0 : ctsOscBuy P φ a b n = 0 := by unfold ctsOscBuy; rw [hBz', zero_mul]
        simp [hB0]
  induction N with
  | zero =>
    rw [worldProfit_zero, Finset.sum_range_one]
    have h0 := hday 0
    rw [ctsOscHold_zero, sub_zero] at h0
    exact h0
  | succ N ih =>
    rw [worldProfit_succ, Finset.sum_range_succ, mul_add]
    have h1 := hday (N + 1)
    linarith

/-- If `P n φ ≤ a` infinitely often and `b ≤ P n φ` infinitely often, then the cumulative sell
volume `∑_{n ≤ N} ctsOscSell P φ a b n` is unbounded above (`≥ k` for every `k : ℕ`)! -/
theorem ctsOsc_sell_sum_unbounded (P : Market Φ R) (φ : Φ) {a b : R} (hab : a < b)
    (hlow : ∀ N, ∃ n ≥ N, P n φ ≤ a) (hhigh : ∀ N, ∃ n ≥ N, b ≤ P n φ) :
    ∀ k : ℕ, ∃ N : ℕ, (k : R) ≤ ∑ n ∈ Finset.range (N + 1), ctsOscSell P φ a b n := by
  have hδ : 0 < oscRamp a b := by unfold oscRamp; linarith
  have htele : ∀ m₁ m₂, m₁ ≤ m₂ →
      ctsOscHold P φ a b m₁ - ctsOscHold P φ a b m₂ ≤
        ∑ n ∈ Finset.Ico m₁ m₂, ctsOscSell P φ a b n := by
    intro m₁ m₂ hm
    induction hm with
    | refl => simp
    | @step m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ctsOscHold_succ]
      have hBnn := ctsOscBuy_nonneg P φ hab m
      linarith
  have hstep : ∀ N : ℕ, ∃ M > N,
      (∑ n ∈ Finset.range (N + 1), ctsOscSell P φ a b n) + 1 ≤
        ∑ n ∈ Finset.range (M + 1), ctsOscSell P φ a b n := by
    intro N
    obtain ⟨n₁, hn₁, hle⟩ := hlow (N + 1)
    have hhold1 : ctsOscHold P φ a b (n₁ + 1) = 1 := by
      have hB1 : ctsIndLt (oscRamp a b) (P n₁ φ) (a + oscRamp a b) = 1 := by
        unfold ctsIndLt
        exact ctsIndGt_eq_one_of_ge hδ (by linarith)
      have hS0 : ctsIndGt (oscRamp a b) (P n₁ φ) (b - oscRamp a b) = 0 := by
        refine ctsIndGt_eq_zero_of_le hδ ?_
        unfold oscRamp; linarith
      rw [ctsOscHold_succ]
      unfold ctsOscBuy ctsOscSell
      rw [hB1, hS0]
      ring
    obtain ⟨n₂, hn₂, hge⟩ := hhigh (n₁ + 1)
    have hhold2 : ctsOscHold P φ a b (n₂ + 1) = 0 := by
      have hS1 : ctsIndGt (oscRamp a b) (P n₂ φ) (b - oscRamp a b) = 1 :=
        ctsIndGt_eq_one_of_ge hδ (by linarith)
      have hB0 : ctsIndLt (oscRamp a b) (P n₂ φ) (a + oscRamp a b) = 0 := by
        unfold ctsIndLt
        refine ctsIndGt_eq_zero_of_le hδ ?_
        unfold oscRamp; linarith
      rw [ctsOscHold_succ]
      unfold ctsOscBuy ctsOscSell
      rw [hS1, hB0]
      ring
    refine ⟨n₂, by omega, ?_⟩
    have hIco : (1 : R) ≤ ∑ n ∈ Finset.Ico (n₁ + 1) (n₂ + 1), ctsOscSell P φ a b n := by
      have ht := htele (n₁ + 1) (n₂ + 1) (by omega)
      rw [hhold1, hhold2, sub_zero] at ht
      exact ht
    have hsplit1 : ∑ n ∈ Finset.range (n₂ + 1), ctsOscSell P φ a b n =
        (∑ n ∈ Finset.range (n₁ + 1), ctsOscSell P φ a b n) +
        ∑ n ∈ Finset.Ico (n₁ + 1) (n₂ + 1), ctsOscSell P φ a b n :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hmono : ∑ n ∈ Finset.range (N + 1), ctsOscSell P φ a b n ≤
        ∑ n ∈ Finset.range (n₁ + 1), ctsOscSell P φ a b n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => ctsOscSell_nonneg P φ hab i)
    linarith
  intro k
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Nat.cast_zero, Finset.sum_range_one]
    exact ctsOscSell_nonneg P φ hab 0
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, _, hM⟩ := hstep N
    refine ⟨M, ?_⟩
    push_cast
    linarith

/-- **Continuous `ExprStrategy` No-Oscillation Theorem (`expr_no_oscillation`)**:
If `P` is a Logical Inductor against an `EfficiencyClass E` containing `ctsOscStrategy φ a b`,
and `eval w φ ≥ 0` on `W.atDay 0`, then `P n φ` CANNOT cross `≤ a` and `≥ b` infinitely often! -/
theorem expr_no_oscillation [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : Φ) {a b : R} (hab : a < b)
    (hlo : ∀ w ∈ W.atDay 0, 0 ≤ eval w φ)
    (hmem : ctsOscStrategy φ a b ∈ E.strategies) :
    ¬ ((∀ N, ∃ n ≥ N, P n φ ≤ a) ∧ (∀ N, ∃ n ≥ N, b ≤ P n φ)) := by
  rintro ⟨hlow, hhigh⟩
  have hδ : 0 < oscRamp a b := by unfold oscRamp; linarith
  apply hLI ((ctsOscStrategy φ a b).toTrader P) ⟨ctsOscStrategy φ a b, hmem, rfl⟩
  let C : R := max 0 (a + oscRamp a b)
  constructor
  · refine ⟨C, fun N w hw => ?_⟩
    have hinv := ctsOsc_profit_invariant P eval φ hab w N
    have hSnn : 0 ≤ oscRamp a b * ∑ n ∈ Finset.range (N + 1), ctsOscSell P φ a b n :=
      mul_nonneg hδ.le (Finset.sum_nonneg fun n _ => ctsOscSell_nonneg P φ hab n)
    have hh := ctsOscHold_bounds P φ hab (N + 1)
    have hw0 := hlo w (W.anti (Nat.zero_le N) hw)
    have hrem : -C ≤ ctsOscHold P φ a b (N + 1) * (eval w φ - (a + oscRamp a b)) := by
      have h1 : -(a + oscRamp a b) ≤ eval w φ - (a + oscRamp a b) := by linarith
      have h2 : -C ≤ -(a + oscRamp a b) := by linarith [le_max_right (0 : R) (a + oscRamp a b)]
      have hCnn : 0 ≤ C := le_max_left 0 _
      nlinarith
    linarith
  · rcases hW with ⟨w₀, hw₀⟩
    intro K
    obtain ⟨k, hk⟩ := Archimedean.arch (K + C) hδ
    obtain ⟨N, hN⟩ := ctsOsc_sell_sum_unbounded P φ hab hlow hhigh (k + 1)
    refine ⟨N, w₀, W.limit_subset N hw₀, ?_⟩
    have hinv := ctsOsc_profit_invariant P eval φ hab w₀ N
    have hh := ctsOscHold_bounds P φ hab (N + 1)
    have hw0 := hlo w₀ (W.limit_subset 0 hw₀)
    have hrem : -C ≤ ctsOscHold P φ a b (N + 1) * (eval w₀ φ - (a + oscRamp a b)) := by
      have h1 : -(a + oscRamp a b) ≤ eval w₀ φ - (a + oscRamp a b) := by linarith
      have h2 : -C ≤ -(a + oscRamp a b) := by linarith [le_max_right (0 : R) (a + oscRamp a b)]
      have hCnn : 0 ≤ C := le_max_left 0 _
      nlinarith
    have hk' : K + C ≤ (k : R) * oscRamp a b := by simpa [nsmul_eq_mul] using hk
    have hmul : ((k + 1 : ℕ) : R) * oscRamp a b ≤
        oscRamp a b * ∑ n ∈ Finset.range (N + 1), ctsOscSell P φ a b n := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN hδ.le
    push_cast at hmul
    linarith

/-- **Continuous `ExprStrategy` Cauchy Belief Convergence over `ℚ` (`expr_belief_cauchy`)**:
Using ONLY continuous stateful `ctsOscStrategy`s inside `E`, every `[0, 1]`-bounded price
sequence `n ↦ P n φ` is **Cauchy** over `ℚ` (or any Archimedean ordered field `R`)! -/
theorem expr_belief_cauchy [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : Φ)
    (hP01 : ∀ n, 0 ≤ P n φ ∧ P n φ ≤ 1)
    (hlo : ∀ w ∈ W.atDay 0, 0 ≤ eval w φ)
    (hmem : ∀ a b : R, a < b → ctsOscStrategy φ a b ∈ E.strategies)
    {ε : R} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |P m φ - P n φ| < ε := by
  -- Partition `[0, 1]` into `K` bins of width `δ = 1 / K < ε / 2`!
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    have hpos : 0 < 2 / ε := div_pos (by norm_num) hε
    simp at hK
    linarith
  have hKR : (0 : R) < (K : R) := Nat.cast_pos.mpr hKpos
  let δ : R := 1 / (K : R)
  have hδpos : 0 < δ := div_pos zero_lt_one hKR
  have h2δ : 2 * δ < ε := by
    dsimp [δ]
    have h1 : 2 < (K : R) * ε := (div_lt_iff₀ hε).mp hK
    rw [mul_one_div, div_lt_iff₀ hKR]
    linarith
  -- For every grid index `j < K`, `P n φ` cannot cross `≤ j * δ` and `≥ (j + 1) * δ` i.o.
  have hgrid : ∀ j : ℕ, ∃ N_j : ℕ,
      (∀ n ≥ N_j, (j : R) * δ < P n φ) ∨ (∀ n ≥ N_j, P n φ < ((j + 1 : ℕ) : R) * δ) := by
    intro j
    have hlt : (j : R) * δ < ((j + 1 : ℕ) : R) * δ := by
      push_cast; linarith
    have hno := expr_no_oscillation hW hLI φ hlt hlo (hmem _ _ hlt)
    rw [not_and_or] at hno
    rcases hno with h1 | h2
    · push Not at h1
      obtain ⟨N, hN⟩ := h1
      exact ⟨N, Or.inl hN⟩
    · push Not at h2
      obtain ⟨N, hN⟩ := h2
      exact ⟨N, Or.inr hN⟩
  choose Ngrid hNgrid using hgrid
  let Nmax : ℕ := (Finset.range K).sup Ngrid
  have hN_le : ∀ j < K, Ngrid j ≤ Nmax := fun j hj =>
    Finset.le_sup (f := Ngrid) (Finset.mem_range.mpr hj)
  -- Check whether `∀ j < K, ∀ n ≥ Nmax, j * δ < P n φ`:
  -- Wait: if there is ANY `j < K` with `∀ n ≥ Nmax, P n φ < (j + 1) * δ`, take the LEAST such `j₀`!
  -- Then for `j₀ = 0`, `0 ≤ P n φ < δ`, and for `j₀ > 0`, `(j₀ - 1) * δ < P n φ < (j₀ + 1) * δ`!
  -- If NO `j < K` satisfies `Or.inr`, then for `j = K - 1`, `(K - 1) * δ < P n φ ≤ 1 = K * δ`!
  refine ⟨Nmax, fun m hm n hn => ?_⟩
  by_cases hex : ∃ j < K, ∀ k ≥ Nmax, P k φ < ((j + 1 : ℕ) : R) * δ
  · classical
    have hj₀_spec := Nat.find_spec hex
    have hj₀_lt : Nat.find hex < K := hj₀_spec.1
    have hj₀_hi : ∀ k ≥ Nmax, P k φ < ((Nat.find hex + 1 : ℕ) : R) * δ := hj₀_spec.2
    cases hj₀_eq : Nat.find hex with
    | zero =>
      have hm1 := hP01 m
      have hn1 := hP01 n
      have hm2 := hj₀_hi m hm
      have hn2 := hj₀_hi n hn
      rw [hj₀_eq] at hm2 hn2
      simp only [zero_add, Nat.cast_one, one_mul] at hm2 hn2
      rw [abs_lt]
      constructor <;> linarith
    | succ j =>
      have hj_lt : j < K := by omega
      have hj_not : ¬ (∀ k ≥ Nmax, P k φ < ((j + 1 : ℕ) : R) * δ) := by
        intro h
        exact Nat.find_min hex (by omega : j < Nat.find hex) ⟨hj_lt, h⟩
      have hj_lo : ∀ k ≥ Nmax, (j : R) * δ < P k φ := by
        rcases hNgrid j with hlo' | hhi'
        · exact fun k hk => hlo' k (le_trans (hN_le j hj_lt) hk)
        · exact absurd (fun k hk => hhi' k (le_trans (hN_le j hj_lt) hk)) hj_not
      have hm_lo := hj_lo m hm
      have hn_lo := hj_lo n hn
      have hm_hi := hj₀_hi m hm
      have hn_hi := hj₀_hi n hn
      rw [hj₀_eq] at hm_hi hn_hi
      push_cast at hm_hi hn_hi
      rw [abs_lt]
      constructor <;> linarith
  · push Not at hex
    have hj_lt : K - 1 < K := by omega
    have hj_lo : ∀ k ≥ Nmax, ((K - 1 : ℕ) : R) * δ < P k φ := by
      rcases hNgrid (K - 1) with hlo' | hhi'
      · exact fun k hk => hlo' k (le_trans (hN_le (K - 1) hj_lt) hk)
      · exfalso
        obtain ⟨k, hk, hge⟩ := hex (K - 1) hj_lt
        linarith [hhi' k (le_trans (hN_le (K - 1) hj_lt) hk)]
    have hK1 : ((K - 1 : ℕ) : R) * δ = 1 - δ := by
      have hsub : ((K - 1 : ℕ) : R) = (K : R) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      rw [hsub, sub_mul, one_mul]
      dsimp [δ]
      rw [mul_one_div_cancel (ne_of_gt hKR)]
    have hm_lo := hj_lo m hm
    have hn_lo := hj_lo n hn
    rw [hK1] at hm_lo hn_lo
    have hm_hi := (hP01 m).2
    have hn_hi := (hP01 n).2
    rw [abs_lt]
    constructor <;> linarith

end ContinuousOscillation

/-! ## §3 Continuous Stateful Non-Dogmatism Transducers (`ctsNonDogBuyer` & `ctsNonDogSeller`) -/

section ContinuousNonDogmatism

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Finite sum of `ExpressibleFeature`s `∑ k < m, f k`. -/
def finSumFeat (f : ℕ → ExpressibleFeature Φ R) : ℕ → ExpressibleFeature Φ R
  | 0 => .const 0
  | m + 1 => .add (finSumFeat f m) (f m)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem finSumFeat_rank_le (f : ℕ → ExpressibleFeature Φ R) {m n : ℕ}
    (hf : ∀ k < m, (f k).rank ≤ n) :
    (finSumFeat f m).rank ≤ n := by
  induction m with
  | zero => simp [finSumFeat, ExpressibleFeature.rank]
  | succ m ih =>
    simp only [finSumFeat, ExpressibleFeature.rank, max_le_iff]
    exact ⟨ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)⟩

omit [IsStrictOrderedRing R] in
theorem finSumFeat_eval (f : ℕ → ExpressibleFeature Φ R) (P : Market Φ R) (m : ℕ) :
    (finSumFeat f m).eval P = ∑ k ∈ Finset.range m, (f k).eval P := by
  induction m with
  | zero => simp [finSumFeat, ExpressibleFeature.eval]
  | succ m ih =>
    simp only [finSumFeat, ExpressibleFeature.eval, Finset.sum_range_succ, ih]

/-- Geometric threshold `ndThresh k = 1 / 2^(2k + 1)` for level `k` of the continuous
non-dogmatism transducer. -/
def ndThresh (k : ℕ) : R := 1 / (2 : R) ^ (2 * k + 1)

theorem ndThresh_pos (k : ℕ) : (0 : R) < ndThresh k := by
  unfold ndThresh; positivity

theorem ndThresh_le_half (k : ℕ) : ndThresh (R := R) k ≤ 1 / 2 := by
  unfold ndThresh
  have hpow : (2 : R) ≤ (2 : R) ^ (2 * k + 1) := by
    have h1 : (1 : R) ≤ (2 : R) ^ (2 * k) := one_le_pow₀ (by norm_num : (1 : R) ≤ 2)
    rw [pow_succ]; linarith
  exact one_div_le_one_div_of_le (by norm_num) hpow

theorem two_pow_mul_ndThresh (k : ℕ) :
    (2 : R) ^ k * ndThresh (R := R) k = 1 / (2 : R) ^ (k + 1) := by
  unfold ndThresh
  have h2k : (2 : R) ^ (2 * k + 1) = (2 : R) ^ k * (2 : R) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hne : (2 : R) ^ k ≠ 0 := by positivity
  rw [h2k, mul_one_div, div_mul_eq_div_div, div_self hne]

/-- Partial geometric sum `∑ k < N, 1 / 2^(k + 1) ≤ 1`. -/
theorem sum_inv_two_pow_succ_le_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : R) / (2 : R) ^ (k + 1) ≤ 1 := by
  have heq : ∑ k ∈ Finset.range N, (1 : R) / (2 : R) ^ (k + 1) = 1 - 1 / (2 : R) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (2 : R) ^ (N + 1) = (2 : R) ^ N * 2 := pow_succ 2 N
      have hne : (2 : R) ^ N ≠ 0 := by positivity
      rw [hpow]
      field_simp [hne]
      ring
  rw [heq]
  have hnn : (0 : R) ≤ 1 / (2 : R) ^ N := by positivity
  linarith

/-- Level-`k` continuous buy feature (active on days `n ≥ k`) given current holding `h`. -/
def ndBuyFeat (φ : Φ) (k n : ℕ) (h : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  if k ≤ n then
    .mul (ExpressibleFeature.ctsIndLtFeature (ndThresh k / 2) (.price n φ) (.const (ndThresh k)))
      (ExpressibleFeature.sub (.const 1) h)
  else .const 0

/-- Level-`k` continuous holding feature `h_{k, 0} = 0`, `h_{k, n+1} = h_{k, n} + buy_{k, n}`. -/
def ndHoldFeat (φ : Φ) (k : ℕ) : ℕ → ExpressibleFeature Φ R :=
  causalRecFeature (.const 0) fun n h => .add h (ndBuyFeat φ k n h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ndHoldFeat_rank_le (φ : Φ) (k n : ℕ) : (ndHoldFeat (R := R) φ k n).rank ≤ n := by
  refine causalRecFeature_rank_le (.const 0) _ rfl (fun m prev hprev => ?_) n
  unfold ndBuyFeat
  split_ifs
  · simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
      ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
    omega
  · simp only [ExpressibleFeature.rank, max_le_iff]; omega

/-- Evaluated holding state `h_{k, n}(P) ∈ [0, 1]` for `ctsNonDogBuyer`. -/
def ndHold (P : Market Φ R) (φ : Φ) (k n : ℕ) : R :=
  (ndHoldFeat φ k n).eval P

/-- Evaluated buy volume `buy_{k, n}(P)` for `ctsNonDogBuyer`. -/
def ndBuy (P : Market Φ R) (φ : Φ) (k n : ℕ) : R :=
  if k ≤ n then
    ctsIndLt (ndThresh k / 2) (P n φ) (ndThresh k) * (1 - ndHold P φ k n)
  else 0

theorem ndHold_succ (P : Market Φ R) (φ : Φ) (k n : ℕ) :
    ndHold P φ k (n + 1) = ndHold P φ k n + ndBuy P φ k n := by
  change (ExpressibleFeature.add (ndHoldFeat φ k n)
    (ndBuyFeat φ k n (ndHoldFeat φ k n))).eval P = _
  unfold ndBuy ndBuyFeat ndHold
  split_ifs <;> simp [ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
    ExpressibleFeature.eval_ctsIndLtFeature]

theorem ndHold_bounds (P : Market Φ R) (φ : Φ) (k n : ℕ) :
    0 ≤ ndHold P φ k n ∧ ndHold P φ k n ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    rw [ndHold_succ]
    unfold ndBuy
    split_ifs
    · have h0 : 0 ≤ ctsIndLt (ndThresh (R := R) k / 2) (P n φ) (ndThresh k) := ctsIndGt_nonneg ..
      have h1 : ctsIndLt (ndThresh (R := R) k / 2) (P n φ) (ndThresh k) ≤ 1 := ctsIndGt_le_one ..
      constructor <;> nlinarith
    · simpa using ih

theorem ndBuy_nonneg (P : Market Φ R) (φ : Φ) (k n : ℕ) : 0 ≤ ndBuy P φ k n := by
  unfold ndBuy
  split_ifs
  · exact mul_nonneg (ctsIndGt_nonneg ..) (by linarith [(ndHold_bounds P φ k n).2])
  · exact le_rfl

theorem sum_ndBuy_eq_ndHold (P : Market Φ R) (φ : Φ) (k N : ℕ) :
    ∑ n ∈ Finset.range N, ndBuy P φ k n = ndHold P φ k N := by
  induction N with
  | zero => simp [ndHold, ndHoldFeat, causalRecFeature, ExpressibleFeature.eval]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ndHold_succ]

/-- **Continuous Stateful Non-Dogmatism Buyer (`ctsNonDogBuyer`)**:
100% inside `ExprStrategy Φ R`! On day `n`, places a single order on `φ` summing `2^k * buy_{k, n}`
across levels `k = 0, …, n`, spending at most `∑ 1 / 2^(k+1) ≤ 1` in total across all time! -/
def ctsNonDogBuyer (φ : Φ) : ExprStrategy Φ R where
  day n :=
    ⟨[(φ, finSumFeat
      (fun k => .mul (.const ((2 : R) ^ k)) (ndBuyFeat φ k n (ndHoldFeat φ k n))) (n + 1))]⟩
  causal n := by
    simp only [DayStrategy.rank, List.foldr_cons, List.foldr_nil, max_le_iff]
    refine ⟨finSumFeat_rank_le _ fun k _ => ?_, Nat.zero_le n⟩
    have hr := ndHoldFeat_rank_le (R := R) φ k n
    unfold ndBuyFeat
    split_ifs
    · simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
        ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
      omega
    · simp only [ExpressibleFeature.rank, max_le_iff, Nat.zero_le, and_self]

theorem ctsNonDogBuyer_dayProfit (P : Market Φ R) (eval : World → Φ → R) (φ : Φ)
    (w : World) (n : ℕ) :
    dayProfit P eval ((ctsNonDogBuyer φ).toTrader P) w n =
      (∑ k ∈ Finset.range (n + 1), (2 : R) ^ k * ndBuy P φ k n) * (eval w φ - P n φ) := by
  unfold dayProfit ExprStrategy.toTrader ctsNonDogBuyer DayStrategy.toPortfolio
  simp only [List.foldr_cons, List.foldr_nil, add_zero, portfolioProfit_single, finSumFeat_eval]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold ndBuy ndBuyFeat ndHold
  split_ifs <;> simp [ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
    ExpressibleFeature.eval_ctsIndLtFeature]

theorem ctsNonDogBuyer_worldProfit_eq (P : Market Φ R) (eval : World → Φ → R) (φ : Φ)
    (w : World) (N : ℕ) :
    worldProfit P eval ((ctsNonDogBuyer φ).toTrader P) w N =
      ∑ k ∈ Finset.range (N + 1),
        (2 : R) ^ k * ∑ n ∈ Finset.range (N + 1), ndBuy P φ k n * (eval w φ - P n φ) := by
  unfold worldProfit
  have hday : ∀ n ∈ Finset.range (N + 1),
      dayProfit P eval ((ctsNonDogBuyer φ).toTrader P) w n =
        ∑ k ∈ Finset.range (N + 1), (2 : R) ^ k * (ndBuy P φ k n * (eval w φ - P n φ)) := by
    intro n hn
    have hnN : n < N + 1 := Finset.mem_range.mp hn
    rw [ctsNonDogBuyer_dayProfit, Finset.sum_mul]
    have hsub : Finset.range (n + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ => by ring
    · intro k _ hk_not
      have hgt : ¬ k ≤ n := by
        simp only [Finset.mem_range] at hk_not; omega
      simp [ndBuy, hgt]
  rw [Finset.sum_congr rfl hday, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-- Uniform `-1` downside bound for `ctsNonDogBuyer` in every world with `0 ≤ eval w φ`. -/
theorem ctsNonDogBuyer_profit_ge_neg_one (P : Market Φ R) (eval : World → Φ → R) (φ : Φ)
    (w : World) (hw : 0 ≤ eval w φ) (N : ℕ) :
    -(1 : R) ≤ worldProfit P eval ((ctsNonDogBuyer φ).toTrader P) w N := by
  rw [ctsNonDogBuyer_worldProfit_eq]
  have hlevel : ∀ k,
      -(1 / (2 : R) ^ (k + 1)) ≤
        (2 : R) ^ k * ∑ n ∈ Finset.range (N + 1), ndBuy P φ k n * (eval w φ - P n φ) := by
    intro k
    have hterm : ∀ n, -(ndThresh (R := R) k * ndBuy P φ k n) ≤
        ndBuy P φ k n * (eval w φ - P n φ) := by
      intro n
      by_cases hlt : P n φ < ndThresh k
      · have hnn := ndBuy_nonneg P φ k n
        nlinarith
      · push Not at hlt
        have hz : ndBuy P φ k n = 0 := by
          unfold ndBuy
          split_ifs
          · have h0 : ctsIndLt (ndThresh (R := R) k / 2) (P n φ) (ndThresh k) = 0 :=
              ctsIndGt_eq_zero_of_le (by have := ndThresh_pos (R := R) k; linarith) hlt
            rw [h0, zero_mul]
          · rfl
        rw [hz]; simp
    have hsum : -(ndThresh (R := R) k) ≤
        ∑ n ∈ Finset.range (N + 1), ndBuy P φ k n * (eval w φ - P n φ) := by
      calc -(ndThresh (R := R) k)
          ≤ -(ndThresh (R := R) k * ndHold P φ k (N + 1)) := by
            have h1 := (ndHold_bounds P φ k (N + 1)).2
            have h2 := ndThresh_pos (R := R) k
            nlinarith
        _ = ∑ n ∈ Finset.range (N + 1), -(ndThresh (R := R) k * ndBuy P φ k n) := by
            rw [← sum_ndBuy_eq_ndHold, Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ n ∈ Finset.range (N + 1), ndBuy P φ k n * (eval w φ - P n φ) :=
            Finset.sum_le_sum fun n _ => hterm n
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : R) ≤ (2 : R) ^ k)
    have heq : (2 : R) ^ k * -(ndThresh (R := R) k) = -(1 / (2 : R) ^ (k + 1)) := by
      rw [mul_neg, two_pow_mul_ndThresh]
    linarith
  calc -(1 : R)
      ≤ -(∑ k ∈ Finset.range (N + 1), (1 : R) / (2 : R) ^ (k + 1)) := by
        linarith [sum_inv_two_pow_succ_le_one (R := R) (N + 1)]
    _ = ∑ k ∈ Finset.range (N + 1), -(1 / (2 : R) ^ (k + 1)) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (2 : R) ^ k * ∑ n ∈ Finset.range (N + 1), ndBuy P φ k n * (eval w φ - P n φ) :=
        Finset.sum_le_sum fun k _ => hlevel k

/-- **Continuous Stateful Non-Dogmatism (Strict Positive Floor inside `ExprStrategy`)**:
If `φ` holds (`eval w* φ = 1`) in at least one limit world `w* ∈ W.limit`, then `P n φ` is
eventually bounded strictly away from `0` (`∃ c > 0, ∃ N, ∀ n ≥ N, c ≤ P n φ`)! -/
theorem expr_nonDogmatism_pos [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : Φ)
    (hP_le : ∀ n, P n φ ≤ 1)
    (hlo : ∀ w ∈ W.atDay 0, 0 ≤ eval w φ)
    (hw : ∃ wStar ∈ W.limit, eval wStar φ = 1)
    (hmem : ctsNonDogBuyer φ ∈ E.strategies) :
    ∃ c : R, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c ≤ P n φ := by
  by_contra hno
  push Not at hno
  obtain ⟨wStar, hwStar_lim, hwStar_eq⟩ := hw
  have hmemT : (ctsNonDogBuyer φ).toTrader P ∈ E.toTraderClass P := ⟨ctsNonDogBuyer φ, hmem, rfl⟩
  apply hLI _ hmemT
  refine ⟨⟨1, fun N w hwN =>
    ctsNonDogBuyer_profit_ge_neg_one P eval φ w (hlo w (W.anti (Nat.zero_le N) hwN)) N⟩, ?_⟩
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * B)
  have hthresh_half : (0 : R) < ndThresh (R := R) K / 2 := by
    have := ndThresh_pos (R := R) K; linarith
  obtain ⟨n, hnK, hn_lt⟩ := hno (ndThresh K / 2) hthresh_half K
  refine ⟨n, wStar, W.limit_subset n hwStar_lim, ?_⟩
  rw [ctsNonDogBuyer_worldProfit_eq]
  have hterm_nn : ∀ k ∈ Finset.range (n + 1),
      0 ≤ (2 : R) ^ k * ∑ m ∈ Finset.range (n + 1), ndBuy P φ k m * (eval wStar φ - P m φ) := by
    intro k _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
    exact mul_nonneg (ndBuy_nonneg P φ k m) (by linarith [hP_le m])
  have hK_mem : K ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum hterm_nn hK_mem
  have hK_hold : ndHold P φ K (n + 1) = 1 := by
    rw [ndHold_succ]
    unfold ndBuy
    simp only [hnK, ↓reduceIte]
    have htrig : ctsIndLt (ndThresh (R := R) K / 2) (P n φ) (ndThresh K) = 1 :=
      ctsIndGt_eq_one_of_ge hthresh_half (by linarith)
    rw [htrig, one_mul]
    ring
  have hK_sum : (1 / 2 : R) ≤
      ∑ m ∈ Finset.range (n + 1), ndBuy P φ K m * (eval wStar φ - P m φ) := by
    have hterm : ∀ m, (1 / 2 : R) * ndBuy P φ K m ≤ ndBuy P φ K m * (eval wStar φ - P m φ) := by
      intro m
      by_cases hlt : P m φ < ndThresh K
      · have hnn := ndBuy_nonneg P φ K m
        have hle := ndThresh_le_half (R := R) K
        nlinarith
      · push Not at hlt
        have hz : ndBuy P φ K m = 0 := by
          unfold ndBuy
          split_ifs
          · have h0 : ctsIndLt (ndThresh (R := R) K / 2) (P m φ) (ndThresh K) = 0 :=
              ctsIndGt_eq_zero_of_le hthresh_half hlt
            rw [h0, zero_mul]
          · rfl
        rw [hz]; simp
    calc (1 / 2 : R) = (1 / 2 : R) * ndHold P φ K (n + 1) := by rw [hK_hold, mul_one]
      _ = ∑ m ∈ Finset.range (n + 1), (1 / 2 : R) * ndBuy P φ K m := by
          rw [← sum_ndBuy_eq_ndHold, Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range (n + 1), ndBuy P φ K m * (eval wStar φ - P m φ) :=
          Finset.sum_le_sum fun m _ => hterm m
  have hK_le_pow : (K : R) ≤ (2 : R) ^ K := by
    have hnat : K ≤ 2 ^ K := Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
    exact_mod_cast hnat
  have hK_prof : (2 : R) ^ K * (1 / 2 : R) ≤
      (2 : R) ^ K * ∑ m ∈ Finset.range (n + 1), ndBuy P φ K m * (eval wStar φ - P m φ) :=
    mul_le_mul_of_nonneg_left hK_sum (by positivity)
  linarith

/-- Level-`k` continuous sell feature (active on days `n ≥ k`) given current short-holding `h`. -/
def ndSellFeat (φ : Φ) (k n : ℕ) (h : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  if k ≤ n then
    .mul (ExpressibleFeature.ctsIndGtFeature (ndThresh k / 2) (.price n φ)
        (.const (1 - ndThresh k)))
      (ExpressibleFeature.sub (.const 1) h)
  else .const 0

/-- Level-`k` continuous short-holding feature for `ctsNonDogSeller`. -/
def ndSellHoldFeat (φ : Φ) (k : ℕ) : ℕ → ExpressibleFeature Φ R :=
  causalRecFeature (.const 0) fun n h => .add h (ndSellFeat φ k n h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ndSellHoldFeat_rank_le (φ : Φ) (k n : ℕ) : (ndSellHoldFeat (R := R) φ k n).rank ≤ n := by
  refine causalRecFeature_rank_le (.const 0) _ rfl (fun m prev hprev => ?_) n
  unfold ndSellFeat
  split_ifs
  · simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
      ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
    omega
  · simp only [ExpressibleFeature.rank, max_le_iff]; omega

/-- Evaluated short-holding state for `ctsNonDogSeller`. -/
def ndSellHold (P : Market Φ R) (φ : Φ) (k n : ℕ) : R :=
  (ndSellHoldFeat φ k n).eval P

/-- Evaluated sell volume for `ctsNonDogSeller`. -/
def ndSell (P : Market Φ R) (φ : Φ) (k n : ℕ) : R :=
  if k ≤ n then
    ctsIndGt (ndThresh k / 2) (P n φ) (1 - ndThresh k) * (1 - ndSellHold P φ k n)
  else 0

theorem ndSellHold_succ (P : Market Φ R) (φ : Φ) (k n : ℕ) :
    ndSellHold P φ k (n + 1) = ndSellHold P φ k n + ndSell P φ k n := by
  change (ExpressibleFeature.add (ndSellHoldFeat φ k n)
    (ndSellFeat φ k n (ndSellHoldFeat φ k n))).eval P = _
  unfold ndSell ndSellFeat ndSellHold
  split_ifs <;> simp [ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
    ExpressibleFeature.eval_ctsIndGtFeature]

theorem ndSellHold_bounds (P : Market Φ R) (φ : Φ) (k n : ℕ) :
    0 ≤ ndSellHold P φ k n ∧ ndSellHold P φ k n ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ n ih =>
    rw [ndSellHold_succ]
    unfold ndSell
    split_ifs
    · have h0 := ctsIndGt_nonneg (ndThresh (R := R) k / 2) (P n φ) (1 - ndThresh k)
      have h1 := ctsIndGt_le_one (ndThresh (R := R) k / 2) (P n φ) (1 - ndThresh k)
      constructor <;> nlinarith
    · simpa using ih

theorem ndSell_nonneg (P : Market Φ R) (φ : Φ) (k n : ℕ) : 0 ≤ ndSell P φ k n := by
  unfold ndSell
  split_ifs
  · exact mul_nonneg (ctsIndGt_nonneg _ _ _) (by linarith [(ndSellHold_bounds P φ k n).2])
  · exact le_rfl

theorem sum_ndSell_eq_ndSellHold (P : Market Φ R) (φ : Φ) (k N : ℕ) :
    ∑ n ∈ Finset.range N, ndSell P φ k n = ndSellHold P φ k N := by
  induction N with
  | zero => simp [ndSellHold, ndSellHoldFeat, causalRecFeature, ExpressibleFeature.eval]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ndSellHold_succ]

/-- **Continuous Stateful Non-Dogmatism Seller (`ctsNonDogSeller`)**:
Dual to `ctsNonDogBuyer` inside `ExprStrategy Φ R`! Shorts `∑_{k=0}^n 2^k * sell_{k, n}` shares
of `φ` when `P n φ` approaches `1`. -/
def ctsNonDogSeller (φ : Φ) : ExprStrategy Φ R where
  day n :=
    ⟨[(φ, .mul (.const (-1)) (finSumFeat
      (fun k => .mul (.const ((2 : R) ^ k)) (ndSellFeat φ k n (ndSellHoldFeat φ k n)))
      (n + 1)))]⟩
  causal n := by
    simp only [DayStrategy.rank, List.foldr_cons, List.foldr_nil, ExpressibleFeature.rank,
      max_le_iff]
    refine ⟨⟨Nat.zero_le n, finSumFeat_rank_le _ fun k _ => ?_⟩, Nat.zero_le n⟩
    have hr := ndSellHoldFeat_rank_le (R := R) φ k n
    unfold ndSellFeat
    split_ifs
    · simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
        ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
      omega
    · simp only [ExpressibleFeature.rank, max_le_iff, Nat.zero_le, and_self]

theorem ctsNonDogSeller_dayProfit (P : Market Φ R) (eval : World → Φ → R) (φ : Φ)
    (w : World) (n : ℕ) :
    dayProfit P eval ((ctsNonDogSeller φ).toTrader P) w n =
      (∑ k ∈ Finset.range (n + 1), (2 : R) ^ k * ndSell P φ k n) * (P n φ - eval w φ) := by
  unfold dayProfit ExprStrategy.toTrader ctsNonDogSeller DayStrategy.toPortfolio
  simp only [List.foldr_cons, List.foldr_nil, add_zero, portfolioProfit_single,
    ExpressibleFeature.eval, finSumFeat_eval]
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        (2 : R) ^ k * (ndSellFeat φ k n (ndSellHoldFeat φ k n)).eval P) =
      ∑ k ∈ Finset.range (n + 1), (2 : R) ^ k * ndSell P φ k n := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold ndSell ndSellFeat ndSellHold
    split_ifs <;> simp [ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
      ExpressibleFeature.eval_ctsIndGtFeature]
  rw [hsum]; ring

theorem ctsNonDogSeller_worldProfit_eq (P : Market Φ R) (eval : World → Φ → R) (φ : Φ)
    (w : World) (N : ℕ) :
    worldProfit P eval ((ctsNonDogSeller φ).toTrader P) w N =
      ∑ k ∈ Finset.range (N + 1),
        (2 : R) ^ k * ∑ n ∈ Finset.range (N + 1), ndSell P φ k n * (P n φ - eval w φ) := by
  unfold worldProfit
  have hday : ∀ n ∈ Finset.range (N + 1),
      dayProfit P eval ((ctsNonDogSeller φ).toTrader P) w n =
        ∑ k ∈ Finset.range (N + 1), (2 : R) ^ k * (ndSell P φ k n * (P n φ - eval w φ)) := by
    intro n hn
    have hnN : n < N + 1 := Finset.mem_range.mp hn
    rw [ctsNonDogSeller_dayProfit, Finset.sum_mul]
    have hsub : Finset.range (n + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ => by ring
    · intro k _ hk_not
      have hgt : ¬ k ≤ n := by
        simp only [Finset.mem_range] at hk_not; omega
      simp [ndSell, hgt]
  rw [Finset.sum_congr rfl hday, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-- Uniform `-1` downside bound for `ctsNonDogSeller` in every world with `eval w φ ≤ 1`. -/
theorem ctsNonDogSeller_profit_ge_neg_one (P : Market Φ R) (eval : World → Φ → R) (φ : Φ)
    (w : World) (hw : eval w φ ≤ 1) (N : ℕ) :
    -(1 : R) ≤ worldProfit P eval ((ctsNonDogSeller φ).toTrader P) w N := by
  rw [ctsNonDogSeller_worldProfit_eq]
  have hlevel : ∀ k,
      -(1 / (2 : R) ^ (k + 1)) ≤
        (2 : R) ^ k * ∑ n ∈ Finset.range (N + 1), ndSell P φ k n * (P n φ - eval w φ) := by
    intro k
    have hterm : ∀ n, -(ndThresh (R := R) k * ndSell P φ k n) ≤
        ndSell P φ k n * (P n φ - eval w φ) := by
      intro n
      by_cases hgt : 1 - ndThresh k < P n φ
      · have hnn := ndSell_nonneg P φ k n
        nlinarith
      · push Not at hgt
        have hz : ndSell P φ k n = 0 := by
          unfold ndSell
          split_ifs
          · rw [ctsIndGt_eq_zero_of_le (by have := ndThresh_pos (R := R) k; linarith) hgt, zero_mul]
          · rfl
        rw [hz]; simp
    have hsum : -(ndThresh (R := R) k) ≤
        ∑ n ∈ Finset.range (N + 1), ndSell P φ k n * (P n φ - eval w φ) := by
      calc -(ndThresh (R := R) k)
          ≤ -(ndThresh (R := R) k * ndSellHold P φ k (N + 1)) := by
            have h1 := (ndSellHold_bounds P φ k (N + 1)).2
            have h2 := ndThresh_pos (R := R) k
            nlinarith
        _ = ∑ n ∈ Finset.range (N + 1), -(ndThresh (R := R) k * ndSell P φ k n) := by
            rw [← sum_ndSell_eq_ndSellHold, Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ n ∈ Finset.range (N + 1), ndSell P φ k n * (P n φ - eval w φ) :=
            Finset.sum_le_sum fun n _ => hterm n
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : R) ≤ (2 : R) ^ k)
    have heq : (2 : R) ^ k * -(ndThresh (R := R) k) = -(1 / (2 : R) ^ (k + 1)) := by
      rw [mul_neg, two_pow_mul_ndThresh]
    linarith
  calc -(1 : R)
      ≤ -(∑ k ∈ Finset.range (N + 1), (1 : R) / (2 : R) ^ (k + 1)) := by
        linarith [sum_inv_two_pow_succ_le_one (R := R) (N + 1)]
    _ = ∑ k ∈ Finset.range (N + 1), -(1 / (2 : R) ^ (k + 1)) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (2 : R) ^ k * ∑ n ∈ Finset.range (N + 1), ndSell P φ k n * (P n φ - eval w φ) :=
        Finset.sum_le_sum fun k _ => hlevel k

/-- **Continuous Stateful Non-Dogmatism (Strict Upper Ceiling inside `ExprStrategy`)**:
If `φ` is false (`eval w* φ = 0`) in at least one limit world `w* ∈ W.limit`, then `P n φ` is
eventually bounded strictly below `1` (`∃ c > 0, ∃ N, ∀ n ≥ N, P n φ ≤ 1 - c`)! -/
theorem expr_nonDogmatism_lt_one [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : Φ)
    (hP_nn : ∀ n, 0 ≤ P n φ)
    (hhi : ∀ w ∈ W.atDay 0, eval w φ ≤ 1)
    (hw : ∃ wStar ∈ W.limit, eval wStar φ = 0)
    (hmem : ctsNonDogSeller φ ∈ E.strategies) :
    ∃ c : R, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, P n φ ≤ 1 - c := by
  by_contra hno
  push Not at hno
  obtain ⟨wStar, hwStar_lim, hwStar_eq⟩ := hw
  have hmemT : (ctsNonDogSeller φ).toTrader P ∈ E.toTraderClass P := ⟨ctsNonDogSeller φ, hmem, rfl⟩
  apply hLI _ hmemT
  refine ⟨⟨1, fun N w hwN =>
    ctsNonDogSeller_profit_ge_neg_one P eval φ w (hhi w (W.anti (Nat.zero_le N) hwN)) N⟩, ?_⟩
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * B)
  have hthresh_half : (0 : R) < ndThresh (R := R) K / 2 := by
    have := ndThresh_pos (R := R) K; linarith
  obtain ⟨n, hnK, hn_gt⟩ := hno (ndThresh K / 2) hthresh_half K
  refine ⟨n, wStar, W.limit_subset n hwStar_lim, ?_⟩
  rw [ctsNonDogSeller_worldProfit_eq]
  have hterm_nn : ∀ k ∈ Finset.range (n + 1),
      0 ≤ (2 : R) ^ k * ∑ m ∈ Finset.range (n + 1), ndSell P φ k m * (P m φ - eval wStar φ) := by
    intro k _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
    exact mul_nonneg (ndSell_nonneg P φ k m) (by linarith [hP_nn m])
  have hK_mem : K ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum hterm_nn hK_mem
  have hK_hold : ndSellHold P φ K (n + 1) = 1 := by
    rw [ndSellHold_succ]
    unfold ndSell
    simp only [hnK, ↓reduceIte]
    have htrig : ctsIndGt (ndThresh (R := R) K / 2) (P n φ) (1 - ndThresh K) = 1 :=
      ctsIndGt_eq_one_of_ge hthresh_half (by linarith)
    rw [htrig, one_mul]
    ring
  have hK_sum : (1 / 2 : R) ≤
      ∑ m ∈ Finset.range (n + 1), ndSell P φ K m * (P m φ - eval wStar φ) := by
    have hterm : ∀ m, (1 / 2 : R) * ndSell P φ K m ≤
        ndSell P φ K m * (P m φ - eval wStar φ) := by
      intro m
      by_cases hgt : 1 - ndThresh K < P m φ
      · have hnn := ndSell_nonneg P φ K m
        have hle := ndThresh_le_half (R := R) K
        nlinarith
      · push Not at hgt
        have hz : ndSell P φ K m = 0 := by
          unfold ndSell
          split_ifs
          · rw [ctsIndGt_eq_zero_of_le hthresh_half hgt, zero_mul]
          · rfl
        rw [hz]; simp
    calc (1 / 2 : R) = (1 / 2 : R) * ndSellHold P φ K (n + 1) := by rw [hK_hold, mul_one]
      _ = ∑ m ∈ Finset.range (n + 1), (1 / 2 : R) * ndSell P φ K m := by
          rw [← sum_ndSell_eq_ndSellHold, Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range (n + 1), ndSell P φ K m * (P m φ - eval wStar φ) :=
          Finset.sum_le_sum fun m _ => hterm m
  have hK_le_pow : (K : R) ≤ (2 : R) ^ K := by
    have hnat : K ≤ 2 ^ K := Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
    exact_mod_cast hnat
  have hK_prof : (2 : R) ^ K * (1 / 2 : R) ≤
      (2 : R) ^ K * ∑ m ∈ Finset.range (n + 1), ndSell P φ K m * (P m φ - eval wStar φ) :=
    mul_le_mul_of_nonneg_left hK_sum (by positivity)
  linarith

end ContinuousNonDogmatism

/-! ## §4 Concrete Countable `EfficiencyClass` & Unconditional End-to-End `LIA` Theorems -/

section UnconditionalLIA

variable {Φ World : Type*}

/-- Index type enumerating all linear-ramp short/long strategies, continuous stateful oscillation
strategies, and continuous stateful non-dogmatism buyer/seller strategies over `Φ` and `ℚ`!
Automatically `Countable` whenever `[Countable Φ]`. -/
inductive CoreWitnessIdx (Φ : Type*)
  | linearShort (terms : List (Φ × ℚ)) (bound : ℚ) (ε : ℚ) (t : ℕ)
  | linearLong (terms : List (Φ × ℚ)) (bound : ℚ) (ε : ℚ) (t : ℕ)
  | ctsOsc (φ : Φ) (a b : ℚ)
  | nonDogBuy (φ : Φ)
  | nonDogSell (φ : Φ)

/-- Decode a `CoreWitnessIdx Φ` into an explicit `ExprStrategy Φ ℚ`. -/
def CoreWitnessIdx.toStrategy : CoreWitnessIdx Φ → ExprStrategy Φ ℚ
  | .linearShort terms bound ε t => linearRampShortStrategy terms bound ε t
  | .linearLong terms bound ε t => linearRampLongStrategy terms bound ε t
  | .ctsOsc φ a b => ctsOscStrategy φ a b
  | .nonDogBuy φ => ctsNonDogBuyer φ
  | .nonDogSell φ => ctsNonDogSeller φ

/-- `CoreWitnessIdx Φ` is automatically `Countable` whenever `[Countable Φ]`. -/
instance [Countable Φ] : Countable (CoreWitnessIdx Φ) := by
  let enc : CoreWitnessIdx Φ →
      (List (Φ × ℚ) × ℚ × ℚ × ℕ) ⊕ (List (Φ × ℚ) × ℚ × ℚ × ℕ) ⊕ (Φ × ℚ × ℚ) ⊕ Φ ⊕ Φ
    | .linearShort terms bound ε t => Sum.inl (terms, bound, ε, t)
    | .linearLong terms bound ε t => Sum.inr (Sum.inl (terms, bound, ε, t))
    | .ctsOsc φ a b => Sum.inr (Sum.inr (Sum.inl (φ, a, b)))
    | .nonDogBuy φ => Sum.inr (Sum.inr (Sum.inr (Sum.inl φ)))
    | .nonDogSell φ => Sum.inr (Sum.inr (Sum.inr (Sum.inr φ)))
  refine Function.Injective.countable (f := enc) ?_
  intro x y h
  cases x <;> cases y <;> dsimp [enc] at h <;> first | (cases h; rfl) | cases h

/-- **Concrete Universal Epistemic `EfficiencyClass` (`completeEfficiencyClass`)**:
Contains EVERY rational linear-ramp short/long strategy, EVERY continuous stateful oscillation
strategy, and EVERY continuous stateful non-dogmatism buyer/seller strategy over `[Countable Φ]`! -/
def completeEfficiencyClass [Countable Φ] : EfficiencyClass Φ ℚ where
  strategies := Set.range CoreWitnessIdx.toStrategy
  countable_cover := by
    have hne : Nonempty (CoreWitnessIdx Φ) := ⟨.linearShort [] 0 1 0⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (CoreWitnessIdx Φ)
    refine ⟨fun k => (f k).toStrategy, ?_⟩
    rintro S ⟨idx, rfl⟩
    obtain ⟨k, rfl⟩ := hf idx
    exact ⟨k, rfl⟩

/-- Bundled record of all 10 unconditional epistemic properties satisfied by a rational market `P`
against `completeEfficiencyClass`. -/
structure SatisfiesCompleteLIA (W : WorldStream World) (eval : World → Φ → ℚ)
    (P : Market Φ ℚ) : Prop where
  /-- `[0, 1]`-bounded rational market prices on all days and claims. -/
  unit : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1
  /-- (1a) Linear upper constraint convergence. -/
  linear_le : ∀ (terms : List (Φ × ℚ)) (bound : ℚ) (t : ℕ),
    (∀ n ≥ t, ∀ w ∈ W.atDay n, (terms.map fun p => p.2 * eval w p.1).sum ≤ bound) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, (terms.map fun p => p.2 * P n p.1).sum < bound + ε
  /-- (1b) Linear lower constraint convergence. -/
  linear_ge : ∀ (terms : List (Φ × ℚ)) (bound : ℚ) (t : ℕ),
    (∀ n ≥ t, ∀ w ∈ W.atDay n, bound ≤ (terms.map fun p => p.2 * eval w p.1).sum) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, bound - ε < (terms.map fun p => p.2 * P n p.1).sum
  /-- (2) Provability induction (`eval = 1 ⟹ P n φ → 1`). -/
  provability : ∀ (φ : Φ) (t : ℕ), (∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ = 1) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, 1 - ε < P n φ
  /-- (3) Disproof convergence (`eval = 0 ⟹ P n φ → 0`). -/
  disproof : ∀ (φ : Φ) (t : ℕ), (∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ = 0) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, P n φ < ε
  /-- (4) Negation coherence (`eval φ + eval ψ = 1 ⟹ |P n φ + P n ψ - 1| < ε`). -/
  negation : ∀ (φ ψ : Φ) (t : ℕ), (∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ + eval w ψ = 1) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, |P n φ + P n ψ - 1| < ε
  /-- (5) Entailment monotonicity (`eval φ ≤ eval ψ ⟹ P n φ < P n ψ + ε`). -/
  entailment : ∀ (φ ψ : Φ) (t : ℕ), (∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ ≤ eval w ψ) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, P n φ < P n ψ + ε
  /-- (6) Inclusion-exclusion coherence. -/
  inclusion_exclusion : ∀ (φ ψ χ ω : Φ) (t : ℕ),
    (∀ n ≥ t, ∀ w ∈ W.atDay n, eval w φ + eval w ψ = eval w χ + eval w ω) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, |P n φ + P n ψ - P n χ - P n ω| < ε
  /-- (7) Counterfactual joint-payoff accuracy (`eval joint = u * eval act`). -/
  joint_payoff : ∀ (joint act : Φ) (u : ℚ) (t : ℕ),
    (∀ n ≥ t, ∀ w ∈ W.atDay n, eval w joint = u * eval w act) →
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, |P n joint - u * P n act| < ε
  /-- (8) Cauchy convergence of beliefs over `ℚ` for every claim `φ`. -/
  cauchy : ∀ (φ : Φ) (ε : ℚ), 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |P m φ - P n φ| < ε
  /-- (9) Non-Dogmatism strict positive floor (`∃ w ∈ W.limit, eval w φ = 1`). -/
  nonDogmatism_pos : ∀ (φ : Φ), (∃ w ∈ W.limit, eval w φ = 1) →
    ∃ c : ℚ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c ≤ P n φ
  /-- (10) Non-Dogmatism strict upper ceiling (`∃ w ∈ W.limit, eval w φ = 0`). -/
  nonDogmatism_lt_one : ∀ (φ : Φ), (∃ w ∈ W.limit, eval w φ = 0) →
    ∃ c : ℚ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, P n φ ≤ 1 - c

/-- Any `[0, 1]`-valued Logical Inductor for `completeEfficiencyClass` over a `[0, 1]`-valued
`WorldStream` with nonempty limit satisfies all 10 properties of `SatisfiesCompleteLIA`. -/
theorem satisfiesCompleteLIA_of_isLI [Countable Φ]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    {P : Market Φ ℚ} (hP01 : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hLI : IsLogicalInductorStream W eval ((completeEfficiencyClass (Φ := Φ)).toTraderClass P) P) :
    SatisfiesCompleteLIA W eval P := by
  have hlin_le : ∀ (terms : List (Φ × ℚ)) (bound : ℚ) (t : ℕ),
      (∀ n ≥ t, ∀ w ∈ W.atDay n, (terms.map fun p => p.2 * eval w p.1).sum ≤ bound) →
      ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, (terms.map fun p => p.2 * P n p.1).sum < bound + ε :=
    fun terms bound t hw ε hε =>
      eventually_linear_le_expr hW hLI terms bound t hw hε
        ⟨.linearShort terms bound ε t, rfl⟩
  have hlin_ge : ∀ (terms : List (Φ × ℚ)) (bound : ℚ) (t : ℕ),
      (∀ n ≥ t, ∀ w ∈ W.atDay n, bound ≤ (terms.map fun p => p.2 * eval w p.1).sum) →
      ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, bound - ε < (terms.map fun p => p.2 * P n p.1).sum :=
    fun terms bound t hw ε hε =>
      eventually_linear_ge_expr hW hLI terms bound t hw hε
        ⟨.linearLong terms bound ε t, rfl⟩
  refine ⟨hP01, hlin_le, hlin_ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Provability induction
    intro φ t hw ε hε
    obtain ⟨N, hN⟩ := hlin_ge [(φ, 1)] 1 t (fun n hn w hwn => by simp [hw n hn w hwn]) ε hε
    exact ⟨N, fun n hn => by simpa using hN n hn⟩
  · -- (3) Disproof convergence
    intro φ t hw ε hε
    obtain ⟨N, hN⟩ := hlin_le [(φ, 1)] 0 t (fun n hn w hwn => by simp [hw n hn w hwn]) ε hε
    exact ⟨N, fun n hn => by simpa using hN n hn⟩
  · -- (4) Negation coherence
    intro φ ψ t hw ε hε
    obtain ⟨N₁, hN₁⟩ := hlin_le [(φ, 1), (ψ, 1)] 1 t
      (fun n hn w hwn => by simp [hw n hn w hwn]) ε hε
    obtain ⟨N₂, hN₂⟩ := hlin_ge [(φ, 1), (ψ, 1)] 1 t
      (fun n hn w hwn => by simp [hw n hn w hwn]) ε hε
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    simp only [List.map_cons, List.map_nil, one_mul, List.sum_cons, List.sum_nil, add_zero] at h1 h2
    rw [abs_lt]; constructor <;> linarith
  · -- (5) Entailment monotonicity
    intro φ ψ t hw ε hε
    obtain ⟨N, hN⟩ := hlin_le [(φ, 1), (ψ, -1)] 0 t
      (fun n hn w hwn => by
        simp only [List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
          add_zero]
        linarith [hw n hn w hwn]) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    simp only [List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
      add_zero] at h1
    linarith
  · -- (6) Inclusion-exclusion coherence
    intro φ ψ χ ω t hw ε hε
    let ts : List (Φ × ℚ) := [(φ, 1), (ψ, 1), (χ, -1), (ω, -1)]
    obtain ⟨N₁, hN₁⟩ := hlin_le ts 0 t (fun n hn w hwn => by
      simp only [ts, List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
        add_zero]
      linarith [hw n hn w hwn]) ε hε
    obtain ⟨N₂, hN₂⟩ := hlin_ge ts 0 t (fun n hn w hwn => by
      simp only [ts, List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
        add_zero]
      linarith [hw n hn w hwn]) ε hε
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    simp only [ts, List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
      add_zero] at h1 h2
    rw [abs_lt]; constructor <;> linarith
  · -- (7) Counterfactual joint-payoff accuracy
    intro joint act u t hw ε hε
    let ts : List (Φ × ℚ) := [(joint, 1), (act, -u)]
    obtain ⟨N₁, hN₁⟩ := hlin_le ts 0 t (fun n hn w hwn => by
      simp only [ts, List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
        add_zero]
      linarith [hw n hn w hwn]) ε hε
    obtain ⟨N₂, hN₂⟩ := hlin_ge ts 0 t (fun n hn w hwn => by
      simp only [ts, List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
        add_zero]
      linarith [hw n hn w hwn]) ε hε
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    simp only [ts, List.map_cons, List.map_nil, one_mul, neg_mul, List.sum_cons, List.sum_nil,
      add_zero] at h1 h2
    rw [abs_lt]; constructor <;> linarith
  · -- (8) Cauchy convergence of beliefs over `ℚ`!
    intro φ ε hε
    exact expr_belief_cauchy hW hLI φ (fun n => hP01 n φ)
      (fun w hw => (h01 w hw φ).1) (fun a b _ => ⟨.ctsOsc φ a b, rfl⟩) hε
  · -- (9) Non-Dogmatism strict positive floor!
    intro φ hw
    exact expr_nonDogmatism_pos hLI φ (fun n => (hP01 n φ).2)
      (fun w hw0 => (h01 w hw0 φ).1) hw ⟨.nonDogBuy φ, rfl⟩
  · -- (10) Non-Dogmatism strict upper ceiling!
    intro φ hw
    exact expr_nonDogmatism_lt_one hLI φ (fun n => (hP01 n φ).1)
      (fun w hw0 => (h01 w hw0 φ).2) hw ⟨.nonDogSell φ, rfl⟩

/-- **GENERAL `FiniteProjectionStream` UNCONDITIONAL END-TO-END `LIA` THEOREM OVER `ℚ`**:
For ANY countable claim type `Φ`, ANY `[0, 1]`-valued `WorldStream W` with nonempty limit and a
`FiniteProjectionStream W eval`, there exists a single `[0, 1]`-valued rational market
`P : Market Φ ℚ` that is a Logical Inductor for `completeEfficiencyClass` AND satisfies all 10
properties of `SatisfiesCompleteLIA W eval P`! -/
theorem unconditional_lia_exists_of_finiteProjection [Countable Φ]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (fp : FiniteProjectionStream W eval)
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((completeEfficiencyClass (Φ := Φ)).toTraderClass P) P ∧
      SatisfiesCompleteLIA W eval P := by
  obtain ⟨P, hP01, hLI⟩ := lia_exists_over_rat fp h01 (completeEfficiencyClass (Φ := Φ))
  exact ⟨P, hLI, satisfiesCompleteLIA_of_isLI hW h01 hP01 hLI⟩

/-- **FLAGSHIP UNCONDITIONAL END-TO-END `LIA` THEOREM OVER `ℚ` (Boolean Worlds)**:
For ANY countable claim type `Φ` (`[Countable Φ]`) and ANY Boolean-valued `WorldStream W` with
nonempty limit `W.limit.Nonempty`, there exists a single `[0, 1]`-valued rational market
`P : Market Φ ℚ` that is a Logical Inductor for `completeEfficiencyClass` AND unconditionally
satisfies all 10 epistemic properties (linear upper/lower bounds, provability, disproof, negation,
entailment, inclusion-exclusion, counterfactual joint payoffs, Cauchy belief convergence over `ℚ`,
AND strict eventual Non-Dogmatism floors/ceilings)! -/
theorem unconditional_lia_exists_over_rat [Countable Φ]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (hbool : ∀ w ∈ W.atDay 0, ∀ φ, eval w φ = 0 ∨ eval w φ = 1) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((completeEfficiencyClass (Φ := Φ)).toTraderClass P) P ∧
      SatisfiesCompleteLIA W eval P :=
  unconditional_lia_exists_of_finiteProjection hW (FiniteProjectionStream.ofBoolean hbool)
    fun w hw φ => by rcases hbool w hw φ with h0 | h1 <;> constructor <;> linarith

/-- **UNCONDITIONAL END-TO-END `LIA` THEOREM OVER `ℚ` (Arbitrary Finite `[0, 1]`-Valued Worlds)**:
Covers arbitrary `[Finite World]` `[0, 1]`-valued (non-Boolean!) `WorldStream`s with zero
trader-membership hypotheses! -/
theorem unconditional_lia_exists_finite_worlds [Countable Φ] [Finite World]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((completeEfficiencyClass (Φ := Φ)).toTraderClass P) P ∧
      SatisfiesCompleteLIA W eval P := by
  have _ : Fintype World := Fintype.ofFinite World
  exact unconditional_lia_exists_of_finiteProjection hW
    (FiniteProjectionStream.ofFiniteWorld W eval) h01

end UnconditionalLIA

end Rati.LogicalInduction.Complete
