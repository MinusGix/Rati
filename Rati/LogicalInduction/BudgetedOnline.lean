/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Complete
import Rati.LogicalInduction.Online

/-!
# Generic `ExprStrategy` Budget Combinators & Explicit Finite-Day Mistake-Bound `LIA`

This module implements items **#5** and **#7** of §2.6 of `docs/MODAL_AND_LI_DIRECTIONS.md`,
**100% `ℝ`-free over `ℚ`**:

## Main Results

1. **§1 Generic `ExprStrategy` Budget-Clamping Combinators (`lossBudgeted` & `worldBudgeted`, #5)**:
   * `ExpressibleFeature.min`, `worstDayLossFeat`, and the universal scale formula
     `budgetScaleFeat rem L := min 1 (rem * safeInv (2 * L))` (built purely from
     `ExpressibleFeature` primitives!).
   * Proves `budgetScale_mul_le_half`: for EVERY `rem > 0` and EVERY `L ≥ 0`,
     `budgetScale rem L * L ≤ rem / 2`, AND `budgetScale_eq_one`: whenever `1 ≤ rem` and
     `2 * L ≤ rem`, `budgetScale rem L = 1` (ZERO damping!).
   * **`ExprStrategy.lossBudgeted B S`**: wraps ANY `ExprStrategy Φ R` (even with infinite/unbounded
     claim support across days!) into an `ExprStrategy` with **automatic `-B` downside safety in
     EVERY `[0, 1]`-valued world** (`lossBudgeted_profit_gt_neg`) and exact identity
     `lossBudgeted_eq_self` whenever cumulative worst-case loss stays within `B - max 1 (2 * L)`.
   * **`worldBudgeted vals B S`**: tracks any finite list of valuations `vals : List (Φ → R)`
     natively inside `ExpressibleFeature`, proving **automatic `-B` downside safety in EVERY
     tracked world** (`worldBudgeted_profit_gt_neg`) and exact identity `worldBudgeted_eq_self`
     whenever cumulative wealth stays `≥ max 1 (2 * max 0 (-dayProfit))`!

2. **§2 Explicit Finite-Day Mistake-Bound Logical Induction (`Online.lean` → `Complete.lean`, #7)**:
   * Executable continuous linear-ramp strategy `execLinearShort` (`ExecPortfolio Φ ℚ`) with
     explicit single-day profit bound `abs_execProfit_execLinearShort_le` and guaranteed `≥ ε`
     profit on every violation day (`execLinearShort_nonneg_and_violation`).
   * **`blackwellMarket_linear_mistake_bound`**: parameter-free (`η`-free, anytime!) explicit
     finite-day mistake bound for `blackwellMarket`:
     `((badDays T).card : ℚ)^2 * ε^2 ≤ T * |World| * (termsL1 terms)^2`, yielding an explicit
     computable `O(|World| * (termsL1 terms)^2 / (ε^2 * δ^2))` horizon for mistake frequency `≤ δ`!
   * **`blackwellMarket_multi_constraint_mistake_bound`**: simultaneous finite-day mistake bound
     across a finite bank of `k` valid linear constraints!
   * **`mwuMarket_linear_mistake_bound`** & **`mwuMarket_provability_mistake_bound`**: logarithmic
     in `|World| ≤ 2 ^ K` explicit finite-day mistake bounds for `mwuMarket` (`O(M * √(K / T) / ε)`
     violation fraction over `ℚ`), ZERO Sperner grids and 100% executable!
-/

namespace Rati.LogicalInduction.BudgetedOnline

open scoped BigOperators
open Rati.Math Rati.LogicalInduction Rati.LogicalInduction.Complete Rati.LogicalInduction.Online

/-! ## §1 Generic `ExprStrategy` Budget Combinators (`lossBudgeted` & `worldBudgeted`) -/

section GenericBudgetCombinators

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Minimum of two `ExpressibleFeature`s via `min a b = -max (-a) (-b)`. -/
def minFeat (f g : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  .mul (.const (-1)) (.max (.mul (.const (-1)) f) (.mul (.const (-1)) g))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem minFeat_rank (f g : ExpressibleFeature Φ R) :
    (minFeat f g).rank = max f.rank g.rank := by
  simp [minFeat, ExpressibleFeature.rank]

theorem minFeat_eval (P : Market Φ R) (f g : ExpressibleFeature Φ R) :
    (minFeat f g).eval P = min (f.eval P) (g.eval P) := by
  simp only [minFeat, ExpressibleFeature.eval]
  rcases le_total (f.eval P) (g.eval P) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Universal smooth budget-damping scale factor `budgetScale rem L = min 1 (rem / max 1 (2 * L))`.
-/
def budgetScale (rem L : R) : R :=
  min 1 (rem * (1 / max 1 (2 * L)))

/-- `ExpressibleFeature` realization of `budgetScale rem L`. -/
def budgetScaleFeat (rem L : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  minFeat (.const 1) (.mul rem (.safeInv (.mul (.const 2) L)))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem budgetScaleFeat_rank_le (rem L : ExpressibleFeature Φ R) {n : ℕ}
    (hrem : rem.rank ≤ n) (hL : L.rank ≤ n) :
    (budgetScaleFeat rem L).rank ≤ n := by
  simp only [budgetScaleFeat, minFeat_rank, ExpressibleFeature.rank, max_le_iff]
  omega

theorem budgetScaleFeat_eval (P : Market Φ R) (rem L : ExpressibleFeature Φ R) :
    (budgetScaleFeat rem L).eval P = budgetScale (rem.eval P) (L.eval P) := by
  simp [budgetScaleFeat, minFeat_eval, ExpressibleFeature.eval, budgetScale]

/-- `budgetScale rem L` always lies in `(0, 1]` whenever `0 < rem`. -/
theorem budgetScale_pos_le_one {rem L : R} (hrem : 0 < rem) :
    0 < budgetScale rem L ∧ budgetScale rem L ≤ 1 := by
  unfold budgetScale
  have hden : (0 : R) < max 1 (2 * L) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  exact ⟨lt_min zero_lt_one (mul_pos hrem (div_pos zero_lt_one hden)), min_le_left _ _⟩

/-- **Universal Half-Budget Safety**: for EVERY `rem > 0` and EVERY `L ≥ 0`,
`budgetScale rem L * L ≤ rem / 2`! -/
theorem budgetScale_mul_le_half {rem L : R} (hrem : 0 < rem) (hL : 0 ≤ L) :
    budgetScale rem L * L ≤ rem / 2 := by
  unfold budgetScale
  have hden : (0 : R) < max 1 (2 * L) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h1 : min 1 (rem * (1 / max 1 (2 * L))) ≤ rem * (1 / max 1 (2 * L)) := min_le_right _ _
  have h2 : min 1 (rem * (1 / max 1 (2 * L))) * L ≤ (rem * (1 / max 1 (2 * L))) * L :=
    mul_le_mul_of_nonneg_right h1 hL
  rcases le_total 1 (2 * L) with h2L | h2L
  · rw [max_eq_right h2L] at h2 ⊢
    have hL_pos : 0 < L := by linarith
    have heq : rem * (1 / (2 * L)) * L = rem / 2 := by
      field_simp [ne_of_gt hL_pos]
    linarith
  · rw [max_eq_left h2L, div_one, mul_one] at h2 ⊢
    nlinarith

/-- **Zero-Damping Fidelity**: whenever `1 ≤ rem` and `2 * L ≤ rem`, `budgetScale rem L = 1`! -/
theorem budgetScale_eq_one {rem L : R} (hrem1 : 1 ≤ rem) (h2L : 2 * L ≤ rem) :
    budgetScale rem L = 1 := by
  unfold budgetScale
  have hden : (0 : R) < max 1 (2 * L) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hmax_le : max 1 (2 * L) ≤ rem := max_le hrem1 h2L
  have hge1 : 1 ≤ rem * (1 / max 1 (2 * L)) := by
    rw [mul_one_div, one_le_div hden]
    exact hmax_le
  exact min_eq_left hge1

/-! ### Combinator 1: Universal Worst-Case-Loss Budgeter (`ExprStrategy.lossBudgeted`) -/

/-- Exact worst-case single-day loss feature across ALL `[0, 1]`-valued worlds for a `DayStrategy`
on day `n`: `∑ (φ, q) ∈ orders, (max 0 q * P n φ + max 0 (-q) * (1 - P n φ))`. -/
def worstDayLossFeat (n : ℕ) (s : DayStrategy Φ R) : ExpressibleFeature Φ R :=
  s.orders.foldr
    (fun p acc =>
      .add (.add (.mul (.max (.const 0) p.2) (.price n p.1))
        (.mul (.max (.const 0) (.mul (.const (-1)) p.2))
          (ExpressibleFeature.sub (.const 1) (.price n p.1)))) acc)
    (.const 0)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem worstDayLossFeat_rank_le (n : ℕ) (s : DayStrategy Φ R) (hs : s.rank ≤ n) :
    (worstDayLossFeat n s).rank ≤ n := by
  rcases s with ⟨o⟩
  unfold DayStrategy.rank at hs
  unfold worstDayLossFeat
  induction o with
  | nil => simp [ExpressibleFeature.rank]
  | cons p ps ih =>
    simp only [List.foldr_cons, ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
      max_le_iff] at hs ⊢
    exact ⟨⟨⟨⟨Nat.zero_le n, hs.1⟩, le_rfl⟩,
      ⟨⟨Nat.zero_le n, ⟨Nat.zero_le n, hs.1⟩⟩, ⟨Nat.zero_le n, le_rfl⟩⟩⟩, ih hs.2⟩

theorem worstDayLossFeat_nonneg (P : Market Φ R) (n : ℕ) (s : DayStrategy Φ R)
    (hP01 : ∀ φ, 0 ≤ P n φ ∧ P n φ ≤ 1) :
    0 ≤ (worstDayLossFeat n s).eval P := by
  rcases s with ⟨o⟩
  unfold worstDayLossFeat
  induction o with
  | nil => simp [ExpressibleFeature.eval]
  | cons p ps ih =>
    simp only [List.foldr_cons, ExpressibleFeature.eval, ExpressibleFeature.eval_sub]
    have h1 : 0 ≤ max 0 (p.2.eval P) * P n p.1 :=
      mul_nonneg (le_max_left 0 _) (hP01 p.1).1
    have h2 : 0 ≤ max 0 (-1 * p.2.eval P) * (1 - P n p.1) :=
      mul_nonneg (le_max_left 0 _) (by linarith [(hP01 p.1).2])
    linarith

/-- For EVERY `[0, 1]`-valued world `w`, `-(worstDayLossFeat n s).eval P ≤ portfolioProfit`. -/
theorem neg_worstDayLossFeat_le_profit (P : Market Φ R) (eval : World → Φ → R)
    (n : ℕ) (s : DayStrategy Φ R) (w : World)
    (hw01 : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    -((worstDayLossFeat n s).eval P) ≤ portfolioProfit P eval (s.toPortfolio P) w n := by
  rcases s with ⟨o⟩
  unfold worstDayLossFeat DayStrategy.toPortfolio
  induction o with
  | nil => simp [ExpressibleFeature.eval, portfolioProfit]
  | cons p ps ih =>
    simp only [List.foldr_cons, ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
      portfolioProfit_add, portfolioProfit_single]
    have hsingle :
        -(max 0 (p.2.eval P) * P n p.1 + max 0 (-1 * p.2.eval P) * (1 - P n p.1)) ≤
        p.2.eval P * (eval w p.1 - P n p.1) := by
      have hw := hw01 p.1
      rcases le_total 0 (p.2.eval P) with hq | hq
      · rw [max_eq_right hq, max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_left hq, max_eq_right (by linarith)]
        nlinarith
    linarith

/-- Causal remaining-loss-budget feature `rem_0 = B`, `rem_{n+1} = rem_n - α_n * L_n`. -/
def lossBudgetRemFeat (B : R) (S : ExprStrategy Φ R) : ℕ → ExpressibleFeature Φ R :=
  causalRecFeature (.const B) fun n rem =>
    let L := worstDayLossFeat n (S.day n)
    ExpressibleFeature.sub rem (.mul (budgetScaleFeat rem L) L)

theorem lossBudgetRemFeat_rank_le (B : R) (S : ExprStrategy Φ R) (n : ℕ) :
    (lossBudgetRemFeat B S n).rank ≤ n := by
  refine causalRecFeature_rank_le (.const B) _ rfl (fun k prev hprev => ?_) n
  have hL : (worstDayLossFeat k (S.day k)).rank ≤ k :=
    worstDayLossFeat_rank_le k (S.day k) (S.causal k)
  have hsc := budgetScaleFeat_rank_le prev (worstDayLossFeat k (S.day k)) hprev hL
  simp only [ExpressibleFeature.rank_sub, ExpressibleFeature.rank, max_le_iff]
  omega

/-- **Generic Universal Loss-Budgeted `ExprStrategy` Combinator (`lossBudgeted`)**:
Wraps ANY `ExprStrategy Φ R` (even with arbitrary infinite claim support across days!) into a
causal `ExprStrategy Φ R` guaranteed to never lose more than `B` in ANY `[0, 1]`-valued world! -/
def lossBudgeted (B : R) (S : ExprStrategy Φ R) : ExprStrategy Φ R where
  day n :=
    let rem := lossBudgetRemFeat B S n
    let L := worstDayLossFeat n (S.day n)
    (S.day n).scale (budgetScaleFeat rem L)
  causal n :=
    DayStrategy.rank_scale_le _ (S.day n)
      (budgetScaleFeat_rank_le _ _ (lossBudgetRemFeat_rank_le B S n)
        (worstDayLossFeat_rank_le n (S.day n) (S.causal n)))
      (S.causal n)

/-- Evaluated remaining budget `rem_n > 0` for `lossBudgeted`. -/
theorem lossBudgetRem_pos (B : R) (hB : 0 < B) (S : ExprStrategy Φ R) (P : Market Φ R)
    (hP01 : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1) (n : ℕ) :
    0 < (lossBudgetRemFeat B S n).eval P := by
  induction n with
  | zero => exact hB
  | succ n ih =>
    change (ExpressibleFeature.sub (lossBudgetRemFeat B S n)
      (.mul (budgetScaleFeat (lossBudgetRemFeat B S n) (worstDayLossFeat n (S.day n)))
        (worstDayLossFeat n (S.day n)))).eval P > 0
    simp only [ExpressibleFeature.eval_sub, ExpressibleFeature.eval, budgetScaleFeat_eval]
    have hL_nn := worstDayLossFeat_nonneg P n (S.day n) (hP01 n)
    have hhalf := budgetScale_mul_le_half ih hL_nn
    linarith

/-- **Universal `-B` Downside Safety of `lossBudgeted`**:
For ANY `ExprStrategy S`, ANY `B > 0`, ANY `[0, 1]`-valued market `P`, ANY `[0, 1]`-valued world
`w`, and EVERY horizon `N`, `worldProfit P eval ((lossBudgeted B S).toTrader P) w N > -B`! -/
theorem lossBudgeted_profit_gt_neg (B : R) (hB : 0 < B) (S : ExprStrategy Φ R)
    (P : Market Φ R) (hP01 : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1)
    (eval : World → Φ → R) (w : World) (hw01 : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) (N : ℕ) :
    -B < worldProfit P eval ((lossBudgeted B S).toTrader P) w N := by
  have hstep : ∀ n : ℕ,
      (lossBudgetRemFeat B S (n + 1)).eval P - (lossBudgetRemFeat B S n).eval P ≤
        dayProfit P eval ((lossBudgeted B S).toTrader P) w n := by
    intro n
    have hrem_pos := lossBudgetRem_pos B hB S P hP01 n
    have hsc_pos := (budgetScale_pos_le_one (L := (worstDayLossFeat n (S.day n)).eval P) hrem_pos).1
    have hrem_succ : (lossBudgetRemFeat B S (n + 1)).eval P =
        (lossBudgetRemFeat B S n).eval P -
          budgetScale ((lossBudgetRemFeat B S n).eval P) ((worstDayLossFeat n (S.day n)).eval P) *
            (worstDayLossFeat n (S.day n)).eval P := by
      change (ExpressibleFeature.sub (lossBudgetRemFeat B S n)
        (.mul (budgetScaleFeat (lossBudgetRemFeat B S n) (worstDayLossFeat n (S.day n)))
          (worstDayLossFeat n (S.day n)))).eval P = _
      simp only [ExpressibleFeature.eval_sub, ExpressibleFeature.eval, budgetScaleFeat_eval]
    have hdp : dayProfit P eval ((lossBudgeted B S).toTrader P) w n =
        budgetScale ((lossBudgetRemFeat B S n).eval P) ((worstDayLossFeat n (S.day n)).eval P) *
          dayProfit P eval (S.toTrader P) w n := by
      unfold dayProfit ExprStrategy.toTrader lossBudgeted
      rw [DayStrategy.toPortfolio_scale, portfolioProfit_smul, budgetScaleFeat_eval]
    have hloss := neg_worstDayLossFeat_le_profit P eval n (S.day n) w hw01
    rw [hrem_succ, hdp]
    have hmul := mul_le_mul_of_nonneg_left hloss hsc_pos.le
    unfold dayProfit ExprStrategy.toTrader
    linarith
  have htele : (lossBudgetRemFeat B S (N + 1)).eval P - B ≤
      worldProfit P eval ((lossBudgeted B S).toTrader P) w N := by
    have hsum_tele : ∑ n ∈ Finset.range (N + 1),
        ((lossBudgetRemFeat B S (n + 1)).eval P - (lossBudgetRemFeat B S n).eval P) =
        (lossBudgetRemFeat B S (N + 1)).eval P - B := by
      induction N with
      | zero => simp [lossBudgetRemFeat, causalRecFeature, ExpressibleFeature.eval]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]; ring
    rw [← hsum_tele]
    exact Finset.sum_le_sum fun n _ => hstep n
  have hpos := lossBudgetRem_pos B hB S P hP01 (N + 1)
  linarith

/-- **Zero-Damping Fidelity of `lossBudgeted`**:
If `S`'s cumulative worst-case loss never exceeds `B - max 1 (2 * L_n)` (e.g., total worst-case
loss `≤ M` and `B ≥ 3 * M + 1`), then `lossBudgeted B S` executes `S` **IDENTICALLY** (`α_n = 1`
on every day `n`)! -/
theorem lossBudgeted_eq_self (B : R) (S : ExprStrategy Φ R) (P : Market Φ R)
    (hsafe : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (worstDayLossFeat k (S.day k)).eval P) +
        max 1 (2 * (worstDayLossFeat n (S.day n)).eval P) ≤ B) :
    ∀ n : ℕ, (lossBudgeted B S).toTrader P n = S.toTrader P n := by
  have hinv : ∀ n : ℕ,
      (lossBudgetRemFeat B S n).eval P =
        B - ∑ k ∈ Finset.range n, (worstDayLossFeat k (S.day k)).eval P := by
    intro n
    induction n with
    | zero => simp [lossBudgetRemFeat, causalRecFeature, ExpressibleFeature.eval]
    | succ n ih =>
      have hrem_ge : max 1 (2 * (worstDayLossFeat n (S.day n)).eval P) ≤
          (lossBudgetRemFeat B S n).eval P := by
        rw [ih]; linarith [hsafe n]
      have hsc1 : budgetScale ((lossBudgetRemFeat B S n).eval P)
          ((worstDayLossFeat n (S.day n)).eval P) = 1 :=
        budgetScale_eq_one (le_trans (le_max_left 1 _) hrem_ge)
          (le_trans (le_max_right 1 _) hrem_ge)
      change (ExpressibleFeature.sub (lossBudgetRemFeat B S n)
        (.mul (budgetScaleFeat (lossBudgetRemFeat B S n) (worstDayLossFeat n (S.day n)))
          (worstDayLossFeat n (S.day n)))).eval P = _
      rw [ExpressibleFeature.eval_sub, ExpressibleFeature.eval, budgetScaleFeat_eval,
        hsc1, one_mul, Finset.sum_range_succ, ih]
      ring
  intro n
  have hrem_ge : max 1 (2 * (worstDayLossFeat n (S.day n)).eval P) ≤
      (lossBudgetRemFeat B S n).eval P := by
    rw [hinv n]; linarith [hsafe n]
  have hsc1 : budgetScale ((lossBudgetRemFeat B S n).eval P)
      ((worstDayLossFeat n (S.day n)).eval P) = 1 :=
    budgetScale_eq_one (le_trans (le_max_left 1 _) hrem_ge)
      (le_trans (le_max_right 1 _) hrem_ge)
  unfold ExprStrategy.toTrader lossBudgeted
  rw [DayStrategy.toPortfolio_scale, budgetScaleFeat_eval, hsc1, one_smul]

/-! ### Combinator 2: Exact Finite-World Boolean Budgeter (`ExprStrategy.worldBudgeted`) -/

/-- Exact day-`n` profit feature of a `DayStrategy s` in a fixed valuation `val : Φ → R`. -/
def dayProfitFeat (val : Φ → R) (n : ℕ) (s : DayStrategy Φ R) : ExpressibleFeature Φ R :=
  s.orders.foldr
    (fun p acc => .add (.mul p.2 (ExpressibleFeature.sub (.const (val p.1)) (.price n p.1))) acc)
    (.const 0)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem dayProfitFeat_rank_le (val : Φ → R) (n : ℕ) (s : DayStrategy Φ R) (hs : s.rank ≤ n) :
    (dayProfitFeat val n s).rank ≤ n := by
  rcases s with ⟨o⟩
  unfold DayStrategy.rank at hs
  unfold dayProfitFeat
  induction o with
  | nil => simp [ExpressibleFeature.rank]
  | cons p ps ih =>
    simp only [List.foldr_cons, ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
      max_le_iff] at hs ⊢
    exact ⟨⟨hs.1, ⟨Nat.zero_le n, le_rfl⟩⟩, ih hs.2⟩

omit [IsStrictOrderedRing R] in
theorem dayProfitFeat_eval (val : Φ → R) (P : Market Φ R) (n : ℕ) (s : DayStrategy Φ R) :
    (dayProfitFeat val n s).eval P =
      portfolioProfit P (fun (_ : Unit) φ => val φ) (s.toPortfolio P) () n := by
  rcases s with ⟨o⟩
  unfold dayProfitFeat DayStrategy.toPortfolio
  induction o with
  | nil => simp [ExpressibleFeature.eval, portfolioProfit]
  | cons p ps ih =>
    simp only [List.foldr_cons, ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
      portfolioProfit_add, portfolioProfit_single, ih]

/-- Minimum of a list of `ExpressibleFeature`s (defaulting to `.const 1` on `[]`). -/
def listMinFeat : List (ExpressibleFeature Φ R) → ExpressibleFeature Φ R
  | [] => .const 1
  | f :: fs => minFeat f (listMinFeat fs)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem listMinFeat_rank_le (ls : List (ExpressibleFeature Φ R)) {n : ℕ}
    (hls : ∀ f ∈ ls, f.rank ≤ n) :
    (listMinFeat ls).rank ≤ n := by
  induction ls with
  | nil => simp [listMinFeat, ExpressibleFeature.rank]
  | cons f fs ih =>
    simp only [listMinFeat, minFeat_rank, max_le_iff]
    exact ⟨hls f List.mem_cons_self, ih fun g hg => hls g (List.mem_cons_of_mem _ hg)⟩

theorem listMinFeat_eval_le (P : Market Φ R) (ls : List (ExpressibleFeature Φ R)) :
    (listMinFeat ls).eval P ≤ 1 ∧ ∀ f ∈ ls, (listMinFeat ls).eval P ≤ f.eval P := by
  induction ls with
  | nil => simp [listMinFeat, ExpressibleFeature.eval]
  | cons f fs ih =>
    simp only [listMinFeat, minFeat_eval]
    refine ⟨le_trans (min_le_right _ _) ih.1, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih.2 g hg')

theorem listMinFeat_eval_pos (P : Market Φ R) (ls : List (ExpressibleFeature Φ R))
    (hpos : ∀ f ∈ ls, 0 < f.eval P) :
    0 < (listMinFeat ls).eval P := by
  induction ls with
  | nil => simp [listMinFeat, ExpressibleFeature.eval]
  | cons f fs ih =>
    simp only [listMinFeat, minFeat_eval]
    exact lt_min (hpos f List.mem_cons_self) (ih fun g hg => hpos g (List.mem_cons_of_mem _ hg))

theorem listMinFeat_eval_eq_one (P : Market Φ R) (ls : List (ExpressibleFeature Φ R))
    (h1 : ∀ f ∈ ls, f.eval P = 1) :
    (listMinFeat ls).eval P = 1 := by
  induction ls with
  | nil => simp [listMinFeat, ExpressibleFeature.eval]
  | cons f fs ih =>
    simp only [listMinFeat, minFeat_eval, h1 f List.mem_cons_self,
      ih fun g hg => h1 g (List.mem_cons_of_mem _ hg), min_self]

/-- Mutually tracked wealth features `W_n(v) = B + worldProfit(v, n)` for a finite list of tracked
valuations `vals : List (Φ → R)`. -/
def worldBudgetWealthFeat (vals : List (Φ → R)) (B : R) (S : ExprStrategy Φ R) :
    ℕ → List (ExpressibleFeature Φ R)
  | 0 => vals.map fun _ => .const B
  | n + 1 =>
    let prev := worldBudgetWealthFeat vals B S n
    let pairs := vals.zip prev
    let α := listMinFeat (pairs.map fun p =>
      budgetScaleFeat p.2 (.max (.const 0) (.mul (.const (-1)) (dayProfitFeat p.1 n (S.day n)))))
    pairs.map fun p => .add p.2 (.mul α (dayProfitFeat p.1 n (S.day n)))

/-- Day-`n` scale feature `α_n ∈ (0, 1]` of `worldBudgeted`. -/
def worldBudgetScaleFeat (vals : List (Φ → R)) (B : R) (S : ExprStrategy Φ R) (n : ℕ) :
    ExpressibleFeature Φ R :=
  let pairs := vals.zip (worldBudgetWealthFeat vals B S n)
  listMinFeat (pairs.map fun p =>
    budgetScaleFeat p.2 (.max (.const 0) (.mul (.const (-1)) (dayProfitFeat p.1 n (S.day n)))))

theorem worldBudgetWealthFeat_length_and_rank (vals : List (Φ → R)) (B : R)
    (S : ExprStrategy Φ R) (n : ℕ) :
    (worldBudgetWealthFeat vals B S n).length = vals.length ∧
    ∀ f ∈ worldBudgetWealthFeat vals B S n, f.rank ≤ n := by
  induction n with
  | zero =>
    refine ⟨by simp [worldBudgetWealthFeat], fun f hf => ?_⟩
    rcases List.mem_map.mp hf with ⟨_, _, rfl⟩
    simp [ExpressibleFeature.rank]
  | succ n ih =>
    rcases ih with ⟨hlen, hrank⟩
    have hα_rank : (worldBudgetScaleFeat vals B S n).rank ≤ n := by
      unfold worldBudgetScaleFeat
      refine listMinFeat_rank_le _ fun g hg => ?_
      rcases List.mem_map.mp hg with ⟨⟨v, w⟩, hmem, rfl⟩
      have hw_mem : w ∈ worldBudgetWealthFeat vals B S n := (List.of_mem_zip hmem).2
      have hdp := dayProfitFeat_rank_le v n (S.day n) (S.causal n)
      refine budgetScaleFeat_rank_le w _ (hrank w hw_mem) ?_
      simp only [ExpressibleFeature.rank, max_le_iff]; omega
    constructor
    · simp [worldBudgetWealthFeat, hlen]
    · intro f hf
      rcases List.mem_map.mp hf with ⟨⟨v, w⟩, hmem, rfl⟩
      have hw_mem : w ∈ worldBudgetWealthFeat vals B S n := (List.of_mem_zip hmem).2
      have hw_r := hrank w hw_mem
      have hdp := dayProfitFeat_rank_le v n (S.day n) (S.causal n)
      change max w.rank (max (worldBudgetScaleFeat vals B S n).rank
        (dayProfitFeat v n (S.day n)).rank) ≤ n + 1
      omega

/-- **Exact Finite-World `ExprStrategy` Budget Combinator (`worldBudgeted`)**:
Tracks exact cumulative wealth `W_n(v) = B + worldProfit(v, n)` for every valuation `v ∈ vals`
natively inside `ExpressibleFeature`, clamping day-`n` orders by `α_n ∈ (0, 1]` so that NO tracked
world ever drops to `-B` while ANY safe strategy runs with `α_n = 1` identically! -/
def worldBudgeted (vals : List (Φ → R)) (B : R) (S : ExprStrategy Φ R) : ExprStrategy Φ R where
  day n := (S.day n).scale (worldBudgetScaleFeat vals B S n)
  causal n := by
    have hα_rank : (worldBudgetScaleFeat vals B S n).rank ≤ n := by
      have hrank := (worldBudgetWealthFeat_length_and_rank vals B S n).2
      unfold worldBudgetScaleFeat
      refine listMinFeat_rank_le _ fun g hg => ?_
      rcases List.mem_map.mp hg with ⟨⟨v, w⟩, hmem, rfl⟩
      have hw_mem : w ∈ worldBudgetWealthFeat vals B S n := (List.of_mem_zip hmem).2
      have hdp := dayProfitFeat_rank_le v n (S.day n) (S.causal n)
      refine budgetScaleFeat_rank_le w _ (hrank w hw_mem) ?_
      simp only [ExpressibleFeature.rank, max_le_iff]; omega
    exact DayStrategy.rank_scale_le _ (S.day n) hα_rank (S.causal n)

/-- Core invariant of `worldBudgeted`: for EVERY tracked valuation `v` at index `k < vals.length`,
`W_n(v) > 0` AND `W_n(v) = B + ∑_{t < n} dayProfit((worldBudgeted vals B S), v, t)`! -/
theorem worldBudgeted_wealth_invariant (vals : List (Φ → R)) (B : R) (hB : 0 < B)
    (S : ExprStrategy Φ R) (P : Market Φ R) (n : ℕ) :
    ∀ (k : ℕ) (hk : k < vals.length),
      let hk' : k < (worldBudgetWealthFeat vals B S n).length := by
        rw [(worldBudgetWealthFeat_length_and_rank vals B S n).1]; exact hk
      0 < ((worldBudgetWealthFeat vals B S n)[k]'hk').eval P ∧
      ((worldBudgetWealthFeat vals B S n)[k]'hk').eval P =
        B + ∑ t ∈ Finset.range n,
          dayProfit P (fun (_ : Unit) φ => (vals[k]'hk) φ)
            ((worldBudgeted vals B S).toTrader P) () t := by
  induction n with
  | zero =>
    intro k hk
    simp [worldBudgetWealthFeat, ExpressibleFeature.eval, hB]
  | succ n ih =>
    have hlen_n := (worldBudgetWealthFeat_length_and_rank vals B S n).1
    have hα_pos : 0 < (worldBudgetScaleFeat vals B S n).eval P := by
      unfold worldBudgetScaleFeat
      refine listMinFeat_eval_pos P _ fun g hg => ?_
      rcases List.mem_map.mp hg with ⟨⟨v, w⟩, hmem, rfl⟩
      rw [budgetScaleFeat_eval]
      obtain ⟨j, hj_zip, hpair⟩ := List.getElem_of_mem hmem
      have hj_vals : j < vals.length := by
        rw [List.length_zip, hlen_n, min_self] at hj_zip; exact hj_zip
      have hw_eq : w = (worldBudgetWealthFeat vals B S n)[j]'(by rw [hlen_n]; exact hj_vals) := by
        have h1 := congrArg Prod.snd hpair
        simp only [List.getElem_zip] at h1
        exact h1.symm
      rw [hw_eq]
      exact (budgetScale_pos_le_one (ih j hj_vals).1).1
    intro k hk
    have hk_n : k < (worldBudgetWealthFeat vals B S n).length := by rw [hlen_n]; exact hk
    have hk_zip : k < (vals.zip (worldBudgetWealthFeat vals B S n)).length := by
      rw [List.length_zip, hlen_n, min_self]; exact hk
    have hmem_zip : (vals[k]'hk, (worldBudgetWealthFeat vals B S n)[k]'hk_n) ∈
        vals.zip (worldBudgetWealthFeat vals B S n) := by
      have hget : (vals.zip (worldBudgetWealthFeat vals B S n))[k]'hk_zip =
          (vals[k]'hk, (worldBudgetWealthFeat vals B S n)[k]'hk_n) := by
        simp [List.getElem_zip]
      rw [← hget]; exact List.getElem_mem hk_zip
    have hα_le : (worldBudgetScaleFeat vals B S n).eval P ≤
        budgetScale (((worldBudgetWealthFeat vals B S n)[k]'hk_n).eval P)
          (max 0 (-((dayProfitFeat (vals[k]'hk) n (S.day n)).eval P))) := by
      have hle := (listMinFeat_eval_le P
        ((vals.zip (worldBudgetWealthFeat vals B S n)).map fun p =>
          budgetScaleFeat p.2
            (.max (.const 0) (.mul (.const (-1)) (dayProfitFeat p.1 n (S.day n)))))).2
        (budgetScaleFeat ((worldBudgetWealthFeat vals B S n)[k]'hk_n)
          (.max (.const 0) (.mul (.const (-1)) (dayProfitFeat (vals[k]'hk) n (S.day n)))))
        (List.mem_map.mpr ⟨_, hmem_zip, rfl⟩)
      rw [budgetScaleFeat_eval] at hle
      simpa [worldBudgetScaleFeat, ExpressibleFeature.eval] using hle
    have hstep_eval :
        ((worldBudgetWealthFeat vals B S (n + 1))[k]'(by
          rw [(worldBudgetWealthFeat_length_and_rank vals B S (n + 1)).1]; exact hk)).eval P =
        ((worldBudgetWealthFeat vals B S n)[k]'hk_n).eval P +
          (worldBudgetScaleFeat vals B S n).eval P *
            (dayProfitFeat (vals[k]'hk) n (S.day n)).eval P := by
      simp only [worldBudgetWealthFeat, List.getElem_map, List.getElem_zip,
        ExpressibleFeature.eval]
      rfl
    have hdp_eq :
        dayProfit P (fun (_ : Unit) φ => (vals[k]'hk) φ)
          ((worldBudgeted vals B S).toTrader P) () n =
        (worldBudgetScaleFeat vals B S n).eval P *
          (dayProfitFeat (vals[k]'hk) n (S.day n)).eval P := by
      unfold dayProfit ExprStrategy.toTrader worldBudgeted
      rw [DayStrategy.toPortfolio_scale, portfolioProfit_smul, dayProfitFeat_eval]
    constructor
    · rw [hstep_eval]
      have hpos_n := (ih k hk).1
      set d := (dayProfitFeat (vals[k]'hk) n (S.day n)).eval P
      rcases le_total 0 d with hd | hd
      · have : 0 ≤ (worldBudgetScaleFeat vals B S n).eval P * d := mul_nonneg hα_pos.le hd
        linarith
      · have hneg : max 0 (-d) = -d := max_eq_right (by linarith)
        rw [hneg] at hα_le
        have h1 : (worldBudgetScaleFeat vals B S n).eval P * (-d) ≤
            budgetScale (((worldBudgetWealthFeat vals B S n)[k]'hk_n).eval P) (-d) * (-d) :=
          mul_le_mul_of_nonneg_right hα_le (by linarith)
        have h2 := budgetScale_mul_le_half hpos_n (by linarith : 0 ≤ -d)
        linarith
    · rw [hstep_eval, (ih k hk).2, Finset.sum_range_succ, hdp_eq]; ring

/-- **Universal `-B` Downside Safety of `worldBudgeted`**:
For EVERY tracked valuation `v ∈ vals`, ANY `B > 0`, and EVERY horizon `N`,
`-B < worldProfit P eval ((worldBudgeted vals B S).toTrader P) w N` whenever `eval w = v`! -/
theorem worldBudgeted_profit_gt_neg (vals : List (Φ → R)) (B : R) (hB : 0 < B)
    (S : ExprStrategy Φ R) (P : Market Φ R) (eval : World → Φ → R)
    (w : World) (hw : eval w ∈ vals) (N : ℕ) :
    -B < worldProfit P eval ((worldBudgeted vals B S).toTrader P) w N := by
  obtain ⟨k, hk, hval⟩ := List.getElem_of_mem hw
  have hinv := worldBudgeted_wealth_invariant vals B hB S P (N + 1) k hk
  have hsum_eq :
      (∑ t ∈ Finset.range (N + 1),
        dayProfit P (fun (_ : Unit) φ => (vals[k]'hk) φ)
          ((worldBudgeted vals B S).toTrader P) () t) =
      worldProfit P eval ((worldBudgeted vals B S).toTrader P) w N := by
    unfold worldProfit dayProfit portfolioProfit
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finsupp.sum_congr fun φ _ => ?_
    rw [hval]
  linarith [hinv.1, hinv.2]

/-- **Zero-Damping Fidelity of `worldBudgeted`**:
If for EVERY tracked valuation `v ∈ vals` and EVERY day `n`, `S`'s cumulative wealth up to day `n`
satisfies `max 1 (2 * max 0 (-dayProfit(S, v, n))) ≤ B + ∑ t < n, dayProfit(S, v, t)`, then
`worldBudgeted vals B S` executes `S` **IDENTICALLY** (`α_n = 1` on every day `n`)! -/
theorem worldBudgeted_eq_self (vals : List (Φ → R)) (B : R) (S : ExprStrategy Φ R) (P : Market Φ R)
    (hsafe : ∀ (v : Φ → R), v ∈ vals → ∀ n : ℕ,
      max 1 (2 * max 0 (-(dayProfitFeat v n (S.day n)).eval P)) ≤
        B + ∑ t ∈ Finset.range n, (dayProfitFeat v t (S.day t)).eval P) :
    ∀ n : ℕ, (worldBudgeted vals B S).toTrader P n = S.toTrader P n := by
  have hinv : ∀ n : ℕ,
      (∀ (k : ℕ) (hk : k < vals.length),
        let hk' : k < (worldBudgetWealthFeat vals B S n).length := by
          rw [(worldBudgetWealthFeat_length_and_rank vals B S n).1]; exact hk
        ((worldBudgetWealthFeat vals B S n)[k]'hk').eval P =
          B + ∑ t ∈ Finset.range n, (dayProfitFeat (vals[k]'hk) t (S.day t)).eval P) ∧
      (worldBudgetScaleFeat vals B S n).eval P = 1 := by
    intro n
    have hscale_of_w : ∀ m : ℕ,
        (∀ (k : ℕ) (hk : k < vals.length),
          let hk' : k < (worldBudgetWealthFeat vals B S m).length := by
            rw [(worldBudgetWealthFeat_length_and_rank vals B S m).1]; exact hk
          ((worldBudgetWealthFeat vals B S m)[k]'hk').eval P =
            B + ∑ t ∈ Finset.range m, (dayProfitFeat (vals[k]'hk) t (S.day t)).eval P) →
        (worldBudgetScaleFeat vals B S m).eval P = 1 := by
      intro m hw
      have hlen_m := (worldBudgetWealthFeat_length_and_rank vals B S m).1
      unfold worldBudgetScaleFeat
      refine listMinFeat_eval_eq_one P _ fun g hg => ?_
      rcases List.mem_map.mp hg with ⟨⟨v, w⟩, hmem, rfl⟩
      obtain ⟨j, hj_zip, hpair⟩ := List.getElem_of_mem hmem
      have hj_vals : j < vals.length := by
        rw [List.length_zip, hlen_m, min_self] at hj_zip; exact hj_zip
      have hv_eq : v = vals[j]'hj_vals := by
        have h1 := congrArg Prod.fst hpair
        simp only [List.getElem_zip] at h1
        exact h1.symm
      have hw_eq : w = (worldBudgetWealthFeat vals B S m)[j]'(by rw [hlen_m]; exact hj_vals) := by
        have h1 := congrArg Prod.snd hpair
        simp only [List.getElem_zip] at h1
        exact h1.symm
      rw [budgetScaleFeat_eval, hv_eq, hw_eq, hw j hj_vals]
      have hs := hsafe (vals[j]'hj_vals) (List.getElem_mem hj_vals) m
      have hL_eval :
          (ExpressibleFeature.max (.const (0 : R))
            (.mul (.const (-1)) (dayProfitFeat (vals[j]'hj_vals) m (S.day m)))).eval P =
          max 0 (-(dayProfitFeat (vals[j]'hj_vals) m (S.day m)).eval P) := by
        simp [ExpressibleFeature.eval]
      rw [hL_eval]
      exact budgetScale_eq_one (le_trans (le_max_left 1 _) hs) (le_trans (le_max_right 1 _) hs)
    induction n with
    | zero =>
      have hw0 : ∀ (k : ℕ) (hk : k < vals.length),
          let hk' : k < (worldBudgetWealthFeat vals B S 0).length := by
            rw [(worldBudgetWealthFeat_length_and_rank vals B S 0).1]; exact hk
          ((worldBudgetWealthFeat vals B S 0)[k]'hk').eval P =
            B + ∑ t ∈ Finset.range 0, (dayProfitFeat (vals[k]'hk) t (S.day t)).eval P := by
        intro k hk
        simp [worldBudgetWealthFeat, ExpressibleFeature.eval]
      exact ⟨hw0, hscale_of_w 0 hw0⟩
    | succ n ih =>
      rcases ih with ⟨hwn, hscn⟩
      have hlen_n := (worldBudgetWealthFeat_length_and_rank vals B S n).1
      have hw_succ : ∀ (k : ℕ) (hk : k < vals.length),
          let hk' : k < (worldBudgetWealthFeat vals B S (n + 1)).length := by
            rw [(worldBudgetWealthFeat_length_and_rank vals B S (n + 1)).1]; exact hk
          ((worldBudgetWealthFeat vals B S (n + 1))[k]'hk').eval P =
            B + ∑ t ∈ Finset.range (n + 1), (dayProfitFeat (vals[k]'hk) t (S.day t)).eval P := by
        intro k hk
        have hk_n : k < (worldBudgetWealthFeat vals B S n).length := by rw [hlen_n]; exact hk
        have hstep :
            ((worldBudgetWealthFeat vals B S (n + 1))[k]'(by
              rw [(worldBudgetWealthFeat_length_and_rank vals B S (n + 1)).1]; exact hk)).eval P =
            ((worldBudgetWealthFeat vals B S n)[k]'hk_n).eval P +
              (worldBudgetScaleFeat vals B S n).eval P *
                (dayProfitFeat (vals[k]'hk) n (S.day n)).eval P := by
          simp only [worldBudgetWealthFeat, List.getElem_map, List.getElem_zip,
            ExpressibleFeature.eval]
          rfl
        dsimp only
        rw [hstep, hwn k hk, hscn, one_mul, Finset.sum_range_succ]
        ring
      exact ⟨hw_succ, hscale_of_w (n + 1) hw_succ⟩
  intro n
  unfold ExprStrategy.toTrader worldBudgeted
  rw [DayStrategy.toPortfolio_scale, (hinv n).2, one_smul]

end GenericBudgetCombinators

/-! ## §2 Explicit Finite-Day Mistake-Bound Logical Induction (`Online.lean` → `Complete.lean`) -/

section MistakeBoundLI

/-- Executable continuous linear-ramp short portfolio on day `t` for a single linear constraint
`(terms.map fun p => p.2 * eval w p.1).sum ≤ bound` with violation margin `ε > 0`.
Trades `ctsIndGt (ε / 2) (∑ c * V φ) (bound + ε / 2)` times `-terms`! -/
def execLinearShort (terms : List (Φ × ℚ)) (bound ε : ℚ) (V : Φ → ℚ) : ExecPortfolio Φ ℚ :=
  let sumV : ℚ := (terms.map fun p => p.2 * V p.1).sum
  let α : ℚ := ctsIndGt (ε / 2) sumV (bound + ε / 2)
  terms.map fun p => (p.1, -(α * p.2))

/-- `L1` coefficient norm of a linear constraint `terms : List (Φ × ℚ)`. -/
def termsL1 (terms : List (Φ × ℚ)) : ℚ :=
  (terms.map fun p => |p.2|).sum

theorem termsL1_nonneg (terms : List (Φ × ℚ)) : 0 ≤ termsL1 terms := by
  unfold termsL1
  induction terms with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg p.2]

theorem execProfit_execLinearShort {World : Type*} (terms : List (Φ × ℚ)) (bound ε : ℚ)
    (V : Φ → ℚ) (eval : World → Φ → ℚ) (w : World) :
    execProfit V eval (execLinearShort terms bound ε V) w =
      ctsIndGt (ε / 2) ((terms.map fun p => p.2 * V p.1).sum) (bound + ε / 2) *
        ((terms.map fun p => p.2 * V p.1).sum - (terms.map fun p => p.2 * eval w p.1).sum) := by
  set α := ctsIndGt (ε / 2) ((terms.map fun p => p.2 * V p.1).sum) (bound + ε / 2)
  have haux : ∀ (ls : List (Φ × ℚ)),
      execProfit V eval (ls.map fun p => (p.1, -(α * p.2))) w =
        α * ((ls.map fun p => p.2 * V p.1).sum - (ls.map fun p => p.2 * eval w p.1).sum) := by
    intro ls
    induction ls with
    | nil => simp [execProfit]
    | cons p ps ih =>
      have hstep :
          execProfit V eval ((p :: ps).map fun p => (p.1, -(α * p.2))) w =
            (-(α * p.2)) * (eval w p.1 - V p.1) +
              execProfit V eval (ps.map fun p => (p.1, -(α * p.2))) w := by
        simp [execProfit]
      rw [hstep, ih]
      simp only [List.map_cons, List.sum_cons]
      ring
  exact haux terms

/-- Explicit single-day profit bound `|execProfit| ≤ termsL1 terms` whenever `V` and `eval w` are
`[0, 1]`-valued! -/
theorem abs_execProfit_execLinearShort_le {World : Type*} (terms : List (Φ × ℚ)) (bound ε : ℚ)
    (V : Φ → ℚ) (hV : ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1)
    (eval : World → Φ → ℚ) (w : World) (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    |execProfit V eval (execLinearShort terms bound ε V) w| ≤ termsL1 terms := by
  rw [execProfit_execLinearShort, abs_mul]
  have hdiff : |(terms.map fun p => p.2 * V p.1).sum - (terms.map fun p => p.2 * eval w p.1).sum| ≤
      termsL1 terms := by
    unfold termsL1
    induction terms with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsub : (p.2 * V p.1 + (ps.map fun p => p.2 * V p.1).sum) -
          (p.2 * eval w p.1 + (ps.map fun p => p.2 * eval w p.1).sum) =
          p.2 * (V p.1 - eval w p.1) +
            ((ps.map fun p => p.2 * V p.1).sum - (ps.map fun p => p.2 * eval w p.1).sum) := by ring
      rw [hsub]
      have h1 : |p.2 * (V p.1 - eval w p.1)| ≤ |p.2| := by
        rw [abs_mul]
        have hd1 : |V p.1 - eval w p.1| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(hV p.1).1, (hV p.1).2, (hw p.1).1, (hw p.1).2]
        calc |p.2| * |V p.1 - eval w p.1| ≤ |p.2| * 1 :=
              mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
          _ = |p.2| := mul_one _
      exact le_trans (abs_add_le _ _) (add_le_add h1 ih)
  have hα0 : 0 ≤ ctsIndGt (ε / 2) ((terms.map fun p => p.2 * V p.1).sum) (bound + ε / 2) :=
    ctsIndGt_nonneg ..
  have hα1 : ctsIndGt (ε / 2) ((terms.map fun p => p.2 * V p.1).sum) (bound + ε / 2) ≤ 1 :=
    ctsIndGt_le_one ..
  rw [abs_of_nonneg hα0]
  calc ctsIndGt (ε / 2) ((terms.map fun p => p.2 * V p.1).sum) (bound + ε / 2) *
        |(terms.map fun p => p.2 * V p.1).sum - (terms.map fun p => p.2 * eval w p.1).sum|
      ≤ 1 * termsL1 terms := mul_le_mul hα1 hdiff (abs_nonneg _) zero_le_one
    _ = termsL1 terms := one_mul _

/-- On a valid linear constraint (`∑ c * eval w φ ≤ bound`), `execLinearShort` NEVER loses money
(`≥ 0` always) AND earns at least `ε` on every `ε`-violation day (`bound + ε ≤ ∑ c * V φ`)! -/
theorem execLinearShort_nonneg_and_violation {World : Type*} (terms : List (Φ × ℚ)) (bound : ℚ)
    {ε : ℚ} (hε : 0 < ε) (V : Φ → ℚ) (eval : World → Φ → ℚ) (w : World)
    (hvalid : (terms.map fun p => p.2 * eval w p.1).sum ≤ bound) :
    0 ≤ execProfit V eval (execLinearShort terms bound ε V) w ∧
    (bound + ε ≤ (terms.map fun p => p.2 * V p.1).sum →
      ε ≤ execProfit V eval (execLinearShort terms bound ε V) w) := by
  rw [execProfit_execLinearShort]
  set sV := (terms.map fun p => p.2 * V p.1).sum
  set sw := (terms.map fun p => p.2 * eval w p.1).sum
  constructor
  · by_cases hle : sV ≤ bound + ε / 2
    · rw [ctsIndGt_eq_zero_of_le (by linarith) hle, zero_mul]
    · push Not at hle
      exact mul_nonneg (ctsIndGt_nonneg ..) (by linarith)
  · intro hviol
    have h1 : ctsIndGt (ε / 2) sV (bound + ε / 2) = 1 :=
      ctsIndGt_eq_one_of_ge (by linarith) (by linarith)
    rw [h1, one_mul]
    linarith

/-- **EXPLICIT FINITE-DAY MISTAKE-BOUND LOGICAL INDUCTION**:
Over any finite nonempty world space `[Fintype World] [Nonempty World]` with `[0, 1]`-valued `eval`,
running the **parameter-free, 100% computable `blackwellMarket`** against `execLinearShort` for a
valid linear constraint `(terms, bound)` guarantees that the number of `ε`-violation days among
`{0, …, T - 1}` satisfies the **EXPLICIT FINITE-DAY QUADRATIC MISTAKE BOUND**:
`((badDays T).card : ℚ)^2 * ε^2 ≤ T * |World| * (termsL1 terms)^2`!
In particular, the violation frequency `badDays / T` is `≤ δ` for EVERY
`T ≥ |World| * (termsL1 terms)^2 / (ε^2 * δ^2)` — ZERO Sperner grids, ZERO `ℝ`! -/
theorem blackwellMarket_linear_mistake_bound {Φ World : Type*}
    [Fintype World] [Nonempty World]
    (eval : World → Φ → ℚ) (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (terms : List (Φ × ℚ)) (bound : ℚ)
    (hvalid : ∀ w : World, (terms.map fun p => p.2 * eval w p.1).sum ≤ bound)
    {ε : ℚ} (hε : 0 < ε) (T : ℕ) :
    let strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ := fun _ V => execLinearShort terms bound ε V
    let P := blackwellMarket eval strat
    let badDays := (Finset.range T).filter fun t =>
      bound + ε ≤ (terms.map fun p => p.2 * P t p.1).sum
    ((badDays.card : ℚ) * ε) ^ 2 ≤
      (T : ℚ) * ((Fintype.card World : ℚ) * (termsL1 terms) ^ 2) := by
  intro strat P badDays
  let w₀ : World := Classical.arbitrary World
  have hsq := blackwellMarket_worldProfit_sq_bound eval hW01 strat (M := termsL1 terms)
    (fun _ V w hV => abs_execProfit_execLinearShort_le terms bound ε V hV eval w (hW01 w)) T w₀
  have hday_eq : ∀ t,
      dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t =
        execProfit (P t) eval (execLinearShort terms bound ε (P t)) w₀ := fun t => by
    unfold dayProfit strat
    exact (execProfit_eq_portfolioProfit P eval _ w₀ t).symm
  have hsum_ge : (badDays.card : ℚ) * ε ≤
      ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
    have h1 : ∑ t ∈ badDays, ε ≤
        ∑ t ∈ badDays, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [hday_eq t]
      exact (execLinearShort_nonneg_and_violation terms bound hε (P t) eval w₀ (hvalid w₀)).2
        (Finset.mem_filter.mp ht).2
    have h2 : ∑ t ∈ badDays, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t ≤
        ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => ?_
      rw [hday_eq t]
      exact (execLinearShort_nonneg_and_violation terms bound hε (P t) eval w₀ (hvalid w₀)).1
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    exact le_trans h1 h2
  have hnn : 0 ≤ (badDays.card : ℚ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
  have hmax_le : (badDays.card : ℚ) * ε ≤
      max 0 (∑ t ∈ Finset.range T,
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t) :=
    le_trans hsum_ge (le_max_right 0 _)
  have hsq_mono : ((badDays.card : ℚ) * ε) ^ 2 ≤
      max 0 (∑ t ∈ Finset.range T,
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t) ^ 2 := by
    nlinarith
  exact le_trans hsq_mono hsq

/-- **Multi-Constraint Simultaneous Mistake Bound**:
Given ANY finite bank `bank : List (List (Φ × ℚ) × ℚ)` of valid linear constraints traded
simultaneously via list concatenation `execLinearBank`, the number of days among `{0, …, T - 1}`
where **ANY** constraint in `bank` is violated by `≥ ε` satisfies:
`((anyBadDays T).card : ℚ)^2 * ε^2 ≤ T * |World| * (∑ c ∈ bank, termsL1 c.1)^2`! -/
def execLinearBank (bank : List (List (Φ × ℚ) × ℚ)) (ε : ℚ) (V : Φ → ℚ) : ExecPortfolio Φ ℚ :=
  bank.flatMap fun c => execLinearShort c.1 c.2 ε V

def bankL1 (bank : List (List (Φ × ℚ) × ℚ)) : ℚ :=
  (bank.map fun c => termsL1 c.1).sum

theorem execProfit_append {World : Type*} (V : Φ → ℚ) (eval : World → Φ → ℚ)
    (o₁ o₂ : ExecPortfolio Φ ℚ) (w : World) :
    execProfit V eval (o₁ ++ o₂) w = execProfit V eval o₁ w + execProfit V eval o₂ w := by
  unfold execProfit
  simp only [List.map_append, List.sum_append]

theorem execProfit_execLinearBank {World : Type*} (bank : List (List (Φ × ℚ) × ℚ)) (ε : ℚ)
    (V : Φ → ℚ) (eval : World → Φ → ℚ) (w : World) :
    execProfit V eval (execLinearBank bank ε V) w =
      (bank.map fun c => execProfit V eval (execLinearShort c.1 c.2 ε V) w).sum := by
  induction bank with
  | nil => simp [execLinearBank, execProfit]
  | cons c cs ih =>
    simp only [execLinearBank, List.flatMap_cons, execProfit_append, List.map_cons, List.sum_cons]
    exact congrArg (_ + ·) ih

theorem blackwellMarket_multi_constraint_mistake_bound {Φ World : Type*}
    [Fintype World] [Nonempty World]
    (eval : World → Φ → ℚ) (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (bank : List (List (Φ × ℚ) × ℚ))
    (hvalid : ∀ c ∈ bank, ∀ w : World, (c.1.map fun p => p.2 * eval w p.1).sum ≤ c.2)
    {ε : ℚ} (hε : 0 < ε) (T : ℕ) :
    let strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ := fun _ V => execLinearBank bank ε V
    let P := blackwellMarket eval strat
    let anyBadDays := (Finset.range T).filter fun t =>
      ∃ c ∈ bank, c.2 + ε ≤ (c.1.map fun p => p.2 * P t p.1).sum
    ((anyBadDays.card : ℚ) * ε) ^ 2 ≤
      (T : ℚ) * ((Fintype.card World : ℚ) * (bankL1 bank) ^ 2) := by
  classical
  intro strat P anyBadDays
  let w₀ : World := Classical.arbitrary World
  have hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) →
      |execProfit V eval (strat t V) w| ≤ bankL1 bank := by
    intro _ V w hV
    dsimp [strat]
    rw [execProfit_execLinearBank]
    unfold bankL1
    induction bank with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (abs_add_le _ _)
        (add_le_add (abs_execProfit_execLinearShort_le c.1 c.2 ε V hV eval w (hW01 w))
          (ih fun c' hc' => hvalid c' (List.mem_cons_of_mem _ hc')))
  have hsq := blackwellMarket_worldProfit_sq_bound eval hW01 strat hbound T w₀
  have hday_eq : ∀ t,
      dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t =
        (bank.map fun c => execProfit (P t) eval (execLinearShort c.1 c.2 ε (P t)) w₀).sum :=
    fun t => by
      unfold dayProfit strat
      rw [← execProfit_eq_portfolioProfit, execProfit_execLinearBank]
  have hterm_nn : ∀ t, ∀ c ∈ bank,
      0 ≤ execProfit (P t) eval (execLinearShort c.1 c.2 ε (P t)) w₀ := fun t c hc =>
    (execLinearShort_nonneg_and_violation c.1 c.2 hε (P t) eval w₀ (hvalid c hc w₀)).1
  have hlist_nn : ∀ (ls : List (List (Φ × ℚ) × ℚ)) (t : ℕ),
      (∀ c ∈ ls, 0 ≤ execProfit (P t) eval (execLinearShort c.1 c.2 ε (P t)) w₀) →
      0 ≤ (ls.map fun c => execProfit (P t) eval (execLinearShort c.1 c.2 ε (P t)) w₀).sum := by
    intro ls t hls
    induction ls with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hls c List.mem_cons_self)
        (ih fun c' hc' => hls c' (List.mem_cons_of_mem _ hc'))
  have hlist_ge : ∀ (ls : List (List (Φ × ℚ) × ℚ)) (t : ℕ),
      (∀ c ∈ ls, 0 ≤ execProfit (P t) eval (execLinearShort c.1 c.2 ε (P t)) w₀) →
      ∀ c₀ ∈ ls, execProfit (P t) eval (execLinearShort c₀.1 c₀.2 ε (P t)) w₀ ≤
        (ls.map fun c => execProfit (P t) eval (execLinearShort c.1 c.2 ε (P t)) w₀).sum := by
    intro ls t hls c₀ hc₀
    induction ls with
    | nil => cases hc₀
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hc₀ with rfl | hc'
      · linarith [hlist_nn cs t (fun c' hc' => hls c' (List.mem_cons_of_mem _ hc'))]
      · have hih := ih (fun c' hc' => hls c' (List.mem_cons_of_mem _ hc')) hc'
        linarith [hls c List.mem_cons_self]
  have hsum_ge : (anyBadDays.card : ℚ) * ε ≤
      ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
    have h1 : ∑ t ∈ anyBadDays, ε ≤
        ∑ t ∈ anyBadDays, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [hday_eq t]
      obtain ⟨c₀, hc₀, hviol⟩ := (Finset.mem_filter.mp ht).2
      have hge1 := (execLinearShort_nonneg_and_violation c₀.1 c₀.2 hε (P t) eval w₀
        (hvalid c₀ hc₀ w₀)).2 hviol
      exact le_trans hge1 (hlist_ge bank t (hterm_nn t) c₀ hc₀)
    have h2 : ∑ t ∈ anyBadDays, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t ≤
        ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => ?_
      rw [hday_eq t]
      exact hlist_nn bank t (hterm_nn t)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    exact le_trans h1 h2
  have hnn : 0 ≤ (anyBadDays.card : ℚ) * ε := mul_nonneg (Nat.cast_nonneg _) hε.le
  have hmax_le : (anyBadDays.card : ℚ) * ε ≤
      max 0 (∑ t ∈ Finset.range T,
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t) :=
    le_trans hsum_ge (le_max_right 0 _)
  have hsq_mono : ((anyBadDays.card : ℚ) * ε) ^ 2 ≤
      max 0 (∑ t ∈ Finset.range T,
        dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t) ^ 2 := by
    nlinarith
  exact le_trans hsq_mono hsq

/-- **Logarithmic `mwuMarket` Finite-Day Mistake Bound (`mwuMarket_linear_mistake_bound`)**:
For `|World| ≤ 2 ^ K`, `mwuMarket` scales **LOGARITHMICALLY** in `|World|` (instead of `√|World|`!):
`(badDays.card : ℚ) * ε ≤ M * ((2 * K + 1) / η + 12 * η * T)`! -/
theorem mwuMarket_linear_mistake_bound {Φ World : Type*}
    [Fintype World] [Nonempty World]
    (eval : World → Φ → ℚ) (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (terms : List (Φ × ℚ)) (bound : ℚ)
    (hvalid : ∀ w : World, (terms.map fun p => p.2 * eval w p.1).sum ≤ bound)
    {η M ε : ℚ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hM : 0 < M) (hML1 : termsL1 terms ≤ M)
    (hε : 0 < ε) {K : ℕ} (hcard : Fintype.card World ≤ 2 ^ K) (T : ℕ) :
    let strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ := fun _ V => execLinearShort terms bound ε V
    let P := mwuMarket eval η M strat
    let badDays := (Finset.range T).filter fun t =>
      bound + ε ≤ (terms.map fun p => p.2 * P t p.1).sum
    (badDays.card : ℚ) * ε ≤ M * ((2 * (K : ℚ) + 1) / η + 12 * η * (T : ℚ)) := by
  intro strat P badDays
  let w₀ : World := Classical.arbitrary World
  have hbound : ∀ t V w, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → |execProfit V eval (strat t V) w| ≤ M :=
    fun _ V w hV =>
      le_trans (abs_execProfit_execLinearShort_le terms bound ε V hV eval w (hW01 w)) hML1
  have hmwu := mwuMarket_worldProfit_bound eval hη0 hη4 hM strat hbound hW01 hcard T w₀
  have hday_eq : ∀ t,
      dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t =
        execProfit (P t) eval (execLinearShort terms bound ε (P t)) w₀ := fun t => by
    unfold dayProfit strat
    exact (execProfit_eq_portfolioProfit P eval _ w₀ t).symm
  have hsum_ge : (badDays.card : ℚ) * ε ≤
      ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
    have h1 : ∑ t ∈ badDays, ε ≤
        ∑ t ∈ badDays, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [hday_eq t]
      exact (execLinearShort_nonneg_and_violation terms bound hε (P t) eval w₀ (hvalid w₀)).2
        (Finset.mem_filter.mp ht).2
    have h2 : ∑ t ∈ badDays, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t ≤
        ∑ t ∈ Finset.range T, dayProfit P eval (fun n => (strat n (P n)).toPortfolio) w₀ t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => ?_
      rw [hday_eq t]
      exact (execLinearShort_nonneg_and_violation terms bound hε (P t) eval w₀ (hvalid w₀)).1
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    exact le_trans h1 h2
  exact le_trans hsum_ge hmwu

/-- **Explicit Logarithmic Mistake Bound for Provability Induction**:
If claim `φ` holds in every world (`∀ w, eval w φ = 1`), running `mwuMarket` against
`execLinearShort [(φ, -1)] (-1) ε` bounds the number of days `t < T` with `P t φ ≤ 1 - ε` by
`((2 * K + 1) / η + 12 * η * T) / ε`! -/
theorem mwuMarket_provability_mistake_bound {Φ World : Type*}
    [Fintype World] [Nonempty World]
    (eval : World → Φ → ℚ) (hW01 : ∀ w φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (φ : Φ) (hprov : ∀ w : World, eval w φ = 1)
    {η ε : ℚ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hε : 0 < ε)
    {K : ℕ} (hcard : Fintype.card World ≤ 2 ^ K) (T : ℕ) :
    let strat : ℕ → (Φ → ℚ) → ExecPortfolio Φ ℚ :=
      fun _ V => execLinearShort [(φ, -1)] (-1) ε V
    let P := mwuMarket eval η 1 strat
    let badDays := (Finset.range T).filter fun t => P t φ ≤ 1 - ε
    (badDays.card : ℚ) * ε ≤ (2 * (K : ℚ) + 1) / η + 12 * η * (T : ℚ) := by
  intro strat P badDays
  have hvalid : ∀ w : World, (([(φ, (-1 : ℚ))]).map fun p => p.2 * eval w p.1).sum ≤ -1 :=
    fun w => by simp [hprov w]
  have hL1 : termsL1 ([(φ, (-1 : ℚ))]) ≤ 1 := by simp [termsL1]
  have hmain := mwuMarket_linear_mistake_bound eval hW01 [(φ, -1)] (-1) hvalid
    hη0 hη4 zero_lt_one hL1 hε hcard T
  have hbad_eq : badDays = (Finset.range T).filter fun t =>
      (-1 : ℚ) + ε ≤ (([(φ, (-1 : ℚ))]).map fun p => p.2 * P t p.1).sum := by
    ext t
    simp only [badDays, Finset.mem_filter, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, neg_mul, one_mul]
    constructor <;> intro ⟨ht, h⟩ <;> exact ⟨ht, by linarith⟩
  rw [hbad_eq]
  simpa only [one_mul] using hmain

end MistakeBoundLI

end Rati.LogicalInduction.BudgetedOnline
