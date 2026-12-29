/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Core
import Rati.LogicalInduction.Construction

/-!
# Expressible Features, Continuous Causal Strategies, and Generalized Efficiency Classes
(`arXiv:1609.03543` §3.3–§3.4, §5)

This module closes the loop between Section 4 (Logical Induction properties) and Section 5
(`LIA` construction), while aggressively generalizing the paper's polynomial-time efficiency
notion (`def:ec`) into an abstract `EfficiencyClass`:

1. **`ExpressibleFeature` (`def:tf`)**: Inductive AST built from constants, price lookups
   `P d φ`, `+`, `*`, `max`, and safe reciprocation `max(1, ·)⁻¹` over any ordered field `R`
   (e.g., `ℚ`).
   * `eval_causal`: Features depend only on market prices up to `f.rank`.
   * `abs_eval_le_bound`: Structural upper bound `f.bound` on `[0, 1]`-valued markets
     (formalizing the structural induction in `main.tex` L2584).
   * `ctsIndGtFeature`, `ctsIndLtFeature`, `ctsIndBetweenFeature`: Expressible AST
     implementations of the continuous threshold indicators `ctsIndGt`, `ctsIndLt`, `ctsIndBetween`.
2. **`DayStrategy` & `ExprStrategy` (`def:tradestrat`, `def:trader`)**:
   * Causal strategies built from finite lists of `(φ, f : ExpressibleFeature Φ R)` pairs with
     `rank ≤ n`.
   * `ExprStrategy.isCausal` and `ExprStrategy.dayProfit_bound` (automatically discharging the
     early-profit boundedness hypothesis of `TradingFirm` and `LIA`).
3. **`EfficiencyClass` (Generalized `EC`)**:
   * Captures the exact minimal axioms used by `TradingFirm` / `LIA` (a set of causal
     expressible strategies with a countable cover), letting poly-time Turing machines, $O(n^2)$
     traders, bounded circuits, or online learners all plug in uniformly.
   * `lia_is_logical_inductor_of_efficiencyClass`: Clean bridge to `lia_is_logical_inductor`.
   * `eventually_linear_le_expr`: Proves linear-constraint convergence directly against an
     actual `ExprStrategy` built from `ctsIndGtFeature`.
-/

namespace Rati.LogicalInduction

/-! ### Expressible Valuation Features (`def:tf`) -/

/-- AST of expressible continuous valuation features (`def:tf`, `arXiv:1609.03543`), built from
constants, price features `P d φ`, addition, multiplication, `max`, and safe reciprocation
`max(1, ·)⁻¹`. -/
inductive ExpressibleFeature (Φ R : Type*)
  | const (c : R)
  | price (day : ℕ) (claim : Φ)
  | add (f g : ExpressibleFeature Φ R)
  | mul (f g : ExpressibleFeature Φ R)
  | max (f g : ExpressibleFeature Φ R)
  | safeInv (f : ExpressibleFeature Φ R)

namespace ExpressibleFeature

section Eval

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Evaluate an expressible feature on market `P`. -/
def eval (P : Market Φ R) : ExpressibleFeature Φ R → R
  | .const c => c
  | .price d φ => P d φ
  | .add f g => eval P f + eval P g
  | .mul f g => eval P f * eval P g
  | .max f g => Max.max (eval P f) (eval P g)
  | .safeInv f => 1 / Max.max 1 (eval P f)

/-- Rank of an expressible feature: the maximum day `d` referenced by any price lookup. -/
def rank : ExpressibleFeature Φ R → ℕ
  | .const _ => 0
  | .price d _ => d
  | .add f g => Max.max (rank f) (rank g)
  | .mul f g => Max.max (rank f) (rank g)
  | .max f g => Max.max (rank f) (rank g)
  | .safeInv f => rank f

omit [IsStrictOrderedRing R] in
/-- Causality: an expressible feature's value depends only on prices up to `f.rank`. -/
theorem eval_causal (f : ExpressibleFeature Φ R) {P Q : Market Φ R}
    (hPQ : ∀ k ≤ f.rank, P k = Q k) :
    f.eval P = f.eval Q := by
  induction f with
  | const c => rfl
  | price d φ =>
    simp only [eval]
    exact congrFun (hPQ d le_rfl) φ
  | add f g ihf ihg =>
    simp only [eval]
    rw [ihf (fun k hk => hPQ k (le_trans hk (le_max_left _ _))),
      ihg (fun k hk => hPQ k (le_trans hk (le_max_right _ _)))]
  | mul f g ihf ihg =>
    simp only [eval]
    rw [ihf (fun k hk => hPQ k (le_trans hk (le_max_left _ _))),
      ihg (fun k hk => hPQ k (le_trans hk (le_max_right _ _)))]
  | max f g ihf ihg =>
    simp only [eval]
    rw [ihf (fun k hk => hPQ k (le_trans hk (le_max_left _ _))),
      ihg (fun k hk => hPQ k (le_trans hk (le_max_right _ _)))]
  | safeInv f ihf =>
    simp only [eval]
    rw [ihf hPQ]

/-- Structural upper bound on `|f.eval P|` for any `[0, 1]`-valued market `P`
(cf. `main.tex` L2584). -/
def bound : ExpressibleFeature Φ R → R
  | .const c => |c|
  | .price _ _ => 1
  | .add f g => bound f + bound g
  | .mul f g => bound f * bound g
  | .max f g => Max.max (bound f) (bound g)
  | .safeInv _ => 1

theorem bound_nonneg (f : ExpressibleFeature Φ R) : 0 ≤ f.bound := by
  induction f with
  | const c => exact abs_nonneg c
  | price _ _ => exact zero_le_one
  | add f g ihf ihg => exact add_nonneg ihf ihg
  | mul f g ihf ihg => exact mul_nonneg ihf ihg
  | max f g ihf _ => exact le_trans ihf (le_max_left _ _)
  | safeInv _ => exact zero_le_one

theorem abs_eval_le_bound (f : ExpressibleFeature Φ R) {P : Market Φ R}
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) :
    |f.eval P| ≤ f.bound := by
  induction f with
  | const c => exact le_rfl
  | price d φ =>
    simp only [eval, bound]
    rw [abs_le]
    constructor <;> linarith [(hP d φ).1, (hP d φ).2]
  | add f g ihf ihg =>
    simp only [eval, bound]
    exact (abs_add_le _ _).trans (add_le_add ihf ihg)
  | mul f g ihf ihg =>
    simp only [eval, bound]
    rw [abs_mul]
    exact mul_le_mul ihf ihg (abs_nonneg _) (bound_nonneg f)
  | max f g ihf ihg =>
    simp only [eval, bound]
    have h1 := abs_le.mp ihf
    have h2 := abs_le.mp ihg
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans h1.1 (le_max_left _ _))
    · exact max_le (h1.2.trans (le_max_left _ _)) (h2.2.trans (le_max_right _ _))
  | safeInv f _ =>
    simp only [eval, bound]
    have hge1 : (1 : R) ≤ Max.max 1 (f.eval P) := le_max_left _ _
    have hpos : (0 : R) < Max.max 1 (f.eval P) := lt_of_lt_of_le zero_lt_one hge1
    have hdiv_nn : 0 ≤ 1 / Max.max 1 (f.eval P) := div_nonneg zero_le_one hpos.le
    have hdiv_le1 : 1 / Max.max 1 (f.eval P) ≤ 1 := (div_le_one hpos).mpr hge1
    rw [abs_of_nonneg hdiv_nn]
    exact hdiv_le1

/-! ### Derived Expressible Combinators -/

/-- Negation as an expressible feature. -/
def neg (f : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  .mul (.const (-1)) f

/-- Subtraction as an expressible feature. -/
def sub (f g : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  .add f (neg g)

/-- Minimum as an expressible feature: `min(f, g) = -max(-f, -g)`. -/
def min (f g : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  neg (.max (neg f) (neg g))

omit [IsStrictOrderedRing R] in
@[simp]
theorem eval_neg (P : Market Φ R) (f : ExpressibleFeature Φ R) :
    (neg f).eval P = -f.eval P := by
  simp [neg, eval]

omit [IsStrictOrderedRing R] in
@[simp]
theorem eval_sub (P : Market Φ R) (f g : ExpressibleFeature Φ R) :
    (sub f g).eval P = f.eval P - g.eval P := by
  simp [sub, eval, sub_eq_add_neg]

@[simp]
theorem eval_min (P : Market Φ R) (f g : ExpressibleFeature Φ R) :
    (min f g).eval P = Min.min (f.eval P) (g.eval P) := by
  simp only [min, eval_neg, eval]
  rcases le_total (eval P f) (eval P g) with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem rank_neg (f : ExpressibleFeature Φ R) : (neg f).rank = f.rank := by
  simp [neg, rank]

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem rank_sub (f g : ExpressibleFeature Φ R) : (sub f g).rank = Max.max f.rank g.rank := by
  simp [sub, rank]

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem rank_min (f g : ExpressibleFeature Φ R) : (min f g).rank = Max.max f.rank g.rank := by
  simp [min, rank]

/-- Continuous threshold indicator `ctsIndGt δ x y` as an `ExpressibleFeature`. -/
def ctsIndGtFeature (δ : R) (x y : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  .max (.const 0) (min (.const 1) (.mul (sub x y) (.const (1 / δ))))

/-- Continuous threshold indicator `ctsIndLt δ x y` as an `ExpressibleFeature`. -/
def ctsIndLtFeature (δ : R) (x y : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  ctsIndGtFeature δ y x

/-- Continuous interval indicator `ctsIndBetween δ a b x` as an `ExpressibleFeature`. -/
def ctsIndBetweenFeature (δ : R) (a b x : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  min (ctsIndGtFeature δ x a) (ctsIndLtFeature δ x b)

@[simp]
theorem eval_ctsIndGtFeature (P : Market Φ R) (δ : R) (x y : ExpressibleFeature Φ R) :
    (ctsIndGtFeature δ x y).eval P = ctsIndGt δ (x.eval P) (y.eval P) := by
  simp [ctsIndGtFeature, ctsIndGt, eval, div_eq_mul_inv]

@[simp]
theorem eval_ctsIndLtFeature (P : Market Φ R) (δ : R) (x y : ExpressibleFeature Φ R) :
    (ctsIndLtFeature δ x y).eval P = ctsIndLt δ (x.eval P) (y.eval P) := by
  simp [ctsIndLtFeature, ctsIndLt]

@[simp]
theorem eval_ctsIndBetweenFeature (P : Market Φ R) (δ : R) (a b x : ExpressibleFeature Φ R) :
    (ctsIndBetweenFeature δ a b x).eval P = ctsIndBetween δ (a.eval P) (b.eval P) (x.eval P) := by
  simp [ctsIndBetweenFeature, ctsIndBetween]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rank_ctsIndGtFeature (δ : R) (x y : ExpressibleFeature Φ R) :
    (ctsIndGtFeature δ x y).rank = Max.max x.rank y.rank := by
  simp [ctsIndGtFeature, rank]

/-- Finite sum of a list of expressible features. -/
def sumList : List (ExpressibleFeature Φ R) → ExpressibleFeature Φ R
  | [] => .const 0
  | f :: fs => .add f (sumList fs)

omit [IsStrictOrderedRing R] in
theorem eval_sumList (P : Market Φ R) (fs : List (ExpressibleFeature Φ R)) :
    (sumList fs).eval P = (fs.map (eval P)).sum := by
  induction fs with
  | nil => simp [sumList, eval]
  | cons f fs ih => simp [sumList, eval, ih]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem rank_sumList_le (fs : List (ExpressibleFeature Φ R)) {n : ℕ}
    (h : ∀ f ∈ fs, f.rank ≤ n) : (sumList fs).rank ≤ n := by
  induction fs with
  | nil => simp [sumList, rank]
  | cons f fs ih =>
    simp only [sumList, rank, max_le_iff]
    exact ⟨h f (List.mem_cons_self ..), ih (fun g hg => h g (List.mem_cons_of_mem f hg))⟩

end Eval

end ExpressibleFeature

/-! ### Expressible Trading Strategies (`def:tradestrat`, `def:trader`) -/

/-- A day-`n` trading strategy represented computably as a finite list of `(claim, feature)`
orders (`def:tradestrat`). -/
structure DayStrategy (Φ R : Type*) where
  /-- List of `(claim, share-quantity feature)` orders. -/
  orders : List (Φ × ExpressibleFeature Φ R)

namespace DayStrategy

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Maximum rank among all features appearing in `s`. -/
def rank (s : DayStrategy Φ R) : ℕ :=
  s.orders.foldr (fun p acc => max p.2.rank acc) 0

/-- Structural `ℓ₁` upper bound on total share volume across all `[0, 1]`-valued markets. -/
def l1Bound (s : DayStrategy Φ R) : R :=
  s.orders.foldr (fun p acc => p.2.bound + acc) 0

theorem l1Bound_nonneg (s : DayStrategy Φ R) : 0 ≤ s.l1Bound := by
  unfold l1Bound
  induction s.orders with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg p.2.bound_nonneg ih

/-- Convert a `DayStrategy` into a `Portfolio` by evaluating its features on market `P`. -/
noncomputable def toPortfolio (s : DayStrategy Φ R) (P : Market Φ R) : Portfolio Φ R :=
  s.orders.foldr (fun p acc => Finsupp.single p.1 (p.2.eval P) + acc) 0

omit [IsStrictOrderedRing R] in
theorem toPortfolio_causal (s : DayStrategy Φ R) {P Q : Market Φ R}
    (hPQ : ∀ k ≤ s.rank, P k = Q k) :
    s.toPortfolio P = s.toPortfolio Q := by
  rcases s with ⟨orders⟩
  unfold toPortfolio
  unfold rank at hPQ
  induction orders with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons] at hPQ ⊢
    rw [p.2.eval_causal (fun k hk => hPQ k (le_trans hk (le_max_left _ _))),
      ih (fun k hk => hPQ k (le_trans hk (le_max_right _ _)))]

/-- Every `[0, 1]`-market and `[0, 1]`-world profit of a `DayStrategy` is bounded by `s.l1Bound`. -/
theorem abs_portfolioProfit_le_l1Bound {World : Type*} (s : DayStrategy Φ R)
    (P : Market Φ R) (eval : World → Φ → R) (w : World) (n : ℕ)
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    |portfolioProfit P eval (s.toPortfolio P) w n| ≤ s.l1Bound := by
  rcases s with ⟨orders⟩
  unfold toPortfolio l1Bound
  induction orders with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons]
    rw [portfolioProfit_add, portfolioProfit_single]
    have h1 : |p.2.eval P * (eval w p.1 - P n p.1)| ≤ p.2.bound := by
      rw [abs_mul]
      have hdiff : |eval w p.1 - P n p.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [(hw p.1).1, (hw p.1).2, (hP n p.1).1, (hP n p.1).2]
      calc
        |p.2.eval P| * |eval w p.1 - P n p.1| ≤ p.2.bound * 1 :=
          mul_le_mul (p.2.abs_eval_le_bound hP) hdiff (abs_nonneg _) p.2.bound_nonneg
        _ = p.2.bound := mul_one _
    exact (abs_add_le _ _).trans (add_le_add h1 ih)

end DayStrategy

/-- A full causal expressible trading strategy (`def:trader`): a sequence of `DayStrategy`s whose
day-`n` rank is at most `n`. -/
structure ExprStrategy (Φ R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  /-- Strategy executed on day `n`. -/
  day : ℕ → DayStrategy Φ R
  /-- Causality constraint: day `n` only inspects market prices on days `≤ n`. -/
  causal : ∀ n, (day n).rank ≤ n

namespace ExprStrategy

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Realize an `ExprStrategy` against a market `P` as a `Trader Φ R`. -/
noncomputable def toTrader (S : ExprStrategy Φ R) (P : Market Φ R) : Trader Φ R :=
  fun n => (S.day n).toPortfolio P

/-- Every `ExprStrategy` is causal (`IsCausal`). -/
theorem isCausal (S : ExprStrategy Φ R) : IsCausal (fun P => S.toTrader P) := by
  intro P Q n hPQ
  exact (S.day n).toPortfolio_causal (fun k hk => hPQ k (le_trans hk (S.causal n)))

/-- Uniform per-day profit bound of an `ExprStrategy` on `[0, 1]`-markets and `[0, 1]`-worlds. -/
theorem dayProfit_le_l1Bound (S : ExprStrategy Φ R) (P : Market Φ R)
    (eval : World → Φ → R) (w : World) (n : ℕ)
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    dayProfit P eval (S.toTrader P) w n ≤ (S.day n).l1Bound :=
  (le_abs_self _).trans ((S.day n).abs_portfolioProfit_le_l1Bound P eval w n hP hw)

/-- Uniform cumulative profit bound `|worldProfit (shiftTrader k S) w N| ≤ ∑_{i ≤ N} l1Bound i`
on `[0, 1]`-markets and `[0, 1]`-worlds. -/
theorem abs_worldProfit_shift_le_sum_l1Bound (S : ExprStrategy Φ R) (P : Market Φ R)
    (eval : World → Φ → R) (k : ℕ) (w : World) (N : ℕ)
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    |worldProfit P eval (shiftTrader k (S.toTrader P)) w N| ≤
      ∑ i ∈ Finset.range (N + 1), (S.day i).l1Bound := by
  unfold worldProfit
  calc |∑ i ∈ Finset.range (N + 1), dayProfit P eval (shiftTrader k (S.toTrader P)) w i|
      ≤ ∑ i ∈ Finset.range (N + 1), |dayProfit P eval (shiftTrader k (S.toTrader P)) w i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (N + 1), (S.day i).l1Bound := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold dayProfit shiftTrader
        split_ifs
        · exact (S.day i).abs_portfolioProfit_le_l1Bound P eval w i hP hw
        · rw [portfolioProfit_zero, abs_zero]
          exact (S.day i).l1Bound_nonneg

end ExprStrategy

/-! ### Generalized Efficiency Classes (`def:ec` Abstracted) & §4 ↔ §5 Bridge -/

/-- **Generalized Efficiency Class**: Abstracts polynomial-time computability (`def:ec`) into the
exact structural property needed by `TradingFirm` and `LIA` — a countably enumerable family of
causal expressible strategies. Poly-time Turing machines, $O(n^2)$ traders, bounded circuits, or
online learners all form instances. -/
structure EfficiencyClass (Φ R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  /-- The family of admissible causal expressible strategies. -/
  strategies : Set (ExprStrategy Φ R)
  /-- Countable enumeration covering `strategies` (required for `TradingFirm`). -/
  countable_cover : ∃ enum : ℕ → ExprStrategy Φ R, ∀ S ∈ strategies, ∃ k, enum k = S

namespace EfficiencyClass

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The set of realized traders produced by `E` against market `P`. -/
def toTraderClass (E : EfficiencyClass Φ R) (P : Market Φ R) : Set (Trader Φ R) :=
  { T | ∃ S ∈ E.strategies, T = S.toTrader P }

/-- **Main Bridge (`EfficiencyClass` → `LIA`)**: Any `[0, 1]`-valued market `P` satisfying the
`MarketMaker` bound against `TradingFirm` over an `EfficiencyClass`'s enumeration automatically
discharges `hcover` and `hearly_bound` (via structural `l1Bound`) and is a Logical Inductor
against all strategies in `E`. -/
theorem lia_is_logical_inductor_of_efficiencyClass [Archimedean R]
    (E : EfficiencyClass Φ R)
    {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
    (enum : ℕ → ExprStrategy Φ R)
    (hcover : ∀ S ∈ E.strategies, ∃ k, enum k = S)
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (B : ℕ → ℕ → Trader Φ R) (C : ℕ → ℕ)
    (hB : ∀ k b, Construction.IsBudgeted W eval P ((b + 1 : ℕ) : R)
      (shiftTrader k ((enum k).toTrader P)) (B k b))
    (hB_zero : ∀ k b n, n < k → B k b n = 0)
    (hcut : ∀ n, ∀ k ≤ n, ∀ b, C n < b → B k b n = shiftTrader k ((enum k).toTrader P) n)
    (htail_nonneg : ∀ k N, ∀ w ∈ W.atDay N,
      -((Finset.range (N + 1)).sup C + 2 : R) ≤
        worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w N)
    (hMM : ∀ n, ∀ w ∈ W.atDay n,
      dayProfit P eval
        (Construction.tradingFirmTrader (fun j => shiftTrader j ((enum j).toTrader P)) B C)
        w n ≤ ((1 / 2 : R)) ^ (n + 1)) :
    IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  refine Construction.lia_is_logical_inductor
    (fun k => (enum k).toTrader P) B C ?_ ?_ hB hB_zero hcut htail_nonneg hMM
  · rintro T ⟨S, hS, rfl⟩
    obtain ⟨k, rfl⟩ := hcover S hS
    exact ⟨k, rfl⟩
  · intro k
    refine ⟨∑ i ∈ Finset.range k, ((enum k).day i).l1Bound, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => ((enum k).day i).l1Bound_nonneg
    · intro i hi w hw
      calc
        dayProfit P eval ((enum k).toTrader P) w i ≤ ((enum k).day i).l1Bound :=
          (enum k).dayProfit_le_l1Bound P eval w i hP (hW0 w hw)
        _ ≤ ∑ j ∈ Finset.range k, ((enum k).day j).l1Bound :=
          Finset.single_le_sum (fun j _ => ((enum k).day j).l1Bound_nonneg)
            (Finset.mem_range.mpr hi)

/-- Explicit day-`n` budget cutoff computed purely from the structural `l1Bound`s of `enum 0..n`,
automatically discharging both `hcut` and `htail_nonneg` in `lia_is_logical_inductor`! -/
noncomputable def l1Cutoff [Archimedean R] (enum : ℕ → ExprStrategy Φ R) (n : ℕ) : ℕ :=
  let bound : R := ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ((enum k).day i).l1Bound
  Nat.find (exists_nat_gt bound)

/-- The structural cutoff controls both the large-budget orders and
the downside of the tail. This also gives finite-horizon bounds. -/
theorem l1Cutoff_spec [Archimedean R]
    {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
    (enum : ℕ → ExprStrategy Φ R)
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (B : ℕ → ℕ → Trader Φ R)
    (hB : ∀ k b, Construction.IsBudgeted W eval P ((b + 1 : ℕ) : R)
      (shiftTrader k ((enum k).toTrader P)) (B k b)) :
    (∀ n, ∀ k ≤ n, ∀ b, l1Cutoff enum n < b → B k b n = shiftTrader k ((enum k).toTrader P) n) ∧
    (∀ k N, ∀ w ∈ W.atDay N, -((Finset.range (N + 1)).sup (l1Cutoff enum) + 2 : R) ≤
      worldProfit P eval (shiftTrader k ((enum k).toTrader P)) w N) := by
  have hl1_le_cut : ∀ n k, k ≤ n →
      ∑ i ∈ Finset.range (n + 1), ((enum k).day i).l1Bound < (l1Cutoff enum n : R) := by
    intro n k hkn
    have hgt :
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ((enum j).day i).l1Bound <
          (l1Cutoff enum n : R) :=
      Nat.find_spec (exists_nat_gt _)
    have hle : ∑ i ∈ Finset.range (n + 1), ((enum k).day i).l1Bound ≤
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), ((enum j).day i).l1Bound :=
      Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg fun i _ => ((enum j).day i).l1Bound_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    exact lt_of_le_of_lt hle hgt
  constructor
  · intro n k hkn b hcb
    refine (hB k b).eq_of_gt n fun m hmn w hw => ?_
    have habs := (enum k).abs_worldProfit_shift_le_sum_l1Bound P eval k w m hP
      (hW0 w (W.anti (Nat.zero_le m) hw))
    have hsum_mono : ∑ i ∈ Finset.range (m + 1), ((enum k).day i).l1Bound ≤
        ∑ i ∈ Finset.range (n + 1), ((enum k).day i).l1Bound :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hmn 1))
        (fun i _ _ => ((enum k).day i).l1Bound_nonneg)
    have hcut_lt := hl1_le_cut n k hkn
    have hcb' : (l1Cutoff enum n : R) < ((b + 1 : ℕ) : R) := by
      exact_mod_cast (by omega : l1Cutoff enum n < b + 1)
    linarith [(abs_le.mp habs).1]
  · intro k N w hw
    by_cases hkN : k ≤ N
    · have habs := (enum k).abs_worldProfit_shift_le_sum_l1Bound P eval k w N hP
        (hW0 w (W.anti (Nat.zero_le N) hw))
      have hcut_lt := hl1_le_cut N k hkN
      have hsup : (l1Cutoff enum N : R) ≤
          (((Finset.range (N + 1)).sup (l1Cutoff enum) : ℕ) : R) := by
        exact_mod_cast
          Finset.le_sup (f := l1Cutoff enum) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      linarith [(abs_le.mp habs).1]
    · rw [worldProfit_shiftTrader_lt P eval k _ w (not_le.mp hkN)]
      have hnn : (0 : R) ≤ (((Finset.range (N + 1)).sup (l1Cutoff enum) : ℕ) : R) :=
        Nat.cast_nonneg _
      linarith

/-- **Cutoff-Free `EfficiencyClass` → `LIA` Bridge**:
Using `l1Cutoff enum` derived from structural `l1Bound`s, `hcut` and `htail_nonneg` are
**automatically discharged**! Only `hcover`, `[0, 1]`-boundedness, `IsBudgeted`, and the
`MarketMaker` bound remain. -/
theorem lia_is_logical_inductor_of_efficiencyClass_clean [Archimedean R]
    (E : EfficiencyClass Φ R)
    {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
    (enum : ℕ → ExprStrategy Φ R)
    (hcover : ∀ S ∈ E.strategies, ∃ k, enum k = S)
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (B : ℕ → ℕ → Trader Φ R)
    (hB : ∀ k b, Construction.IsBudgeted W eval P ((b + 1 : ℕ) : R)
      (shiftTrader k ((enum k).toTrader P)) (B k b))
    (hB_zero : ∀ k b n, n < k → B k b n = 0)
    (hMM : ∀ n, ∀ w ∈ W.atDay n,
      dayProfit P eval
        (Construction.tradingFirmTrader (fun j => shiftTrader j ((enum j).toTrader P)) B
          (l1Cutoff enum))
        w n ≤ ((1 / 2 : R)) ^ (n + 1)) :
    IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  obtain ⟨hcut, htail⟩ := l1Cutoff_spec enum hP hW0 B hB
  exact lia_is_logical_inductor_of_efficiencyClass E enum hcover hP hW0 B (l1Cutoff enum)
    hB hB_zero hcut htail hMM

end EfficiencyClass

/-! ### Continuous-Ramp Linear Constraint Strategy as a Concrete `ExprStrategy` -/

section LinearRampStrategy

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Expressible strategy for a shifted continuous ramp shorting a list of `(φ, c)` terms whenever
`∑ c * P n φ` exceeds `bound + ε / 2`. -/
def linearRampShortStrategy (terms : List (Φ × R)) (bound ε : R) (t : ℕ) :
    ExprStrategy Φ R where
  day n :=
    if t ≤ n then
      let scoreFeat : ExpressibleFeature Φ R :=
        ExpressibleFeature.sumList (terms.map fun p => .mul (.const p.2) (.price n p.1))
      let wtFeat : ExpressibleFeature Φ R :=
        ExpressibleFeature.ctsIndGtFeature (ε / 2) scoreFeat (.const (bound + ε / 2))
      ⟨terms.map fun p => (p.1, .mul (.const (-p.2)) wtFeat)⟩
    else
      ⟨[]⟩
  causal n := by
    split_ifs with hnt
    · have hscore_rank :
          (ExpressibleFeature.sumList
            (terms.map fun p => ExpressibleFeature.mul (.const p.2) (.price n p.1))).rank ≤ n := by
        apply ExpressibleFeature.rank_sumList_le
        intro f hf
        rcases List.mem_map.mp hf with ⟨p, _, rfl⟩
        simp [ExpressibleFeature.rank]
      have hwt_rank :
          (ExpressibleFeature.ctsIndGtFeature (ε / 2)
            (ExpressibleFeature.sumList
              (terms.map fun p => ExpressibleFeature.mul (.const p.2) (.price n p.1)))
            (.const (bound + ε / 2))).rank ≤ n := by
        rw [ExpressibleFeature.rank_ctsIndGtFeature]
        simp [ExpressibleFeature.rank, hscore_rank]
      unfold DayStrategy.rank
      have hfold_rank : ∀ (L : List (Φ × R)) (wt : ExpressibleFeature Φ R),
          wt.rank ≤ n →
          (L.map fun p => (p.1, ExpressibleFeature.mul (.const (-p.2)) wt)).foldr
            (fun p acc => max p.2.rank acc) 0 ≤ n := by
        intro L wt hwt
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.foldr_cons, ExpressibleFeature.rank, max_le_iff]
          exact ⟨⟨Nat.zero_le n, hwt⟩, ih⟩
      exact hfold_rank terms _ hwt_rank
    · simp [DayStrategy.rank]

/-- **§4 ↔ §5 Closed Loop Theorem**: If `P` is a logical inductor against an `EfficiencyClass E`
containing `linearRampShortStrategy`, then any linear upper bound holding on `W.atDay n` (for
`n ≥ t`) holds asymptotically for `P`! -/
theorem eventually_linear_le_expr [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (terms : List (Φ × R)) (bound : R) (t : ℕ)
    (hworld : ∀ n ≥ t, ∀ w ∈ W.atDay n, (terms.map fun p => p.2 * eval w p.1).sum ≤ bound)
    {ε : R} (hε : 0 < ε)
    (hmem : linearRampShortStrategy terms bound ε t ∈ E.strategies) :
    ∃ N : ℕ, ∀ n ≥ N, (terms.map fun p => p.2 * P n p.1).sum < bound + ε := by
  by_contra hnot
  push Not at hnot
  rcases hW with ⟨w₀, hw₀⟩
  let δ : R := ε / 2
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let S := linearRampShortStrategy terms bound ε t
  let T := S.toTrader P
  have hT_mem : T ∈ E.toTraderClass P := ⟨S, hmem, rfl⟩
  have hfold_profit : ∀ (L : List (Φ × R)) (wt : R) (w : World) (n : ℕ),
      portfolioProfit P eval
        (L.foldr (fun p acc => Finsupp.single p.1 (-p.2 * wt) + acc) 0) w n =
      wt * ((L.map fun p => p.2 * P n p.1).sum - (L.map fun p => p.2 * eval w p.1).sum) := by
    intro L wt w n
    induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [portfolioProfit_add, portfolioProfit_single, ih]
      ring
  have hday_eq : ∀ n (w : World),
      dayProfit P eval T w n =
      if t ≤ n then
        ctsIndGt δ ((terms.map fun p => p.2 * P n p.1).sum) (bound + δ) *
          ((terms.map fun p => p.2 * P n p.1).sum - (terms.map fun p => p.2 * eval w p.1).sum)
      else 0 := by
    intro n w
    unfold dayProfit T ExprStrategy.toTrader S linearRampShortStrategy
    by_cases hnt : t ≤ n
    · simp only [hnt, ↓reduceIte]
      dsimp only [DayStrategy.toPortfolio]
      have hfold_map : ∀ (L : List (Φ × R)) (wtFeat : ExpressibleFeature Φ R),
          (L.map fun p => (p.1, ExpressibleFeature.mul (.const (-p.2)) wtFeat)).foldr
            (fun p acc => Finsupp.single p.1 (p.2.eval P) + acc) 0 =
          L.foldr (fun p acc => Finsupp.single p.1 (-p.2 * wtFeat.eval P) + acc) 0 := by
        intro L wtFeat
        induction L with
        | nil => rfl
        | cons p ps ih =>
          simp only [List.map_cons, List.foldr_cons, ExpressibleFeature.eval, ih]
      have heval_score :
          (ExpressibleFeature.sumList
            (terms.map fun q => ExpressibleFeature.mul (.const q.2) (.price n q.1))).eval P =
          (terms.map fun q => q.2 * P n q.1).sum := by
        rw [ExpressibleFeature.eval_sumList, List.map_map]
        congr 1
      rw [hfold_map, hfold_profit]
      simp only [ExpressibleFeature.eval_ctsIndGtFeature, ExpressibleFeature.eval, heval_score, δ]
    · simp [hnt, DayStrategy.toPortfolio]
  have hexp : ExploitsStream W eval P T := by
    refine exploitsStream_of_nonneg_and_inf_gain hw₀ hε ?_ ?_
    · intro n w hw
      rw [hday_eq n w]
      split_ifs with hnt
      · have hwt_nn := ctsIndGt_nonneg δ ((terms.map fun p => p.2 * P n p.1).sum) (bound + δ)
        by_cases hpos : 0 < ctsIndGt δ ((terms.map fun p => p.2 * P n p.1).sum) (bound + δ)
        · have hgt := lt_of_ctsIndGt_pos hδ hpos
          have hw' := hworld n hnt w hw
          exact mul_nonneg hwt_nn (by linarith)
        · have hz : ctsIndGt δ ((terms.map fun p => p.2 * P n p.1).sum) (bound + δ) = 0 :=
            le_antisymm (not_lt.mp hpos) hwt_nn
          simp [hz]
      · exact le_rfl
    · intro N
      obtain ⟨n, hn, hsc⟩ := hnot (max N t)
      have hnt : t ≤ n := le_trans (le_max_right N t) hn
      have hN : N ≤ n := le_trans (le_max_left N t) hn
      refine ⟨n, hN, ?_⟩
      rw [hday_eq n w₀, ite_eq_left_iff.mpr (fun h => absurd hnt h)]
      have hge : bound + δ + δ ≤ (terms.map fun p => p.2 * P n p.1).sum := by dsimp [δ]; linarith
      rw [ctsIndGt_eq_one_of_ge hδ hge, one_mul]
      linarith [hworld n hnt w₀ (W.limit_subset n hw₀)]
  exact hLI T hT_mem hexp

end LinearRampStrategy

end Rati.LogicalInduction
