/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadStage
import Rati.LogicalInduction.EffectiveTraderDiagonal

/-!
# Turning infinitely many active dates into exploitation

At an active date the trader compares the fresh discount to a single
threshold set by the number of earlier sales. It either buys half a
share or sells half a share for each sale so far, including this one.
Half the budget covers the open purchase. The other half funds a
geometrically decreasing allowance for each sale.

The time needed to force a profit can be measured entirely in active
dates. Neither their spacing nor the behavior of other quotes matters.
-/

namespace Rati.LogicalInduction.Compact.Pulse

open OpenFrontier Universal.Effective
open Diagonal (discount orders mark profit marks_iff)
open Spread.Stage (count past)
open Moving.Gate (limit_unit limit_anti)

variable {fire other : ℕ → Bool} {P Q : Market ℕ ℚ} {n : ℕ}

/-- Number of active dates strictly before the given date. -/
def fired (fire : ℕ → Bool) : ℕ → ℕ := count (fun i _ => fire i)

/-- The sole current price test on an active date. -/
def hit (fire : ℕ → Bool) (P : Market ℕ ℚ) (i k : ℕ) : Bool :=
  fire i && decide (discount P i ≤ Signal.limit k)

/-- Only the previous sale count has to be carried between dates. -/
def sales (fire : ℕ → Bool) (P : Market ℕ ℚ) : ℕ → ℕ := count (hit fire P)

def quantity (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) : ℚ :=
  let k := sales fire P n
  if hit fire P n k then -((k : ℚ) + 1) / 2 else if fire n then 1 / 2 else 0

/-- Construct the singleton order with decidable support so that both
the quantity and the portfolio can be evaluated. -/
def trade (fire : ℕ → Bool) (P : Market ℕ ℚ) : Trader ℕ ℚ := fun n =>
  let x := quantity fire P n
  { support := if x = 0 then ∅ else {n}
    toFun := fun j => if n = j then x else 0
    mem_support_toFun := by
      intro j
      by_cases eq : n = j <;> by_cases zero : x = 0 <;> simp [eq, zero, Ne.symm] }

theorem trade_eq (fire : ℕ → Bool) (P : Market ℕ ℚ) :
    trade fire P = orders (quantity fire P) := by
  funext n
  ext j
  exact (Finsupp.single_apply (a := n) (a' := j)).symm

theorem off (skip : fire n = false) : trade fire P n = 0 := by
  simp [trade_eq, orders, quantity, hit, skip]

theorem sales_congr (same : ∀ i < n, fire i = other i)
    (diag : ∀ i < n, P i i = Q i i) : sales fire P n = sales other Q n := by
  refine past _ fun i lt => ?_
  funext k
  simp only [hit, discount, same i lt, diag i lt]
  rfl

theorem congr (same : ∀ i ≤ n, fire i = other i)
    (diag : ∀ i ≤ n, P i i = Q i i) : trade fire P n = trade other Q n := by
  have eq := sales_congr (n := n) (fun i lt => same i lt.le) (fun i lt => diag i lt.le)
  simp only [trade_eq, orders, quantity, eq, hit, discount, same n le_rfl, diag n le_rfl]
  rfl

theorem causal (fire : ℕ → Bool) : IsCausal (trade fire) :=
  fun _ _ _ agree => congr (fun _ _ => rfl) fun i le => congrFun (agree i le) _

private theorem fired_step (fire : ℕ → Bool) (n : ℕ) :
    fired fire (n + 1) = if fire n then fired fire n + 1 else fired fire n := by
  rw [fired, count]

private theorem sales_step (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    sales fire P (n + 1) =
      if hit fire P n (sales fire P n) then sales fire P n + 1 else sales fire P n := by
  rw [sales, count]

private theorem sale (sold : hit fire P n (sales fire P n)) :
    fire n = true ∧ quantity fire P n = -((sales fire P n : ℚ) + 1) / 2 ∧
      -((1 / 2 : ℚ) ^ (sales fire P n + 1)) ≤ 2 * (quantity fire P n * discount P n) := by
  have ok := Bool.and_eq_true_iff.mp sold
  have cap := (le_div_iff₀' (by positivity : 0 < (sales fire P n : ℚ) + 1)).mp
    (of_decide_eq_true ok.2)
  rw [quantity]
  simp only [ite_eq_left sold]
  exact ⟨ok.1, trivial, by linarith only [cap]⟩

private theorem buy (on : fire n = true) (miss : ¬ hit fire P n (sales fire P n)) :
    Signal.limit (sales fire P n) ≤ discount P n ∧ quantity fire P n = 1 / 2 := by
  refine ⟨le_of_not_ge fun lo => miss ?_, by simp [quantity, miss, on]⟩
  simp [hit, on, lo]

private theorem size (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    -(sales fire P (n + 1) : ℚ) ≤ 2 * quantity fire P n ∧ 2 * quantity fire P n ≤ 1 := by
  rw [sales_step]
  split
  next sold =>
    rw [(sale sold).2.1, Nat.cast_succ]
    constructor <;> linarith only [Nat.cast_nonneg (α := ℚ) (sales fire P n)]
  next miss =>
    simp only [quantity, ite_eq_right miss]
    split <;> constructor <;> linarith

/-- All-true profit just before the given date. -/
def cash (fire : ℕ → Bool) (P : Market ℕ ℚ) :=
  mark (discount P) (quantity fire P)

private theorem change (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    cash fire P (n + 1) = cash fire P n + quantity fire P n * discount P n :=
  Finset.sum_range_succ _ _

/-- Credit all purchases at any common lower rate and retain the
unspent geometric reserve. This estimate holds for arbitrary quotes. -/
theorem progress {q : ℚ} (rate : ∀ i < n, q ≤ Signal.limit (sales fire P i)) :
    (1 / 2 : ℚ) ^ sales fire P n + ((fired fire n : ℚ) - sales fire P n) * q ≤
      1 + 2 * cash fire P n := by
  induction n with
  | zero => simp [fired, sales, count, cash, mark]
  | succ n ih =>
    have prev := ih (fun i hi => rate i (Nat.lt_succ_of_lt hi))
    rw [change, fired_step, sales_step]
    by_cases sold : hit fire P n (sales fire P n)
    · obtain ⟨on, _, low⟩ := sale sold
      rw [ite_eq_left sold, ite_eq_left on, Nat.cast_succ, Nat.cast_succ, pow_succ]
      rw [pow_succ] at low
      linarith only [prev, low]
    rw [ite_eq_right sold]
    split
    next on =>
      obtain ⟨earn, eq⟩ := buy on sold
      rw [eq, Nat.cast_succ]
      linarith only [prev, (rate n (Nat.lt_succ_self _)).trans earn]
    next off =>
      simpa [quantity, sold, off] using prev

theorem reserve (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    -1 ≤ 2 * cash fire P n := by
  have low := progress (fire := fire) (P := P) (n := n) (fun _ _ => (limit_unit _).1.le)
  have unused : 0 ≤ (1 / 2 : ℚ) ^ sales fire P n := by positivity
  linarith only [low, unused]

theorem floor (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ)
    (w : ℕ → Bool) (live : w ∈ bits.atDay n) :
    -1 ≤ worldProfit P bitPayoff (trade fire P) w n := by
  rw [trade_eq, profit P _ n live]
  have low := reserve fire P (n + 1)
  unfold cash at low
  split <;> linarith only [low, (size fire P n).2]

private theorem upper_cash (fire : ℕ → Bool) (unit : ∀ i, 0 ≤ P i i ∧ P i i ≤ 1) (n : ℕ) :
    2 * cash fire P n + sales fire P n ≤ fired fire n := by
  induction n with
  | zero => simp [cash, mark, fired, sales, count]
  | succ n ih =>
    rw [change, sales_step, fired_step]
    by_cases sold : hit fire P n (sales fire P n)
    · obtain ⟨on, eq, _⟩ := sale sold
      have short : quantity fire P n ≤ 0 := by
        rw [eq]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
      have cost := mul_nonpos_of_nonpos_of_nonneg short (sub_nonneg.mpr (unit n).2)
      rw [ite_eq_left sold, ite_eq_left on, Nat.cast_succ, Nat.cast_succ]
      unfold discount
      linarith only [ih, cost]
    rw [ite_eq_right sold]
    split
    next on =>
      rw [(buy on sold).2, Nat.cast_succ, discount]
      linarith only [ih, (unit n).1]
    next off => simpa [quantity, sold, off] using ih

/-- The upper bound for unit diagonal quotes is sharp. A price of
zero at every active date earns half a unit per activation. -/
theorem ceiling (fire : ℕ → Bool) (unit : ∀ i, 0 ≤ P i i ∧ P i i ≤ 1) (n : ℕ)
    (w : ℕ → Bool) (live : w ∈ bits.atDay n) :
    worldProfit P bitPayoff (trade fire P) w n ≤ fired fire (n + 1) / (2 : ℚ) := by
  rw [trade_eq, profit P _ n live]
  have high := upper_cash fire unit (n + 1)
  unfold cash at high
  split
  · linarith only [high, Nat.cast_nonneg (α := ℚ) (sales fire P (n + 1))]
  linarith only [high, (size fire P n).1]

theorem ceiling_sharp (fire : ℕ → Bool) (n : ℕ) :
    worldProfit 0 bitPayoff (trade fire 0) (fun _ => true) n = fired fire (n + 1) / (2 : ℚ) := by
  have exact_cash (m : ℕ) : cash fire 0 m = fired fire m / (2 : ℚ) := by
    induction m with
    | zero => simp [cash, mark, fired, count]
    | succ m ih =>
      have small : Signal.limit (sales fire 0 m) < 1 :=
        (limit_anti (Nat.zero_le _)).trans_lt (by norm_num [Signal.limit])
      have miss : hit fire 0 m (sales fire 0 m) = false := by
        simp [hit, discount, small.not_ge]
      rw [change, ih, fired_step, quantity]
      cases fire m <;> simp [miss, discount]
      ring
  rw [trade_eq, profit _ _ _ (fun _ _ => rfl), ite_eq_left rfl]
  exact exact_cash _

private theorem bounded_sales {k : ℕ} {B : ℚ} (target : 2 * B + 1 ≤ k)
    (bound : ∀ i ≤ n, ∀ w ∈ bits.atDay i, worldProfit P bitPayoff (trade fire P) w i ≤ B) :
    ∀ j ≤ n + 1, sales fire P j ≤ k := by
  intro j le
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [sales_step]
    split
    next sold =>
      have last : (fun i => decide (i < j)) ∈ bits.atDay j := fun i hi => by simp [hi]
      have high := bound j (Nat.le_of_succ_le_succ le) _ last
      rw [trade_eq, profit _ _ _ last, (sale sold).2.1] at high
      simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte] at high
      have low := reserve fire P (j + 1)
      unfold cash at low
      apply Nat.cast_le (α := ℚ) |>.mp
      rw [Nat.cast_succ]
      linarith only [high, low, target]
    exact ih (Nat.le_of_succ_le le)

/-- A ceiling until date `n` bounds the number of active dates
through `n`. Sales are limited by the possible zero settlement
and all purchases earn at least half the threshold at stage `k`. -/
theorem budget {k : ℕ} {B : ℚ} (target : 2 * B + 1 ≤ k)
    (bound : ∀ i ≤ n, ∀ w ∈ bits.atDay i, worldProfit P bitPayoff (trade fire P) w i ≤ B) :
    ((fired fire (n + 1) : ℚ) - k) * Signal.limit k ≤ 2 * B + 1 := by
  have few := bounded_sales target bound
  have total := progress (n := n + 1) (fun i lt => limit_anti (few i lt.le))
  have unused : 0 ≤ (1 / 2 : ℚ) ^ sales fire P (n + 1) := by positivity
  have high := bound n le_rfl (fun _ => true) (fun _ _ => rfl)
  rw [trade_eq, profit _ _ _ (fun _ _ => rfl), ite_eq_left rfl] at high
  have pay := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℚ) |>.mpr (few _ le_rfl)) (limit_unit k).1.le
  unfold cash at total
  linarith only [high, unused, pay, total]

/-- A single number of firings forces a peak above the requested
target for all price paths and all schedules. -/
theorem deadline (B : ℚ) :
    ∃ K : ℕ, ∀ (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ), K ≤ fired fire (n + 1) →
      ∃ i ≤ n, ∃ w ∈ bits.atDay i, B < worldProfit P bitPayoff (trade fire P) w i := by
  obtain ⟨k, target⟩ := exists_nat_gt (2 * B + 1)
  obtain ⟨K, extra⟩ := exists_nat_gt ((2 * B + 1) / Signal.limit k + k)
  refine ⟨K, fun fire P n enough => ?_⟩
  by_contra! bound
  have high := extra.trans_le (Nat.cast_le (α := ℚ) |>.mpr enough)
  exact ((div_lt_iff₀ (limit_unit k).1).mp (lt_sub_iff_add_lt.mpr high)).not_ge
    (budget target.le bound)

theorem fired_mono (fire : ℕ → Bool) : Monotone (fired fire) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [fired_step]
  split <;> omega

theorem enough (often : ∀ N, ∃ i ≥ N, fire i = true) (K : ℕ) : ∃ n, K ≤ fired fire (n + 1) := by
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, seen⟩ := ih
    obtain ⟨i, late, yes⟩ := often (n + 1)
    refine ⟨i, ?_⟩
    rw [fired_step, ite_eq_left yes]
    exact Nat.succ_le_succ (seen.trans (fired_mono fire late))

/-- With finitely many active dates there are only finitely many
possible marks, even for quotes outside the unit interval. -/
theorem bounded_of_stop (P : Market ℕ ℚ) {N : ℕ} (stop : ∀ i ≥ N, fire i = false) :
    ∃ B : ℚ, ∀ n w, w ∈ bits.atDay n → worldProfit P bitPayoff (trade fire P) w n ≤ B := by
  have quiet (i : ℕ) (late : N ≤ i) : quantity fire P i = 0 := by
    simp [quantity, hit, stop i late]
  have settled (i : ℕ) (late : N ≤ i) : cash fire P i = cash fire P N := by
    induction i, late using Nat.le_induction with
    | base => rfl
    | succ i le ih => rw [change, quiet i le, zero_mul, add_zero, ih]
  let peak (i : ℕ) := max (cash fire P (i + 1)) (cash fire P (i + 1) - quantity fire P i)
  have last : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨k, _, high⟩ := (Finset.range (N + 1)).exists_max_image peak ⟨N, last⟩
  have cap (i : ℕ) : peak i ≤ peak k := by
    rcases le_total i N with early | late
    · exact high i (Finset.mem_range.mpr (Nat.lt_succ_of_le early))
    have eq : peak i = peak N := by
      simp only [peak, settled _ (late.trans (Nat.le_succ _)), settled _ (Nat.le_succ N),
        quiet i late, quiet N le_rfl]
    exact eq.trans_le (high N last)
  rw [trade_eq]
  exact ⟨peak k, (marks_iff P _ (· ≤ peak k)).mpr fun i => max_le_iff.mp (cap i)⟩

/-- On every rational market the trader exploits exactly when
there are arbitrarily late active dates. -/
theorem wins (fire : ℕ → Bool) (P : Market ℕ ℚ) :
    ExploitsStream bits bitPayoff P (trade fire P) ↔ ∀ N, ∃ n ≥ N, fire n = true := by
  constructor
  · intro win
    by_contra! stop
    obtain ⟨N, done⟩ := stop
    obtain ⟨B, cap⟩ := bounded_of_stop (fire := fire) P (N := N) (by simpa using done)
    obtain ⟨n, w, live, high⟩ := win.2 B
    exact high.not_ge (cap n w live)
  intro often
  refine ⟨⟨1, floor fire P⟩, fun B => ?_⟩
  obtain ⟨K, force⟩ := deadline B
  obtain ⟨n, seen⟩ := enough often K
  obtain ⟨i, _, w, live, high⟩ := force fire P n seen
  exact ⟨i, w, live, high⟩

end Rati.LogicalInduction.Compact.Pulse
