/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastBook

/-!
# From forecasts to wagers at arbitrary odds

A predictor specifies conditional probabilities on the whole binary tree.
Its likelihood ratio against the quoted law is the capital of a
self-financing trader. Both children count at each visited node, even
when the realized branch is the cheaper one.
-/

namespace Rati.LogicalInduction.Forecast

abbrev Rule := Word → ℚ

def Proper (f : Rule) : Prop := ∀ w, 0 ≤ f w ∧ f w ≤ 1

def Interior (p : Rule) : Prop := ∀ w, 0 < p w ∧ p w < 1

def coin : Rule := fun _ => 1/2

theorem coin_interior : Interior coin := fun _ => by norm_num [coin]

def mass (p : ℚ) (b : Bool) : ℚ := if b then p else 1-p

theorem mass_nonneg {f : Rule} (hf : Proper f) (w : Word) (b : Bool) :
    0 ≤ mass (f w) b := by
  cases b
  · exact sub_nonneg.mpr (hf w).2
  · exact (hf w).1

theorem mass_pos {p : Rule} (hp : Interior p) (w : Word) (b : Bool) :
    0 < mass (p w) b := by
  cases b
  · exact sub_pos.mpr (hp w).2
  · exact (hp w).1

/-- Payoff from buying one share at today's price. -/
def edge (p : ℚ) (b : Bool) : ℚ := bit b - p

/-- Settled profit of a stake rule, with no initial capital included. -/
def balance (p q : Rule) (w : Word) : ℚ :=
  ∑ i ∈ Finset.range w.length, q (w.take i) * edge (p (w.take i)) (read w i)

/-- Ratio of sequence probabilities. All probabilities are rational.
The competing forecaster may place probability zero on either child. -/
def capital (p f : Rule) (w : Word) : ℚ :=
  ∏ i ∈ Finset.range w.length, mass (f (w.take i)) (read w i) / mass (p (w.take i)) (read w i)

theorem balance_past (p q : Rule) (x : Path) (n : ℕ) :
    balance p q (past x n) =
      ∑ i ∈ Finset.range n, q (past x i) * edge (p (past x i)) (x i) := by
  rw [balance, past_length]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [take_past x h.le, read_past x h]

theorem capital_past (p f : Rule) (x : Path) (n : ℕ) :
    capital p f (past x n) =
      ∏ i ∈ Finset.range n, mass (f (past x i)) (x i) / mass (p (past x i)) (x i) := by
  rw [capital, past_length]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h := Finset.mem_range.mp hi
  rw [take_past x h.le, read_past x h]

theorem end_bit (w : Word) (b : Bool) : read (w ++ [b]) w.length = b := by
  simp [read]

theorem end_word (w : Word) (b : Bool) : past (read (w ++ [b])) w.length = w := by
  conv_rhs => rw [← List.take_left (l₁ := w) (l₂ := [b])]
  rw [← take_past (n := (w ++ [b]).length) _ (by simp), past_read]

@[simp] theorem balance_nil (p q : Rule) : balance p q [] = 0 := by simp [balance]

@[simp] theorem capital_nil (p f : Rule) : capital p f [] = 1 := by simp [capital]

theorem balance_snoc (p q : Rule) (w : Word) (b : Bool) :
    balance p q (w ++ [b]) = balance p q w + q w * edge (p w) b := by
  conv_lhs => rw [← past_read (w ++ [b]), List.length_append, List.length_singleton,
    balance_past, Finset.sum_range_succ, ← balance_past, end_word, end_bit]

theorem capital_snoc (p f : Rule) (w : Word) (b : Bool) :
    capital p f (w ++ [b]) = capital p f w * (mass (f w) b / mass (p w) b) := by
  conv_lhs => rw [← past_read (w ++ [b]), List.length_append, List.length_singleton,
    capital_past, Finset.prod_range_succ, ← capital_past, end_word, end_bit]

variable {p f q : Rule} {x : Path}

theorem capital_nonneg (hp : Interior p) (hf : Proper f) (w : Word) : 0 ≤ capital p f w :=
  Finset.prod_nonneg fun _ _ => div_nonneg (mass_nonneg hf _ _) (mass_pos hp _ _).le

/-- A price-weighted fair game on the entire tree. -/
structure Martingale (p d : Rule) : Prop where
  nonneg : ∀ w, 0 ≤ d w
  fair : ∀ w, p w * d (w ++ [true]) + (1-p w) * d (w ++ [false]) = d w

theorem capital_game (hp : Interior p) (hf : Proper f) : Martingale p (capital p f) where
  nonneg := capital_nonneg hp hf
  fair w := by
    have ha := (hp w).1.ne'
    have hb := (sub_pos.mpr (hp w).2).ne'
    rw [capital_snoc, capital_snoc]
    simp only [mass, Bool.false_eq_true, ↓reduceIte]
    field_simp
    ring

/-- Fund both branches of the alternative forecast at exactly their
likelihood-ratio values. -/
def invest (p f : Rule) : Rule := fun w =>
  capital p f w * (f w - p w) / (p w * (1-p w))

theorem replication (hp : Interior p) (f : Rule) (w : Word) (b : Bool) :
    capital p f w + invest p f w * edge (p w) b = capital p f (w ++ [b]) := by
  have ha := (hp w).1.ne'
  have hb := (sub_pos.mpr (hp w).2).ne'
  rw [capital_snoc, invest, edge]
  cases b <;> simp [mass, bit] <;> field_simp <;> ring

theorem financed (hp : Interior p) (f : Rule) (w : Word) :
    1 + balance p (invest p f) w = capital p f w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih => rw [balance_snoc, ← add_assoc, ih, replication hp]

/-- Stake only on the new bit. The market may carry any other quotes. -/
noncomputable def wager (x : Path) (q : Rule) : Trader ℕ ℚ := fun n =>
  Finsupp.single n (q (past x n))

def Quotes (x : Path) (P : Market ℕ ℚ) (p : Rule) : Prop := ∀ n, P n n = p (past x n)

theorem fair_quotes (x : Path) : Quotes x (fair x) coin := fun n => by simp [fair, coin]

theorem wager_mark {P : Market ℕ ℚ} (h : Quotes x P p) (q : Rule) {w : Path} {n : ℕ}
    (hw : w ∈ (live x).atDay n) :
    worldProfit P payoff (wager x q) w n =
      balance p q (past x n ++ [w n]) := by
  rw [worldProfit, Finset.sum_range_succ, balance_snoc, balance_past]
  unfold Quotes at h
  simp only [dayProfit, wager, portfolioProfit_single, h, payoff, edge]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [hw i (Finset.mem_range.mp hi)]

theorem possible (x : Path) (n : ℕ) (b : Bool) :
    ∃ w ∈ (live x).atDay n, w n = b :=
  ⟨fun i => if i < n then x i else b, fun i hi => by simp [hi], by simp⟩

/-- Success of a fair game at children of actually visited histories. -/
def Peaks (d : Rule) (x : Path) : Prop := ∀ M : ℚ, ∃ n b, M < d (past x n ++ [b])

theorem invest_iff {P : Market ℕ ℚ} (h : Quotes x P p) (hp : Interior p) (hf : Proper f) :
    ExploitsStream (live x) payoff P (wager x (invest p f)) ↔ Peaks (capital p f) x := by
  constructor
  · intro H M
    obtain ⟨n, w, hw, hM⟩ := H.2 (M-1)
    rw [wager_mark h _ hw] at hM
    exact ⟨n, w n, by rw [← financed hp]; linarith⟩
  · intro H
    constructor
    · refine ⟨1, fun n w hw => ?_⟩
      rw [wager_mark h _ hw]
      linarith [financed hp f (past x n ++ [w n]), capital_nonneg hp hf (past x n ++ [w n])]
    · intro M
      obtain ⟨n, b, hM⟩ := H (M+1)
      obtain ⟨w, hw, hb⟩ := possible x n b
      refine ⟨n, w, hw, ?_⟩
      rw [wager_mark h _ hw, hb]
      rw [← financed hp] at hM
      linarith

end Rati.LogicalInduction.Forecast
