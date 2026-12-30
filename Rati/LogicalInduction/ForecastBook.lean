/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalAffine

/-!
# Risk of an arbitrary book of forward claims

A binary sequence is disclosed one bit at a time. Any unresolved bit costs
one half. A trader may place, offset and close arbitrarily many positions
before settlement. The exact worst and best marks are realized by choosing
each pending bit against or with the *net* position. This includes worlds
that will disappear before tomorrow.
-/

namespace Rati.LogicalInduction.Forecast

open Universal

abbrev Path := ℕ → Bool
abbrev Word := List Bool

def past (x : Path) (n : ℕ) : Word := (List.range n).map x

@[simp] theorem past_length (x : Path) (n : ℕ) : (past x n).length = n := by simp [past]

@[simp] theorem past_zero (x : Path) : past x 0 = [] := rfl

theorem past_succ (x : Path) (n : ℕ) : past x (n+1) = past x n ++ [x n] := by
  simp [past, List.range_succ]

def read (w : Word) (i : ℕ) : Bool := w[i]?.getD false

theorem read_past {i n : ℕ} (x : Path) (h : i < n) : read (past x n) i = x i := by
  simp [read, past, List.getElem?_range h]

theorem take_past {i n : ℕ} (x : Path) (h : i ≤ n) : (past x n).take i = past x i := by
  simp [past, ← List.map_take, min_eq_left h]

@[simp] theorem past_read (w : Word) : past (read w) w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [past, read, List.getElem?_eq_getElem hj]

def live (x : Path) : WorldStream Path where
  atDay n := {w | ∀ i < n, w i = x i}
  anti _ _ h _ hw i hi := hw i (hi.trans_le h)

def bit (b : Bool) : ℚ := if b then 1 else 0

def payoff (w : Path) (i : ℕ) : ℚ := bit (w i)

def fair (x : Path) : Market ℕ ℚ := fun n i => if i < n then payoff x i else 1/2

/-- Position outstanding just before settlement, including older orders. -/
noncomputable def net (T : Trader ℕ ℚ) (n : ℕ) : ℚ := holdings T n n

/-- Cumulative profit on settled claims at the opening of the day. -/
def cash (x : Path) (q : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, q i * (bit (x i) - 1/2)

theorem cash_succ (x : Path) (q : ℕ → ℚ) (n : ℕ) :
    cash x q (n+1) = cash x q n + q n * (bit (x n) - 1/2) := Finset.sum_range_succ _ _

/-- The exact liability of positions still to settle. -/
def reserve (p : Portfolio ℕ ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ p.support, if i < n then 0 else |p i| / 2

theorem reserve_le (p : Portfolio ℕ ℚ) (n : ℕ) :
    |p n| / 2 ≤ reserve p n := by
  have hn (i : ℕ) (_ : i ∈ p.support) : (0 : ℚ) ≤ if i < n then 0 else |p i| / 2 := by
    split <;> positivity
  by_cases h : n ∈ p.support
  · simpa [reserve] using Finset.single_le_sum hn h
  · rw [Finsupp.notMem_support_iff.mp h, abs_zero, zero_div]
    exact Finset.sum_nonneg hn

theorem mark (x : Path) (T : Trader ℕ ℚ) (w : Path) (n : ℕ) :
    worldProfit (fair x) payoff T w n =
      cash x (net T) n + portfolioProfit (fair x) payoff (holdings T n) w n := by
  have h (i : ℕ) : tick (fair x) i (holdings T i) = net T i * (bit (x i) - 1/2) := by
    have e : fair x (i+1) - fair x i = Pi.single i (bit (x i) - 1/2) := by
      funext j
      rcases lt_trichotomy j i with hj|rfl|hj
      · simp [fair, hj, hj.trans (Nat.lt_succ_self i), Pi.single_eq_of_ne hj.ne]
      · simp [fair, payoff]
      · simp [fair, Nat.not_lt.mpr hj.le, Nat.not_lt.mpr hj, Pi.single_eq_of_ne hj.ne']
    rw [tick, ← value_sub_left, e, value_single_left]
    rfl
  simpa only [rebalance_holdings, h, cash] using accounting (fair x) payoff (holdings T) w n

variable {x w : Path} {n : ℕ}

theorem exposure (p : Portfolio ℕ ℚ) (hw : w ∈ (live x).atDay n) :
    |portfolioProfit (fair x) payoff p w n| ≤ reserve p n := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i < n
  · simp [fair, payoff, hi, hw i hi]
  simp only [fair, ite_eq_right hi, payoff, abs_mul, div_eq_mul_inv]
  cases h : w i <;> norm_num [bit]

/-- Pick all the adverse signs together, or all the favorable ones. -/
theorem extremum (x : Path) (n : ℕ) (p : Portfolio ℕ ℚ) (up : Bool) :
    ∃ w ∈ (live x).atDay n,
      portfolioProfit (fair x) payoff p w n =
        (if up then 1 else -1) * reserve p n := by
  let w : Path := fun i => if i < n then x i else if 0 ≤ p i then up else !up
  refine ⟨w, fun i hi => by simp [w, hi], ?_⟩
  unfold reserve portfolioProfit Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i < n
  · simp [w, fair, payoff, hi]
  rcases le_or_gt 0 (p i) with h|h
  · cases up <;> simp [w, fair, payoff, hi, h, abs_of_nonneg h, bit] <;> ring
  · cases up <;> simp [w, fair, payoff, hi, h.not_ge, abs_of_neg h, bit] <;> ring

variable {T : Trader ℕ ℚ} {B : ℚ}

/-- Solvency at each date can be checked on the account alone. -/
theorem risk_iff :
    (∀ k, ∀ v ∈ (live x).atDay k, -B ≤ worldProfit (fair x) payoff T v k) ↔
      ∀ k, reserve (holdings T k) k ≤ B + cash x (net T) k := by
  constructor
  · intro h k
    obtain ⟨v, hv, e⟩ := extremum x k (holdings T k) false
    have l := h k v hv
    rw [mark, e] at l
    norm_num at l
    linarith
  · intro h k v hv
    rw [mark]
    linarith [(abs_le.mp (exposure (holdings T k) hv)).1, h k]

/-- Above a uniform floor, even a mark on a disappearing world is at
most twice the funded value of the settled account. -/
theorem peak_le (h : ∀ k, reserve (holdings T k) k ≤ B + cash x (net T) k)
    (hw : w ∈ (live x).atDay n) :
    B + worldProfit (fair x) payoff T w n ≤ 2 * (B + cash x (net T) n) := by
  rw [mark]
  linarith [(abs_le.mp (exposure (holdings T n) hw)).2, h n]

def Grows (a : ℕ → ℚ) : Prop := ∀ M : ℚ, ∃ k, M < a k

theorem book_iff :
    ExploitsStream (live x) payoff (fair x) T ↔
      (∃ b : ℚ, ∀ k, reserve (holdings T k) k ≤ b + cash x (net T) k) ∧
        Grows (cash x (net T)) := by
  constructor
  · rintro ⟨⟨b, h⟩, hu⟩
    refine ⟨⟨b, risk_iff.mp h⟩, fun M => ?_⟩
    obtain ⟨k, v, hv, hm⟩ := hu (2*M+b)
    exact ⟨k, by linarith [peak_le (risk_iff.mp h) hv]⟩
  · rintro ⟨⟨b, h⟩, hu⟩
    refine ⟨⟨b, risk_iff.mpr h⟩, fun M => ?_⟩
    obtain ⟨k, hk⟩ := hu M
    obtain ⟨v, hv, e⟩ := extremum x k (holdings T k) true
    refine ⟨k, v, hv, ?_⟩
    rw [mark, e]
    have l := reserve_le (holdings T k) k
    have h0 : 0 ≤ |holdings T k k| / 2 := by positivity
    norm_num
    linarith

end Rati.LogicalInduction.Forecast
