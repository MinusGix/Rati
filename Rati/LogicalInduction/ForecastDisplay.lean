/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastContrarian

/-!
# Polynomial precision at a self-referential quote

A price is reported as a signed integer offset from one half in
units of 2^(-(k+1)). Allow any nearest rounding, including arbitrary
tie breaking. The exact transaction price is used in all payoffs.
-/

namespace Rati.LogicalInduction.Forecast.Reflection

open BitCost

abbrev QuotesByDate := ℕ → ℚ
abbrev Display := ℕ → ℕ → ℤ

def Bounded (q : QuotesByDate) : Prop := ∀ n, 0 ≤ q n ∧ q n ≤ 1

def Accurate (q : QuotesByDate) (a : Display) : Prop :=
  ∀ n k, |(q n - 1/2) * 2^(k+1) - (a n k : ℚ)| ≤ 1/2

def nearest (q : QuotesByDate) : Display :=
  fun n k => ⌊(q n - 1/2) * 2^(k+1) + 1/2⌋

def price (a : Display) (n k : ℕ) : ℚ := 1/2 + (a n k : ℚ) / 2^(k+1)

/-- The gap to the threshold is eventually smaller than the reciprocal
of two raised to each fixed polynomial. -/
def Hidden (q : QuotesByDate) : Prop :=
  ∀ p : Clock, ∃ N, ∀ n ≥ N, |q n - 1/2| * 2^(p.atSize n) ≤ 1

/-- At each fixed polynomial depth, eventually the entire receipt is neutral. -/
def Silent (a : Display) : Prop :=
  ∀ p : Clock, ∃ N, ∀ n ≥ N, ∀ k ≤ p.atSize n, a n k = 0

theorem accurate_nearest (q : QuotesByDate) : Accurate q (nearest q) := by
  intro n k
  let v : ℚ := (q n - 1/2) * 2^(k+1)
  change |v - (⌊v + 1/2⌋ : ℚ)| ≤ _
  exact abs_le.mpr ⟨by linarith [Int.floor_le (v+1/2)],
    by linarith [Int.lt_floor_add_one (v+1/2)]⟩

variable {q : QuotesByDate} {a : Display} {n k : ℕ}

theorem Accurate.error (ha : Accurate q a) (n k : ℕ) :
    |q n - price a n k| ≤ 1 / 2^(k+2) := by
  have e : (q n - price a n k) * 2^(k+1) =
      (q n - 1/2) * 2^(k+1) - (a n k : ℚ) := by
    rw [price, ← sub_sub, sub_mul, div_mul_cancel₀ _ (by positivity)]
  have h := ha n k
  rw [← e, abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^(k+1))] at h
  rw [le_div_iff₀ (by positivity), pow_succ, ← mul_assoc]
  linarith

theorem Accurate.below (ha : Accurate q a) (h : a n k < 0) : q n < 1/2 := by
  have le : (a n k : ℚ) ≤ -1 := by exact_mod_cast (show a n k ≤ -1 by omega)
  apply sub_neg.mp
  exact neg_of_mul_neg_left (by linarith [(abs_le.mp (ha n k)).2] :
    (q n - 1/2) * 2^(k+1) < 0) (by positivity)

theorem Accurate.above (ha : Accurate q a) (h : 0 < a n k) : 1/2 < q n := by
  have le : (1:ℚ) ≤ a n k := by exact_mod_cast (show 1 ≤ a n k by omega)
  apply sub_pos.mp
  exact pos_of_mul_pos_left (by linarith [(abs_le.mp (ha n k)).1] :
    (0:ℚ) < (q n - 1/2) * 2^(k+1)) (by positivity)

theorem Accurate.zero (ha : Accurate q a) (h : |q n - 1 / 2| * 2 ^ (k + 3) ≤ 1) :
    a n k = 0 := by
  have b : |(q n - 1/2) * 2^(k+1)| ≤ 1/4 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^(k+1))]
    rw [pow_succ, pow_succ _ (k+1)] at h
    linarith
  have m := abs_le.mp (ha n k)
  rcases lt_trichotomy (a n k) 0 with lt | e | gt
  · have : (a n k : ℚ) ≤ -1 := by exact_mod_cast (show a n k ≤ -1 by omega)
    linarith [(abs_le.mp b).1]
  · exact e
  · have : (1:ℚ) ≤ a n k := by exact_mod_cast (show 1 ≤ a n k by omega)
    linarith [(abs_le.mp b).2]

theorem Accurate.gap (ha : Accurate q a) (h : a n k = 0) :
    |q n - 1/2| * 2^k ≤ 1 := by
  have e := ha n k
  rw [h, Int.cast_zero, sub_zero, abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^(k+1)),
    pow_succ] at e
  linarith

theorem Hidden.silent (h : Hidden q) (ha : Accurate q a) : Silent a := by
  intro p
  obtain ⟨N,hN⟩ := h (.plus p (.num 3))
  refine ⟨N, fun n hn k hk => ha.zero ?_⟩
  apply le_trans _ (hN n hn)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk 3)) (abs_nonneg _)

theorem hidden_iff (ha : Accurate q a) :
    Hidden q ↔ ∀ p : Clock, ∃ N, ∀ n ≥ N, a n (p.atSize n) = 0 := by
  constructor
  · intro h p
    obtain ⟨N,hN⟩ := h.silent ha p
    exact ⟨N, fun n hn => hN n hn _ le_rfl⟩
  · intro h p
    obtain ⟨N,hN⟩ := h p
    exact ⟨N, fun n hn => ha.gap (hN n hn)⟩

/-- Even the raw signed ticks have small encodings. Reading the k-th
precision never supplies an arbitrarily long rational as a free input. -/
theorem Accurate.size_le (ha : Accurate q a) (hq : Bounded q) (n k : ℕ) :
    size (a n k : ℚ) ≤ k + 4 := by
  have e : |(q n - 1/2) * 2^(k+1)| ≤ (2:ℚ)^k := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^(k+1)), pow_succ]
    have b : |q n - 1/2| ≤ 1/2 := abs_le.mpr
      ⟨by linarith [(hq n).1], by linarith [(hq n).2]⟩
    linarith [mul_le_mul_of_nonneg_right b (by positivity : (0:ℚ) ≤ 2^k)]
  have t : |(a n k : ℚ)| < 2^(k+1) := by
    rw [pow_succ, abs_lt]
    have u := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := k)
    obtain ⟨b,c⟩ := abs_le.mp e
    obtain ⟨d,f⟩ := abs_le.mp (ha n k)
    constructor <;> linarith
  have r : |a n k| < (2:ℤ)^(k+1) := by exact_mod_cast t
  rw [← Int.natCast_natAbs] at r
  have u := Nat.size_le.mpr (by exact_mod_cast r : (a n k).natAbs < 2^(k+1))
  simp only [size_rat, width, Rat.num_intCast, Rat.den_intCast]
  have v := size_self 1
  omega

end Rati.LogicalInduction.Forecast.Reflection
