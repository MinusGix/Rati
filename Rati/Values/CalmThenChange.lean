/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.MarketGuarantee

/-!
# A Long Calm, and Then a Change

What does it cost to notice that a long calm has ended?

**The market needs its sharing.** In the market of `TrackerMarket` each tracker bets on the answers,
and a small share of all wealth is handed out again after every bet. Take a fast and a slow tracker
with equal wealth. First the answers alternate between yes and no, so the slow tracker is right to
stay near `1 / 2`. Then all answers are no.

* **`change_after_calm`**: without sharing the fast tracker loses almost all its wealth during the
  calm. After a calm of `80 * (K + 20)` rounds the forecast stays above `2 / 5` for another `K`
  rounds, and its squared errors add up to at least `K / 5`.
* **`change_after_calm_shared`**: with sharing the same trackers and answers give at most `K / 24`,
  which is an allowance for noise, plus a term that grows with the logarithm of the calm.

The slow tracker's step has to be small compared with `1 / K`. A market that also has trackers of
medium speed recovers sooner, since those move by themselves.

**No method avoids the logarithm.** Any method that notices a change quickly sometimes sees a
change where there is none, and the longer the calm the more often.

* **`noticing_costs`**: if the expected squared errors of a method over a calm are small, then there
  is a moment at which a change costs it errors that grow with the logarithm of the calm.
* **`noticing_costs_log`**: if they add up to at most `D` over a calm of `32 * 2 ^ D * D` rounds,
  then some change to certain answers costs at least `D / 16` within `D` rounds.

`NoticingCost` finds the exact factor of the logarithm, for chances that stay constant before and
after the change.
-/

namespace Rati.Values.TrackerMarket

open scoped BigOperators
open Rati.LogicalInduction.AdaptiveBanditOmniprediction Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage Rati.Values.DriftingValues

section Calm

/-- `2 * n` answers that alternate between yes and no, and then only answers of no. -/
def calm (n t : ℕ) : Fin t → Bool := fun j => decide (j.1 < 2 * n ∧ j.1 % 2 = 0)

/-- A fast tracker with step `1 / 8` and a slow one with step `a`. -/
def fastSlow (a : ℚ) (j : Bool) : ℚ := if j then 1 / 8 else a

/-- The market of these two trackers after `t` of these answers. Each starts with wealth `1 / 2`. -/
private def pair (a : ℚ) (tax : ℕ → ℚ) (n t : ℕ) : Holdings Bool :=
  market (fun _ _ => ()) (fun _ => 1) (fastSlow a) (fun _ => 1) tax t (calm n t) ()

private theorem price_two {s : Holdings Bool} (h : (s true).2 + (s false).2 = 1) :
    price s = (s true).2 * (s true).1 + (s false).2 * (s false).1 := by
  rw [price, Fintype.sum_bool, Fintype.sum_bool, h, div_one]

private theorem trade_two {a b : ℚ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) {s : Holdings Bool}
    (hs : ∀ j, 0 ≤ (s j).1 ∧ (s j).1 ≤ 1) (j : Bool) :
    trade 1 (fastSlow a) (fun _ => 1) 0 s b j = ((s j).1 + fastSlow a j * (b - (s j).1),
      (s j).2 * (1 + 7 / 5 * (((s j).1 - price s) * (b - price s)))) := by
  have hstep : 0 ≤ fastSlow a j ∧ fastSlow a j ≤ 1 := by
    cases j <;> simp only [fastSlow, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [ha.1, ha.2]
  have hx := hs j
  have h1 : (s j).1 + fastSlow a j * (b - price s) - fastSlow a j / 1 * ((s j).1 - price s) =
      (s j).1 + fastSlow a j * (b - (s j).1) := by ring
  refine Prod.ext ?_ ?_
  · simp only [trade, moved]
    rw [h1, min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  · simp only [trade, bet, show stake 1 = 7 / 5 by norm_num [stake]]
    ring

private theorem pair_succ {a : ℚ} (n t : ℕ) : pair a (fun _ => 0) n (t + 1) =
    trade 1 (fastSlow a) (fun _ => 1) 0 (pair a (fun _ => 0) n t)
      (if t < 2 * n ∧ t % 2 = 0 then 1 else 0) := by
  have hinit : Fin.init (calm n (t + 1)) = calm n t := rfl
  have hlast : calm n (t + 1) (Fin.last t) = decide (t < 2 * n ∧ t % 2 = 0) := rfl
  rw [pair, market, hinit, hlast]
  simp only [↓reduceIte, boolToRat, decide_eq_true_eq]
  rfl

/-- One answer of yes during the calm. -/
private theorem after_yes {a : ℚ} (ha : 0 ≤ a ∧ a ≤ 1 / 1000) {s : Holdings Bool}
    (hx : 7 / 15 ≤ (s true).1 ∧ (s true).1 ≤ 1 / 2)
    (hy : 1 / 2 - a ≤ (s false).1 ∧ (s false).1 ≤ 1 / 2)
    (hw : 0 ≤ (s true).2 ∧ (s true).2 ≤ 1 / 2) (hsum : (s true).2 + (s false).2 = 1) :
    let s' := trade 1 (fastSlow a) (fun _ => 1) 0 s 1
    (8 / 15 ≤ (s' true).1 ∧ (s' true).1 ≤ 9 / 16) ∧
      (s' false).1 = (s false).1 + a * (1 - (s false).1) ∧
        (0 ≤ (s' true).2 ∧ (s' true).2 ≤ (s true).2 * (1 + 7 / 5 * a)) ∧
          (s' true).2 + (s' false).2 = 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  have hin : ∀ j, 0 ≤ (s j).1 ∧ (s j).1 ≤ 1 := fun j => by
    cases j <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  intro s'
  have ht := trade_two ⟨ha0, by linarith⟩ ⟨zero_le_one, le_rfl⟩ hin true
  have hf := trade_two ⟨ha0, by linarith⟩ ⟨zero_le_one, le_rfl⟩ hin false
  rw [price_two hsum] at ht hf
  simp only [s']
  rw [ht, hf]
  have hv : (s false).2 = 1 - (s true).2 := by linarith
  simp only [fastSlow, ↓reduceIte, Bool.false_eq_true, hv]
  generalize (s true).1 = x at *
  generalize (s false).1 = y at *
  generalize (s true).2 = w at *
  have h1 : x - (w * x + (1 - w) * y) = (1 - w) * (x - y) := by ring
  have h2 : (1 - w) * (x - y) ≤ a := by nlinarith [hx.2, hy.1, hw.1, hw.2]
  have h3 : -(1 / 2) ≤ (1 - w) * (x - y) := by nlinarith [hx.1, hy.2, hw.1, hw.2]
  have h4 : 0 ≤ w * x + (1 - w) * y ∧ w * x + (1 - w) * y ≤ 1 := by
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, hw.1, hw.2]
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, trivial, ⟨mul_nonneg hw.1 ?_,
    mul_le_mul_of_nonneg_left ?_ hw.1⟩, by ring⟩
  · rw [h1]
    nlinarith [h4.1, h4.2]
  · rw [h1]
    nlinarith [h4.1, h4.2]

/-- The answer of no that follows it. -/
private theorem after_no {a : ℚ} (ha : 0 ≤ a ∧ a ≤ 1 / 1000) {s : Holdings Bool}
    (hx : 8 / 15 ≤ (s true).1 ∧ (s true).1 ≤ 9 / 16)
    (hy : 1 / 2 - a / 2 ≤ (s false).1 ∧ (s false).1 ≤ 1 / 2 + a / 2)
    (hw : 0 ≤ (s true).2 ∧ (s true).2 ≤ 501 / 1000) (hsum : (s true).2 + (s false).2 = 1) :
    let s' := trade 1 (fastSlow a) (fun _ => 1) 0 s 0
    (7 / 15 ≤ (s' true).1 ∧ (s' true).1 ≤ 1 / 2) ∧
      (s' false).1 = (1 - a) * (s false).1 ∧
        (0 ≤ (s' true).2 ∧ (s' true).2 ≤ (s true).2 * (618 / 625)) ∧
          (s' true).2 + (s' false).2 = 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  have hin : ∀ j, 0 ≤ (s j).1 ∧ (s j).1 ≤ 1 := fun j => by
    cases j <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  intro s'
  have ht := trade_two ⟨ha0, by linarith⟩ ⟨le_rfl, zero_le_one⟩ hin true
  have hf := trade_two ⟨ha0, by linarith⟩ ⟨le_rfl, zero_le_one⟩ hin false
  rw [price_two hsum] at ht hf
  simp only [s']
  rw [ht, hf]
  have hv : (s false).2 = 1 - (s true).2 := by linarith
  simp only [fastSlow, ↓reduceIte, Bool.false_eq_true, hv]
  generalize (s true).1 = x at *
  generalize (s false).1 = y at *
  generalize (s true).2 = w at *
  have h1 : x - (w * x + (1 - w) * y) = (1 - w) * (x - y) := by ring
  have h2 : 499 / 1000 * (49 / 1500) ≤ (1 - w) * (x - y) :=
    mul_le_mul (by linarith [hw.2]) (by linarith [hx.1, hy.2]) (by norm_num) (by linarith [hw.2])
  have h3 : (1 - w) * (x - y) ≤ 1 / 2 := by nlinarith [hx.1, hx.2, hy.1, hw.1, hw.2]
  have h4 : 499 / 1000 ≤ w * x + (1 - w) * y ∧ w * x + (1 - w) * y ≤ 1 := by
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, hw.1, hw.2]
  have h5 : 1 / 125 ≤ (1 - w) * (x - y) * (w * x + (1 - w) * y) := by
    have := mul_le_mul h2 h4.1 (by norm_num) ((by norm_num : (0 : ℚ) ≤ _).trans h2)
    norm_num at this
    linarith
  have h6 : (1 - w) * (x - y) * (w * x + (1 - w) * y) ≤ 1 / 2 :=
    (mul_le_of_le_one_right ((by norm_num : (0 : ℚ) ≤ _).trans h2) h4.2).trans h3
  refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring, ⟨mul_nonneg hw.1 ?_,
    mul_le_mul_of_nonneg_left ?_ hw.1⟩, by ring⟩
  · rw [h1]
    linarith
  · rw [h1]
    linarith

/-- During the calm the fast tracker keeps losing to the slow one. -/
private theorem calm_loses {a : ℚ} (ha : 0 ≤ a ∧ a ≤ 1 / 1000) (n r : ℕ) (hr : r ≤ n) :
    let s := pair a (fun _ => 0) n (2 * r)
    (7 / 15 ≤ (s true).1 ∧ (s true).1 ≤ 1 / 2) ∧ (1 / 2 - a ≤ (s false).1 ∧ (s false).1 ≤ 1 / 2) ∧
      (0 ≤ (s true).2 ∧ (s true).2 ≤ 1 / 2 * (109 / 110) ^ r) ∧ (s true).2 + (s false).2 = 1 := by
  induction r with
  | zero =>
    simp only [pair, market, pow_zero, pow_one]
    norm_num
    exact ha.1
  | succ r ih =>
    obtain ⟨hx, hy, ⟨hw0, hw1⟩, hsum⟩ := ih (by omega)
    have hpow : (109 / 110 : ℚ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs1 : pair a (fun _ => 0) n (2 * r + 1) =
        trade 1 (fastSlow a) (fun _ => 1) 0 (pair a (fun _ => 0) n (2 * r)) 1 := by
      rw [pair_succ, ite_eq_left ⟨by omega, by omega⟩]
    have hs2 : pair a (fun _ => 0) n (2 * (r + 1)) =
        trade 1 (fastSlow a) (fun _ => 1) 0 (pair a (fun _ => 0) n (2 * r + 1)) 0 := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, pair_succ, ite_eq_right (by omega)]
    obtain ⟨hx', hy', ⟨hw0', hw1'⟩, hsum'⟩ := after_yes ha hx hy ⟨hw0, by linarith⟩ hsum
    rw [← hs1] at hx' hy' hw0' hw1' hsum'
    obtain ⟨ha0, ha1⟩ := ha
    have hyb : 1 / 2 - a / 2 ≤ (pair a (fun _ => 0) n (2 * r + 1) false).1 ∧
        (pair a (fun _ => 0) n (2 * r + 1) false).1 ≤ 1 / 2 + a / 2 := by
      rw [hy']
      constructor <;> nlinarith [hy.1, hy.2]
    obtain ⟨hx2, hy2, ⟨hw02, hw12⟩, hsum2⟩ := after_no ⟨ha0, ha1⟩ hx' hyb
      ⟨hw0', by nlinarith⟩ hsum'
    rw [← hs2] at hx2 hy2 hw02 hw12 hsum2
    refine ⟨hx2, ?_, ⟨hw02, ?_⟩, hsum2⟩
    · rw [hy2, hy']
      constructor
      · nlinarith [mul_nonneg ha0 ha0, mul_le_mul_of_nonneg_left hy.1 (sq_nonneg (1 - a))]
      · nlinarith [hy.2, mul_nonneg ha0 ha0, mul_le_mul_of_nonneg_left hy.2 (sq_nonneg (1 - a))]
    · calc _ ≤ (pair a (fun _ => 0) n (2 * r) true).2 * (1 + 7 / 5 * a) * (618 / 625) :=
            hw12.trans (mul_le_mul_of_nonneg_right hw1' (by norm_num))
        _ ≤ (pair a (fun _ => 0) n (2 * r) true).2 * (109 / 110) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith) hw0
        _ ≤ 1 / 2 * (109 / 110) ^ r * (109 / 110) :=
            mul_le_mul_of_nonneg_right hw1 (by norm_num)
        _ = _ := by rw [pow_succ]; ring

/-- After the change the fast tracker gains at most a factor `27 / 20` with each answer. -/
private theorem change_gains {a : ℚ} (ha : 0 ≤ a ∧ a ≤ 1 / 1000) (n k : ℕ)
    (hk : a * (k + 1) ≤ 1 / 2) :
    let s := pair a (fun _ => 0) n (2 * n + k)
    (0 ≤ (s true).1 ∧ (s true).1 ≤ 1 / 2) ∧
      (1 / 2 - a * (k + 1) ≤ (s false).1 ∧ (s false).1 ≤ 1 / 2) ∧
        (0 ≤ (s true).2 ∧ (s true).2 ≤ 1 / 2 * (109 / 110) ^ n * (27 / 20) ^ k) ∧
          (s true).2 + (s false).2 = 1 ∧ 0 ≤ (s false).2 := by
  induction k with
  | zero =>
    obtain ⟨hx, hy, hw, hsum⟩ := calm_loses ha n n le_rfl
    have hpow : (109 / 110 : ℚ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [add_zero, Nat.cast_zero, zero_add, mul_one, pow_zero]
    exact ⟨⟨by linarith [hx.1], hx.2⟩, hy, hw, hsum, by linarith [hw.2]⟩
  | succ k ih =>
    obtain ⟨ha0, ha1⟩ := ha
    push_cast at hk
    obtain ⟨hx, hy, ⟨hw0, hw1⟩, hsum, hv0⟩ := ih (by linarith)
    have hs : pair a (fun _ => 0) n (2 * n + (k + 1)) =
        trade 1 (fastSlow a) (fun _ => 1) 0 (pair a (fun _ => 0) n (2 * n + k)) 0 := by
      rw [← add_assoc, pair_succ, ite_eq_right (by omega)]
    have hy0 : 0 ≤ (pair a (fun _ => 0) n (2 * n + k) false).1 := by linarith [hy.1]
    have hin : ∀ j, 0 ≤ (pair a (fun _ => 0) n (2 * n + k) j).1 ∧
        (pair a (fun _ => 0) n (2 * n + k) j).1 ≤ 1 := fun j => by
      cases j <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have ht := trade_two ⟨ha0, by linarith⟩ ⟨le_rfl, zero_le_one⟩ hin true
    have hf := trade_two ⟨ha0, by linarith⟩ ⟨le_rfl, zero_le_one⟩ hin false
    rw [price_two hsum] at ht hf
    intro s
    simp only [s]
    rw [hs, ht, hf]
    simp only [fastSlow, ↓reduceIte, Bool.false_eq_true]
    have hv : (pair a (fun _ => 0) n (2 * n + k) false).2 =
        1 - (pair a (fun _ => 0) n (2 * n + k) true).2 := by linarith
    rw [hv] at hv0 ⊢
    rw [pow_succ, ← mul_assoc (1 / 2 * (109 / 110 : ℚ) ^ n)]
    generalize 1 / 2 * (109 / 110 : ℚ) ^ n * (27 / 20) ^ k = W at *
    generalize (pair a (fun _ => 0) n (2 * n + k) true).1 = x at *
    generalize (pair a (fun _ => 0) n (2 * n + k) false).1 = y at *
    generalize (pair a (fun _ => 0) n (2 * n + k) true).2 = w at *
    have hp : 0 ≤ w * x + (1 - w) * y ∧ w * x + (1 - w) * y ≤ 1 / 2 := by
      constructor
      · exact add_nonneg (mul_nonneg hw0 hx.1) (mul_nonneg hv0 hy0)
      · nlinarith [mul_le_mul_of_nonneg_left hx.2 hw0, mul_le_mul_of_nonneg_left hy.2 hv0]
    have hsum' : w * (1 + 7 / 5 * ((x - (w * x + (1 - w) * y)) * (0 - (w * x + (1 - w) * y)))) +
        (1 - w) * (1 + 7 / 5 * ((y - (w * x + (1 - w) * y)) * (0 - (w * x + (1 - w) * y)))) =
          1 := by
      ring
    generalize w * x + (1 - w) * y = p at *
    have hbet : ∀ z : ℚ, 0 ≤ z ∧ z ≤ 1 / 2 →
        0 ≤ 1 + 7 / 5 * ((z - p) * (0 - p)) ∧
          1 + 7 / 5 * ((z - p) * (0 - p)) ≤ 27 / 20 := fun z hz => by
      constructor <;> nlinarith [mul_nonneg hz.1 hp.1, mul_nonneg hp.1 hp.1]
    refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨?_, ?_⟩, ⟨mul_nonneg hw0 (hbet x hx).1,
      mul_le_mul hw1 (hbet x hx).2 (hbet x hx).1 (hw0.trans hw1)⟩, hsum',
        mul_nonneg hv0 (hbet y ⟨hy0, hy.2⟩).1⟩
    · push_cast
      nlinarith [hy.1, hy.2]
    · nlinarith [hy.2]

/-- **Without Sharing a Long Calm Makes the Market Slow**: a fast tracker with step `1 / 8` and a
slow one with a small step `a` start with equal wealth, and no wealth is shared out. The answers
alternate between yes and no for `80 * (K + 20)` rounds. The fast tracker keeps losing meanwhile.
Then the value drops to `0`, so all further answers are no. During the next `K` rounds the forecast
stays above `2 / 5`, and its squared errors add up to at least `K / 5`. So the longer the calm, the
longer the market takes to notice a change. `change_after_calm_shared` is the same with sharing. -/
theorem change_after_calm (K : ℕ) {a : ℚ} (ha : 0 ≤ a) (haK : a * (K + 20) ≤ 1 / 50) :
    (K : ℚ) / 5 ≤ ∑ k ∈ Finset.range K, (quote (fun _ _ => ()) (fun _ => 1) (fastSlow a)
      (fun _ => 1) (fun _ => 0) (80 * (K + 20) + k)
        (calm (40 * (K + 20)) (80 * (K + 20) + k)) - 0) ^ 2 := by
  have hK : (0 : ℚ) ≤ K := Nat.cast_nonneg K
  have ha1 : a ≤ 1 / 1000 := by nlinarith
  calc (K : ℚ) / 5 = ∑ _k ∈ Finset.range K, 1 / 5 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun k hk => by
        have hkK : (k : ℚ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hk
        obtain ⟨hx, hy, ⟨hw0, hw1⟩, hsum, hv0⟩ := change_gains ⟨ha, ha1⟩ (40 * (K + 20)) k
          (by nlinarith)
        have hquote : quote (fun _ _ => ()) (fun _ => 1) (fastSlow a) (fun _ => 1) (fun _ => 0)
            (80 * (K + 20) + k) (calm (40 * (K + 20)) (80 * (K + 20) + k)) =
              price (pair a (fun _ => 0) (40 * (K + 20)) (2 * (40 * (K + 20)) + k)) := by
          rw [show 80 * (K + 20) + k = 2 * (40 * (K + 20)) + k by ring]
          rfl
        rw [hquote, price_two hsum, sub_zero]
        have hshare : 1 / 2 * (109 / 110 : ℚ) ^ (40 * (K + 20)) * (27 / 20) ^ k ≤ 1 / 20 := by
          have h0 : (109 / 110 : ℚ) ^ 40 ≤ 20 / 27 := by norm_num
          have h1 : (109 / 110 : ℚ) ^ (40 * (K + 20)) ≤ (20 / 27) ^ (K + 20) :=
            (pow_mul _ _ _).le.trans (pow_le_pow_left₀ (by positivity) h0 _)
          have h2 : (27 / 20 : ℚ) ^ k ≤ (27 / 20) ^ K :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk).le
          have h3 : (20 / 27 : ℚ) ^ (K + 20) * (27 / 20) ^ K = (20 / 27) ^ 20 := by
            rw [pow_add, mul_right_comm, ← mul_pow]
            norm_num
          have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
          rw [h3] at h4
          have h5 : (20 / 27 : ℚ) ^ 20 ≤ 1 / 10 := by norm_num
          calc _ = 1 / 2 * ((109 / 110 : ℚ) ^ (40 * (K + 20)) * (27 / 20) ^ k) := mul_assoc _ _ _
            _ ≤ 1 / 2 * (1 / 10) := mul_le_mul_of_nonneg_left (h4.trans h5) (by norm_num)
            _ = _ := by norm_num
        have hw2 := hw1.trans hshare
        clear hw1 hshare
        have hy1 : 12 / 25 ≤ (pair a (fun _ => 0) (40 * (K + 20)) (2 * (40 * (K + 20)) + k)
            false).1 := by nlinarith [hy.1]
        have hv1 : 19 / 20 ≤ (pair a (fun _ => 0) (40 * (K + 20)) (2 * (40 * (K + 20)) + k)
            false).2 := by linarith
        have h1 := mul_le_mul hv1 hy1 (by norm_num) (by linarith)
        have h2 := mul_nonneg hw0 hx.1
        have h3 := pow_le_pow_left₀ (by norm_num) (h1.trans (le_add_of_nonneg_left h2)) 2
        norm_num at h3 ⊢
        linarith

private theorem asked_unit (t : ℕ) (h : Fin t → Bool) :
    asked (one fun _ _ => ()) () t h = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [asked, one, ih]

/-- With a single question a stretch is a range of rounds. -/
private theorem sum_window_unit (m K : ℕ) (h : Fin (m + K) → Bool) (G : ℕ → ℚ) :
    ∑ t ∈ window (fun _ _ => ()) () m (m + K) h, G t.1 = ∑ k ∈ Finset.range K, G (m + k) := by
  have h1 : window (fun _ _ => ()) () m (m + K) h = Finset.univ.filter fun t => m ≤ t.1 := by
    ext t
    simp [window, rounds, one, asked_unit]
  rw [h1, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun t => if m ≤ t then G t else 0),
    Finset.sum_range_add, Finset.sum_eq_zero fun t ht => ite_eq_right (not_le.mpr
      (Finset.mem_range.mp ht)), zero_add]
  exact Finset.sum_congr rfl fun k _ => ite_eq_left (Nat.le_add_right m k)

/-- The value that makes these answers certain. -/
private def certain (n t : ℕ) (_ : Fin t → Bool) : ℚ := if t < 2 * n ∧ t % 2 = 0 then 1 else 0

private theorem certain_in_unit (n t : ℕ) (h₀ : Fin t → Bool) :
    0 ≤ certain n t h₀ ∧ certain n t h₀ ≤ 1 := by
  rw [certain]
  split_ifs <;> norm_num

private theorem shared_after (n K : ℕ) {a : ℚ} (ha : 0 < a ∧ a ≤ 1 / 8) :
    ∑ k ∈ Finset.range K, (quote (fun _ _ => ()) (fun _ => 1) (fastSlow a)
      (fun _ => 1) slowPrior.sharing (2 * n + k) (calm n (2 * n + k)) - 0) ^ 2 ≤
        (K : ℚ) / 24 + 38 / 3 + 10 / 3 * (1 + slowPrior.bits (2 * n)) := by
  obtain ⟨hprob, hgood⟩ := stretch_error_le slowPrior (q := fun _ _ => ()) (gain := fun _ => 1)
    (α := fun _ => 0) (step := fastSlow a) (bits := fun _ => 1) (val := certain n)
    (Y := fun t h₀ _ => certain n t h₀) (fun j => by
      cases j <;> simp only [fastSlow, Bool.false_eq_true, ↓reduceIte]
      · exact ha
      · norm_num) (by norm_num) (fun _ => le_rfl) (fun _ => by norm_num)
    (fun t h₀ _ _ _ => certain_in_unit n t h₀)
    (fun t h₀ p _ _ => ⟨certain n t h₀, ⟨le_rfl, le_rfl⟩, by ring⟩) (certain_in_unit n)
    (fun _ => 1) (2 * n + K)
  set good := orderly (fun _ _ => ()) (fun _ => 1) (fastSlow a) (fun _ => 1) slowPrior
    (certain n) (fun _ => 1) (2 * n + K) with hgooddef
  -- The answers are certain, so they are among the good ones.
  have hlaw : ∀ t, law (certain n) t (calm n t) = 1 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hinit : Fin.init (calm n (t + 1)) = calm n t := rfl
      have hlast : calm n (t + 1) (Fin.last t) = decide (t < 2 * n ∧ t % 2 = 0) := rfl
      rw [law, hinit, ih, one_mul, hlast]
      by_cases h : t < 2 * n ∧ t % 2 = 0 <;> simp [certain, h]
  have hmem : calm n (2 * n + K) ∈ good := by
    by_contra hnot
    have h1 : ∑ h ∈ good, law (certain n) (2 * n + K) h ≤ 0 := by
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
        (insert (calm n (2 * n + K)) good)) fun h _ _ =>
          law_nonneg (certain_in_unit n) (2 * n + K) h
      rw [Finset.sum_insert hnot, hlaw, law_sum_one] at h2
      linarith
    have h3 := hprob.trans h1
    norm_num at h3
  have h := hgood _ hmem () true (2 * n) (2 * n + K) le_rfl
  have hleft := sum_window_unit (2 * n) K (calm n (2 * n + K)) fun t =>
    (quote (fun _ _ => ()) (fun _ => 1) (fastSlow a) (fun _ => 1) slowPrior.sharing t (calm n t) -
      certain n t (calm n t)) ^ 2
  have hcard := sum_window_unit (2 * n) K (calm n (2 * n + K)) fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] at hcard
  have hzero : ∀ t, 2 * n ≤ t → ∀ h₀, certain n t h₀ = 0 := fun t ht h₀ =>
    ite_eq_right (by omega)
  -- After the change the value stays put.
  have hfee : ∑ t ∈ window (fun _ _ => ()) () (2 * n + 1) (2 * n + K) (calm n (2 * n + K)),
      fee (fastSlow a true) 1 (shift (fun _ _ => ()) (certain n) (certain n) t
        (before (calm n (2 * n + K)) t)) = 0 := Finset.sum_eq_zero fun t ht => by
    have h1 := (Finset.mem_filter.mp ht).2.1
    rw [asked_unit] at h1
    have h2 : shift (fun _ _ => ()) (certain n) (certain n) t
        (before (calm n (2 * n + K)) t) = 0 := by
      obtain ⟨t', ht'⟩ : ∃ t', t.1 = t' + 1 := ⟨t.1 - 1, by omega⟩
      generalize before (calm n (2 * n + K)) t = h₀
      revert h₀
      rw [ht']
      intro h₀
      rw [shift, asked_unit, ite_eq_right (by omega), hzero _ (by omega) h₀]
      simp only [lastSeen, ↓reduceIte]
      rw [hzero _ (by omega) _]
      simp
    rw [h2]
    simp [fee]
  have hentry := (entry_le (fun _ _ => ()) (fun _ => le_refl (1 : ℚ)) (fastSlow a) (fun _ => 1)
    slowPrior (certain_in_unit n) () true (2 * n) (2 * n + K) (pathPrefix le_rfl
      (calm n (2 * n + K)))).trans
        (show (if 2 * n = 0 then 1 / 4 else 1 : ℚ) ≤ 1 by split_ifs <;> norm_num)
  rw [hfee, hcard] at h
  have hfast : fastSlow a true = 1 / 8 := rfl
  rw [hfast] at h
  have hsum : ∑ k ∈ Finset.range K, (quote (fun _ _ => ()) (fun _ => 1) (fastSlow a) (fun _ => 1)
      slowPrior.sharing (2 * n + k) (calm n (2 * n + k)) - 0) ^ 2 =
        ∑ k ∈ Finset.range K, (quote (fun _ _ => ()) (fun _ => 1) (fastSlow a) (fun _ => 1)
          slowPrior.sharing (2 * n + k) (calm n (2 * n + k)) -
            certain n (2 * n + k) (calm n (2 * n + k))) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by rw [hzero _ (Nat.le_add_right _ _) _]
  rw [hsum, ← hleft]
  refine (le_trans (le_of_eq ?_) h).trans ?_
  · rfl
  · push_cast
    norm_num
    linarith

/-- **With Sharing the Same Change Is Noticed Soon**: the same two trackers, answers and change, but
with sharing by `slowPrior`. During the `K` rounds after the change the squared errors of the
forecasts add up to at most `K / 24`, plus a term that grows only with the logarithm of the length
of the calm. Here `K / 24` is what `stretch_error_le` allows the fast tracker for noise. -/
theorem change_after_calm_shared (K : ℕ) {a : ℚ} (ha : 0 < a ∧ a ≤ 1 / 8) :
    ∑ k ∈ Finset.range K, (quote (fun _ _ => ()) (fun _ => 1) (fastSlow a)
      (fun _ => 1) slowPrior.sharing (80 * (K + 20) + k)
        (calm (40 * (K + 20)) (80 * (K + 20) + k)) - 0) ^ 2 ≤
      (K : ℚ) / 24 + 38 / 3 + 10 / 3 * (1 + slowPrior.bits (80 * (K + 20))) := by
  have h := shared_after (40 * (K + 20)) K ha
  rwa [show 2 * (40 * (K + 20)) = 80 * (K + 20) by ring] at h

end Calm

/-! ## §2. No method avoids the logarithm -/

section Limit

/-- Chances of a yes when `1 / 2` changes to `1 / 2 + Δ` at round `s`. -/
def changeAt (Δ : ℚ) (s t : ℕ) (_ : Fin t → Bool) : ℚ := if t < s then 1 / 2 else 1 / 2 + Δ

private theorem changeAt_in_unit {Δ : ℚ} (hΔ : 0 < Δ ∧ Δ ≤ 1 / 2) (s t : ℕ) (h₀ : Fin t → Bool) :
    0 ≤ changeAt Δ s t h₀ ∧ changeAt Δ s t h₀ ≤ 1 := by
  rw [changeAt]
  split_ifs <;> constructor <;> linarith [hΔ.1, hΔ.2]

/-- `k` rounds after a change the answers can be told from the calm ones only so well. -/
private theorem sum_change_sq (Δ : ℚ) (s k : ℕ) :
    ∑ h, law (changeAt Δ s) (s + k) h ^ 2 / (1 / 2) ^ (s + k) = (1 + 4 * Δ ^ 2) ^ k := by
  have h1 := sum_law_sq (fun t => if t < s then 1 / 2 else 1 / 2 + Δ) (s + k)
  rw [Finset.prod_range_add] at h1
  have h2 : ∏ t ∈ Finset.range s, ((if t < s then 1 / 2 else 1 / 2 + Δ) ^ 2 +
      (1 - if t < s then 1 / 2 else 1 / 2 + Δ) ^ 2) = (1 / 2 : ℚ) ^ s := by
    rw [← Finset.card_range s, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [ite_eq_left (Finset.mem_range.mp ht)]
    norm_num
  have h3 : ∏ i ∈ Finset.range k, ((if s + i < s then 1 / 2 else 1 / 2 + Δ) ^ 2 +
      (1 - if s + i < s then 1 / 2 else 1 / 2 + Δ) ^ 2) = ((1 + 4 * Δ ^ 2) / 2) ^ k := by
    rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ite_eq_right (by omega)]
    ring
  rw [h2, h3] at h1
  have h4 : ((1 / 2 : ℚ)) ^ s ≠ 0 := by positivity
  rw [← Finset.sum_div, show ∑ h, law (changeAt Δ s) (s + k) h ^ 2 = _ from h1, pow_add,
    mul_div_mul_left _ _ h4, ← div_pow]
  congr 1
  ring

/-- **Noticing a Change Costs a Logarithm, for Any Method**: `f` forecasts each answer from the
earlier ones, in any way. During a calm the answers are fair coin flips. Cut `n * D` rounds of calm
into `n` pieces of `D` rounds. Suppose the expected squared errors of `f` over the whole calm add up
to at most `n * D * Δ ^ 2 / (8 * (1 + 4 * Δ ^ 2) ^ D)`. Then at the start of one of the pieces the
chance of a yes can rise to `1 / 2 + Δ`, such that the expected squared errors of `f` during this
piece add up to at least `D * Δ ^ 2 / 4`.

So a method that makes few errors during a long calm is slow to notice a change: `D` can be of the
order of the logarithm of `n`. A method that notices changes sooner raises false alarms, which are
errors during the calm. -/
theorem noticing_costs {Δ : ℚ} (hΔ : 0 < Δ ∧ Δ ≤ 1 / 2) (f : (t : ℕ) → (Fin t → Bool) → ℚ)
    {n : ℕ} (hn : 0 < n) (D : ℕ) (hcalm : ∑ t ∈ Finset.range (n * D),
      ∑ h, law (fun _ _ => 1 / 2) t h * (f t h - 1 / 2) ^ 2 ≤
        n * D * Δ ^ 2 / (8 * (1 + 4 * Δ ^ 2) ^ D)) :
    ∃ s < n, D * Δ ^ 2 / 4 ≤ ∑ k ∈ Finset.range D,
      ∑ h, law (changeAt Δ (s * D)) (s * D + k) h * (f (s * D + k) h - (1 / 2 + Δ)) ^ 2 := by
  have hΔ0 := hΔ.1
  set c : ℚ := 1 + 4 * Δ ^ 2 with hc
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg Δ]
  set K : ℚ := 2 * c ^ D with hK
  have hK0 : 0 < K := by positivity
  -- One round, `k` rounds after a change at `s`: not both kinds of error are small.
  have hround : ∀ s k, k < D → Δ ^ 2 / 2 ≤
      K * ∑ h, law (fun _ _ => 1 / 2) (s + k) h * (f (s + k) h - 1 / 2) ^ 2 +
        ∑ h, law (changeAt Δ s) (s + k) h * (f (s + k) h - (1 / 2 + Δ)) ^ 2 := fun s k hk => by
    have hpoint : ∀ h : Fin (s + k) → Bool, Δ ^ 2 * (law (changeAt Δ s) (s + k) h -
        law (changeAt Δ s) (s + k) h ^ 2 / (1 / 2) ^ (s + k) / K) ≤
          K * (law (fun _ _ => 1 / 2) (s + k) h * (f (s + k) h - 1 / 2) ^ 2) +
            law (changeAt Δ s) (s + k) h * (f (s + k) h - (1 / 2 + Δ)) ^ 2 := fun h => by
      rw [law_half]
      have hQ := law_nonneg (changeAt_in_unit hΔ s) (s + k) h
      set Q := law (changeAt Δ s) (s + k) h
      have hP : (0 : ℚ) < (1 / 2) ^ (s + k) := by positivity
      set P : ℚ := (1 / 2) ^ (s + k)
      set a := f (s + k) h - 1 / 2 with ha
      have h1 : K * (P * a ^ 2) + Q * (f (s + k) h - (1 / 2 + Δ)) ^ 2 -
          Δ ^ 2 * (Q - Q ^ 2 / P / K) = Q * a ^ 2 + (K * P * a - Δ * Q) ^ 2 / (K * P) := by
        rw [show f (s + k) h - (1 / 2 + Δ) = a - Δ by rw [ha]; ring]
        field_simp
        ring
      have h2 : 0 ≤ Q * a ^ 2 + (K * P * a - Δ * Q) ^ 2 / (K * P) := by positivity
      linarith
    have h1 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hpoint h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      law_sum_one, ← Finset.sum_div, sum_change_sq, ← hc] at h1
    refine le_trans ?_ h1
    have h2 : c ^ k / K ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hK0 two_pos, hK]
      have := pow_le_pow_right₀ hc1 hk.le
      linarith
    nlinarith [sq_nonneg Δ]
  -- Add up over all rounds.
  have hsplit : ∀ G : ℕ → ℚ, ∑ t ∈ Finset.range (n * D), G t =
      ∑ s ∈ Finset.range n, ∑ k ∈ Finset.range D, G (s * D + k) := fun G => by
    clear hcalm hn
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [hsplit] at hcalm
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range n)
    (f := fun _ => D * Δ ^ 2 / 4) (g := fun s => ∑ k ∈ Finset.range D,
      ∑ h, law (changeAt Δ (s * D)) (s * D + k) h * (f (s * D + k) h - (1 / 2 + Δ)) ^ 2)
    ⟨0, Finset.mem_range.mpr hn⟩ (by
      have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.range n) =>
        Finset.sum_le_sum fun k hk => hround (s * D) k (Finset.mem_range.mp hk)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at h1 ⊢
      have h2 := mul_le_mul_of_nonneg_left hcalm hK0.le
      have h3 : K * (n * D * Δ ^ 2 / (8 * c ^ D)) = n * D * Δ ^ 2 / 4 := by
        rw [hK]
        field_simp
        ring
      rw [h3] at h2
      linarith)
  exact ⟨s, Finset.mem_range.mp hs, hle⟩

/-- **A Long Calm, in Numbers**: if the expected squared errors of a method during a calm of
`32 * 2 ^ D * D` rounds add up to at most `D`, then there is a moment in it at which all answers can
become yes such that its errors in the next `D` rounds add up to at least `D / 16`. Here `D` is
about the logarithm of the length of the calm. With `slowPrior` and gain `1`,
`follows_changing_speeds_on_average` pays about `1` for each doubling of the length. -/
theorem noticing_costs_log (f : (t : ℕ) → (Fin t → Bool) → ℚ) (D : ℕ)
    (hcalm : ∑ t ∈ Finset.range (32 * 2 ^ D * D),
      ∑ h, law (fun _ _ => 1 / 2) t h * (f t h - 1 / 2) ^ 2 ≤ (D : ℚ)) :
    ∃ s, s + D ≤ 32 * 2 ^ D * D ∧ (D : ℚ) / 16 ≤ ∑ k ∈ Finset.range D,
      ∑ h, law (changeAt (1 / 2) s) (s + k) h * (f (s + k) h - 1) ^ 2 := by
  obtain ⟨s, hs, h⟩ := noticing_costs (Δ := 1 / 2) (by norm_num) f (n := 32 * 2 ^ D)
    (by positivity) D (hcalm.trans (le_of_eq (by
      push_cast
      rw [show (1 : ℚ) + 4 * (1 / 2) ^ 2 = 2 by norm_num]
      field_simp
      ring)))
  refine ⟨s * D, ?_, ?_⟩
  · calc s * D + D = (s + 1) * D := by ring
      _ ≤ 32 * 2 ^ D * D := Nat.mul_le_mul_right D hs
  · norm_num at h ⊢
    linarith

end Limit

end Rati.Values.TrackerMarket
