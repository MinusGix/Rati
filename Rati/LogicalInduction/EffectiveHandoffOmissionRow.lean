/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffTrial
import Rati.LogicalInduction.EffectiveHandoffCapitalFunding

/-!
# Holding the current reader to a small sale

For a fixed price of the current copy and a fixed discount on the
later copy, continuously vary the reference price. The current reader
must move from a full sale to a purchase. A sufficiently fine rational
mesh exhibits a strictly intermediate sale.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}

private theorem crossing (y : ℚ → ℚ) {L : ℚ} (nn : 0 ≤ L)
    (lip : ∀ a, 0 ≤ a → a ≤ 1 / 2 → ∀ b, 0 ≤ b → b ≤ 1 / 2 →
      |y a - y b| ≤ L * |a - b|)
    (low : y 0 < 0) (high : 0 ≤ y (1 / 2)) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 / 2 ∧ -1 < y a ∧ y a < 0 := by
  obtain ⟨N, large⟩ := exists_nat_gt L
  have pos := nn.trans_lt large
  let d := (1 / 2 : ℚ) / N
  have dp : 0 < d := by unfold d; positivity
  have eq : (N : ℚ) * d = 1 / 2 := mul_div_cancel₀ _ pos.ne'
  have small : L * d < 1 := by linarith only [eq, mul_lt_mul_of_pos_right large dp]
  have hit : ∃ i : ℕ, 0 ≤ y (i * d) := ⟨N, by rwa [eq]⟩
  have lt : Nat.find hit ≤ N := Nat.find_min' hit (by rwa [eq])
  have up := Nat.find_spec hit
  cases e : Nat.find hit with
  | zero => simp [e, low.not_ge] at up
  | succ j =>
    have neg : y (j * d) < 0 := lt_of_not_ge (Nat.find_min hit (by omega))
    rw [e] at up lt
    have ub : ((j+1 : ℕ) : ℚ) * d ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lt) dp.le).trans_eq eq
    have le : (j : ℚ) * d ≤ 1 / 2 := by rw [Nat.cast_succ] at ub; linarith only [dp, ub]
    have h := (le_abs_self _).trans (lip ((j+1 : ℕ) * d) (by positivity) ub
      (j * d) (by positivity) le)
    rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left, abs_of_pos dp] at h
    rw [Nat.cast_succ, add_mul, one_mul] at up
    exact ⟨_, by positivity, le, by linarith only [h, small, up], neg⟩

def row (n j : ℕ) (e d : ℚ) (c : Claim) :=
  if c = some n then 1 / 2 else if c = some j then 1 / 2 + d - e else 1 / 2 + d

theorem legal (n j : ℕ) (lo : 0 ≤ e) (hi : e ≤ 1 / 2)
    (l : 0 ≤ d) (u : d ≤ 1 / 2) : ∀ c, 0 ≤ row n j e d c ∧ row n j e d c ≤ 1 := by
  intro c
  unfold row
  split_ifs <;> constructor <;> linarith

private theorem near (n j : ℕ) (e a b : ℚ) (c : Claim) :
    |row n j e a c - row n j e b c| ≤ |a - b| := by
  unfold row
  split_ifs
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  all_goals apply le_of_eq; congr 1; ring

def trial (q : Block h) (i : ℕ) (P : Prices) (e d : ℚ) :=
  spliceMarket P (q.date i) (row (q.date i) q.target e d)

private theorem unit (prices : UnitPrices P) (lo : 0 ≤ e) (hi : e ≤ 1 / 2)
    (l : 0 ≤ d) (u : d ≤ 1 / 2) : UnitPrices (trial q i P e d) := by
  intro j
  by_cases eq : j = q.date i
  · subst j
    rw [trial, spliceMarket_self]
    exact legal _ _ lo hi l u
  simp only [trial, spliceMarket, ite_eq_right eq]
  exact prices j

theorem current (q : Block h) (i : ℕ) (P : Prices) (e d : ℚ) :
    (q.tape (trial q i P e d) i).discount true = d := by
  simp [Block.tape, trial, Relay.gap, spliceMarket_self, row]

theorem later (early : q.date i < q.target) (P : Prices) (e d : ℚ) :
    (q.tape (trial q i P e d) i).discount false = factor q.stage i * e := by
  simp [Block.tape, trial, Relay.gap, spliceMarket_self, row, early.ne']

theorem small_sale (ok : q.money.Good) (hi : i < length q.stage) (prices : UnitPrices P)
    (lo : 0 ≤ e) (le : e ≤ 1 / 2) :
    ∃ d, 0 ≤ d ∧ d ≤ 1 / 2 ∧
      -1 < (q.tape (trial q i P e d) i).quantity true ∧
      (q.tape (trial q i P e d) i).quantity true < 0 := by
  let y (d) := (q.tape (trial q i P e d) i).quantity true
  let F := q.orderAt i true (digit (q.date i) (1 / 2))
  have eq (d) : y d = F.eval (trial q i P e d) := by
    simp [y, F, Block.tape, Block.observe, trial, leg, spliceMarket_self, row]
  have pos := Tape.level_pos q.stage (budget_pos q.money) i
  have size : level q.stage (budget q.money) i ≤ 1/4 := by
    have le := Tape.level_le q.stage (budget_pos q.money) i
    rw [budget, ite_eq_left ok.fee_pos] at le pos ⊢
    have small : q.money.fee ≤ 1 / 4 := ok.fee_le.trans (Relay.fee_le _)
    linarith only [le, pos, small, mul_le_mul_of_nonneg_right
      (one_le_stake q.stage) pos.le]
  apply crossing y F.lip_nonneg
  · intro a al au b bl bu
    rw [eq, eq]
    exact F.abs_eval_sub_le (q.date i) (unit prices lo le al au) (unit prices lo le bl bu)
      (q.rank ..) (fun j lt => by simp only [trial, spliceMarket_eq_of_lt _ _ _ lt])
      (abs_nonneg _) (fun c _ => by
        simp only [trial, spliceMarket_self]
        exact near _ _ _ _ _ _)
  · have low := (q.valid (unit (q := q) (i := i) prices lo le (le_refl 0) (by norm_num)) i hi).low
      (by rw [current]; exact pos.le)
    exact low.trans_lt (neg_lt_zero.mpr (stake_pos _))
  have out :=
    (q.valid (unit (q := q) (i := i) prices lo le (by norm_num) (le_refl (1 / 2))) i hi).high
    (by rw [current]; linarith only [size])
  exact zero_le_one.trans_eq out.symm

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission
