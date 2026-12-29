/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonalClearing
import Rati.LogicalInduction.EffectivePersonalRow
import Rati.LogicalInduction.EffectivePersonalRestart

/-!
# Open and close a personal account

Use the budgeted firm for one fixed horizon, delaying trades until
the latest restart date. Earlier published prices remain available.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos scale_le)

variable {i n : ℕ} {a b d : ℚ}
variable {P Q : Prices} {T : Trader Claim ℚ}

/-- Recover the parameter sum from public prices. -/
def gap (P : Prices) (n : ℕ) := 8 * (P n none - P n (some n))

theorem gap_eq (ha : Box a) (hb : Box b) (eq : P n = row n a b) :
    gap P n = a + b := by
  unfold gap
  rw [eq]
  have h : Horizon.weight n n (some n) = scale n := by simp [Horizon.weight]
  have z : Horizon.weight n n none = 0 := rfl
  simp only [row, h, z, mul_zero, zero_div, min_eq_right zero_le_one]
  rw [mul_div_cancel_right₀ _ (scale_pos n).ne', min_eq_right (by linarith only [ha.2, hb.2])]
  ring

/-- All four quantities refer to one and the same start date. -/
noncomputable def snapshot (i : ℕ) (P : Prices) (T : Trader Claim ℚ) (n : ℕ) : Ticket :=
  ⟨start P T n, start P T (n + 1), Horizon.carry i T n, Horizon.exposure i T n⟩

theorem valid_snapshot (listed : Horizon.Listed i T) (safe : Funded P T)
    (le : i ≤ n) (ha : Box a) (hb : Box b) (eq : P n = row n a b)
    (low : (start P T n).mean ≤ 1) : (snapshot i P T n).Valid i a b := by
  unfold snapshot
  refine ⟨safe.start_ok n, low, safe.start_ok _, ?_, ?_⟩
  · have h := Horizon.weighted i safe n
    dsimp only
    linarith only [h]
  intro small
  have zero : value (payout none) (T n) = 0 := by simp [value, payout, Spread.pay]
  simp only [Horizon.exposure_eq, Balance.mean, start, sum_range_succ, dayProfit,
    profit_value, eq, row_value le ha hb small listed, Horizon.row, Horizon.shift,
    Horizon.gap, value_sub_left, value_smul_left, zero]
  have pos := scale_pos i
  field_simp
  ring

/-- One unit of permanent gain is enough for a reset. Otherwise the top
mark is at most five, and the expired copy costs at most eight. -/
theorem rolls (listed : Horizon.Listed i T) (safe : Funded P T)
    (low : (start P T (n + 1)).mean ≤ 1) :
    8 * (snapshot i P T (n + 1)).debit ≤ 8 - Horizon.exposure i T n := by
  have top : (start P T (n + 1)).top + 3 ≤ 8 := by
    unfold Balance.mean at low
    linarith only [low, (safe.start_ok (n + 1)).1]
  have bound := Horizon.roll_bound listed safe n
  change 8 * max 0 (-Horizon.carry i T (n + 1)) ≤ _
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le (by linarith only [Horizon.weighted i safe n, top]) (by linarith only [bound, top])

/-- An order book with a selectable activation date. -/
noncomputable def trader (s : Bool) (m : Team i) (P : Prices) (k : ℕ) :=
  (Calendar.Menu.desk s (restart m k)).trade P

variable (s : Bool) (m : Team i)

theorem empty (P : Prices) {k : ℕ} (le : n ≤ k) :
    (start P (trader s m P k) n).mean = 0 ∧ Horizon.carry i (trader s m P k) n = 0 := by
  have zero (j : ℕ) (hj : j ∈ range n) : trader s m P k j = 0 :=
    restart_zero m s P ((mem_range.mp hj).trans_le le)
  have off (w : State) : ∑ j ∈ range n, dayProfit P payout (trader s m P k) w j = 0 := by
    exact sum_eq_zero fun j hj => by simp [dayProfit, zero j hj, profit_value]
  rw [Horizon.carry, sum_eq_zero zero]
  simp [start, Balance.mean, off]

noncomputable def since (P : Prices) : ℕ → ℕ
  | 0 => i
  | n + 1 =>
    let k := since P n
    if i ≤ n ∧ (snapshot i P (trader s m P k) n).Reset i (gap P n) then n + 1 else k

noncomputable def account (P : Prices) (n : ℕ) :=
  snapshot i P (trader s m P (since s m P n)) n

theorem since_start (P : Prices) (le : n ≤ i) : since s m P n = i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ¬ i ≤ n := by omega
    simp only [since, e, false_and, ite_false, ih (by omega)]

theorem since_reset (le : i ≤ n) (hit : (account s m P n).Reset i (gap P n)) :
    since s m P (n + 1) = n + 1 := by
  unfold account at hit
  rw [since, ite_eq_left (And.intro le hit)]

theorem since_hold (stay : ¬ (account s m P n).Reset i (gap P n)) :
    since s m P (n + 1) = since s m P n := by
  rw [since, ite_eq_right (fun h => stay h.2)]


theorem fresh (P : Prices) (le : n ≤ i) :
    (account s m P n).before.mean = 0 ∧ (account s m P n).debit = 0 := by
  rw [account, since_start _ _ _ le]
  obtain ⟨z, w⟩ := empty s m P le
  exact ⟨z, by simp [Ticket.debit, snapshot, w]⟩

theorem erased (le : i ≤ n) (hit : (account s m P n).Reset i (gap P n)) :
    (account s m P (n + 1)).before.mean = 0 ∧ (account s m P (n + 1)).debit = 0 := by
  rw [account, since_reset _ _ le hit]
  obtain ⟨z, w⟩ := empty s m P (le_refl (n + 1))
  exact ⟨z, by simp [Ticket.debit, snapshot, w]⟩

theorem open_low (P : Prices) (n : ℕ) :
    (account s m P n).before.mean ≤ 1 := by
  cases n with
  | zero => rw [(fresh s m P (Nat.zero_le i)).1]; exact zero_le_one
  | succ n =>
    rcases le_or_gt i n with le | lt
    · by_cases hit : (account s m P n).Reset i (gap P n)
      · rw [(erased s m le hit).1]
        exact zero_le_one
      rw [account, since_hold _ _ hit]
      exact le_of_not_ge (not_or.mp hit).2
    rw [(fresh s m P lt).1]
    exact zero_le_one

abbrev Family := (i : ℕ) → Team i

noncomputable def column (s : Bool) (m : Family) (P : Prices) (n : ℕ) : Column :=
  fun i => account s (m i) P n

theorem follows (s : Bool) (m : Family) (prices : UnitPrices P) (n : ℕ) :
    Follows (column s m P n) (column s m P (n + 1)) n (gap P n) := by
  obtain ⟨z, w⟩ := fresh s (m (n + 1)) P le_rfl
  refine ⟨?_, z, w, fun i le hit => (erased s (m i) le hit).2, ?_⟩
  · intro i le
    unfold column
    rw [Ticket.next]
    split
    next hit => exact (erased _ _ le hit).1
    next stay => rw [account, since_hold _ _ stay]; rfl
  intro i _ stay
  unfold column at stay ⊢
  let k := since s (m i) P n
  let D := Calendar.Menu.desk s (restart (m i) k)
  have low : (start P (D.trade P) (n + 1)).mean ≤ 1 := le_of_not_ge (not_or.mp stay).2
  rw [account, since_hold _ _ stay]
  exact rolls (i := i) (D.listed P) (D.funded P prices) low

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
