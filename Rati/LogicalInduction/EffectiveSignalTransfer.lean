/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSignal

/-!
# Safety under a changing reference world

The price change from mixing in a current world affects the day's
cash outlay equally on every settlement. The trader's downside bound
in that world limits the possible saving in cash. To make those
savings summable, control the mixing weight both on its own and
after multiplying by the trader's previous wealth in that world.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {X Y Q : Market Φ ℚ} {T T' : Trader Φ ℚ} {a : ℕ → ℚ} {v : ℕ → World}

/-- Express the change in cash outlay using the settlement in the reference world. -/
theorem cash_identity (T : Trader Φ ℚ) (n : ℕ)
    (mix : ∀ j, Y n j = a n * eval (v n) j + (1 - a n) * X n j) :
    (1 - a n) * (value (X n) (T n) - value (Y n) (T n)) =
      -(a n) * dayProfit Y eval T (v n) n := by
  have eq : Y n = a n • eval (v n) + (1 - a n) • X n := funext mix
  rw [dayProfit, profit_value, eq, value_add_left, value_smul_left, value_smul_left]
  ring

private theorem charge_bound {x y z a d h B : ℚ}
    (lo : 0 ≤ a) (hi : a ≤ 1 / 2) (small : a ≤ d) (past : a * (1 + h) ≤ d)
    (risk : -B ≤ h + z) (close : z - y ≤ d) (cash : (1 - a) * x = -a * y) :
    max 0 x ≤ 2 * (|B| + 2) * d := by
  have nn := lo.trans small
  have loss : -y ≤ |B| + h + d := by linarith only [risk, close, le_abs_self B]
  have err := mul_le_of_le_one_left nn (show a ≤ 1 by linarith only [hi])
  have cap : (1 - a) * x ≤ (|B| + 2) * d := by
    linarith only [mul_le_mul_of_nonneg_left loss lo,
      mul_le_mul_of_nonneg_right small (abs_nonneg B), cash, past, lo, err]
  have free : 0 ≤ 2 * (|B| + 2) * d := by positivity
  refine max_le free ?_
  rcases le_total x 0 with neg | pos
  · exact neg.trans free
  linarith only [mul_le_mul_of_nonneg_right hi pos, cap]

/-- A finite error budget suffices. The condition on past wealth
only needs to hold at the reference world chosen on the current date.
Neither the prices nor the individual trade sizes require a common bound. -/
theorem transfer_of_cost {d : ℕ → ℚ}
    (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b)
    (safe : ¬ ExploitsStream W eval X T) (cost : FiniteCost d)
    (close : ∃ i, ∀ n ≥ i, ∀ w ∈ W.atDay n,
      |dayProfit Q eval T' w n - dayProfit Y eval T w n| ≤ d n)
    (mix : ∀ n j, Y n j = a n * eval (v n) j + (1 - a n) * X n j)
    (live : ∀ n, v n ∈ W.atDay n)
    (size : ∀ n, 0 ≤ a n ∧ a n ≤ 1 / 2)
    (small : ∃ i, ∀ n ≥ i, a n ≤ d n ∧
      a n * (1 + ∑ j ∈ range n, dayProfit Q eval T' (v n) j) ≤ d n) :
    ¬ ExploitsStream W eval Q T' := by
  intro exploit
  obtain ⟨B, risk⟩ := exploit.1
  obtain ⟨M, _, error⟩ := Reader.close_of_tail bounded cost close
  obtain ⟨i, late⟩ := close
  obtain ⟨k, control⟩ := small
  let fee (n : ℕ) := max 0 (value (X n) (T n) - value (Y n) (T n))
  have paid : FiniteCost fee := by
    obtain ⟨C, cap⟩ := cost.2
    refine FiniteCost.of_tail (m := max i k) (d := 2 * (|B| + 2) * C)
      (fun n => le_max_left _ _) (fun n _ => ?_)
    have budget : (∑ t ∈ Ico (max i k) n, d t) ≤ C :=
      (sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (mem_Ico.mp h).2)
        (fun t _ _ => cost.1 t)).trans (cap n)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left budget (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ti, tk⟩ := max_le_iff.mp (mem_Ico.mp ht).1
    have loss := risk t (v t) (live t)
    rw [worldProfit, sum_range_succ] at loss
    obtain ⟨tiny, past⟩ := control t tk
    exact charge_bound (size t).1 (size t).2 tiny past loss
      ((abs_le.mp (late t ti _ (live t))).2) (cash_identity T t (mix t))
  obtain ⟨C, cap⟩ := paid.2
  apply safe
  refine Reader.exploits_of_gap (M := M + C) exploit fun n w hw => ?_
  have cash : worldProfit Y eval T w n - worldProfit X eval T w n ≤ C := by
    rw [worldProfit, worldProfit, ← sum_sub_distrib]
    refine (sum_le_sum ?_).trans (cap (n + 1))
    intro t _
    rw [dayProfit, dayProfit, profit_value, profit_value, sub_sub_sub_cancel_left]
    exact le_max_right _ _
  linarith only [cash, (abs_le.mp (error n w hw)).2]

/-- Unit payoffs and geometrically decreasing error allowances suffice
when each day's reference fraction also accounts for the previous wealth. -/
theorem transfer
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (safe : ¬ ExploitsStream W eval X T)
    (close : ∃ i, ∀ n ≥ i, ∀ w ∈ W.atDay n,
      |dayProfit Q eval T' w n - dayProfit Y eval T w n| ≤ (1 / 2 : ℚ) ^ n)
    (mix : ∀ n j, Y n j = a n * eval (v n) j + (1 - a n) * X n j)
    (live : ∀ n, v n ∈ W.atDay n)
    (size : ∀ n, 0 ≤ a n ∧ a n ≤ 1 / 2)
    (small : ∃ i, ∀ n ≥ i, a n ≤ (1 / 2 : ℚ) ^ n ∧ ∀ w ∈ W.atDay n,
      a n * (1 + ∑ j ∈ range n, dayProfit Q eval T' w j) ≤ (1 / 2 : ℚ) ^ n) :
    ¬ ExploitsStream W eval Q T' := by
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  have cost : FiniteCost (fun n => (1 / 2 : ℚ) ^ n) := by
    refine ⟨fun n => by positivity, 2, fun n => ?_⟩
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ, ← sum_mul]
      linarith
  obtain ⟨i, late⟩ := small
  exact transfer_of_cost bounded safe cost close mix live size
    ⟨i, fun n hn => ⟨(late n hn).1, (late n hn).2 (v n) (live n)⟩⟩

end Rati.LogicalInduction.Universal.Effective.Signal
