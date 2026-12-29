/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffLedger

/-!
# Within-block losses and peaks

All advance trades of a block concern one and the same claim. Its
short position can be charged exactly once per reader. The trader
restricted to the current copy has only one live order on any day.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)
variable {w : State} {p : Person}

namespace Block

variable (q : Block h)

private theorem earlier (P : Prices) (live : w ∈ stream.atDay n) (le : q.date i ≤ n) :
    ∑ j ∈ range (i + 1), q.liability P .right w j =
      (q.tape P).shares q.stage i .right * Relay.loss w (q.date i) := by
  have zero (j : ℕ) (hj : j ∈ range i) : q.liability P .right w j = 0 := by
    have lt := (q.order (mem_range.mp hj)).trans_le le
    simp [liability, copy, Relay.resolved live lt]
  rw [sum_range_succ, sum_eq_zero zero, zero_add]
  rfl

private theorem single (P : Prices) (s : Role) (h : s ≠ .right) (w : State) (j : ℕ) :
    ∑ i ∈ range j, q.liability P s w i =
      (∑ i ∈ range j, (q.tape P).shares q.stage i s) * Relay.loss w q.target := by
  simp only [liability, copy, ite_eq_right h, sum_mul]

theorem liability_le (prices : UnitPrices P) (s : Role) (live : w ∈ stream.atDay n) :
    ∑ i ∈ range (q.count P (n+1)), q.liability P s w i ≤ if s = .aux then 0 else 1 := by
  let j := q.count P (n + 1)
  have cap : j ≤ q.last P + 1 := min_le_left ..
  have valid := q.valid prices
  have pos := budget_pos q.money
  cases s with
  | right =>
    change ∑ i ∈ range j, q.liability P Role.right w i ≤ 1
    cases eq : j with
    | zero => simp
    | succ i =>
      have mem : i < q.count P (n + 1) := by change i < j; omega
      obtain ⟨within, today⟩ := q.count_iff.mp mem
      rw [q.earlier P live (Nat.le_of_lt_succ today)]
      exact (mul_le_of_le_one_left (Relay.loss_unit w _).1 (valid.right pos i within)).trans
        (Relay.loss_unit w _).2
  | left =>
    rw [q.single P .left (by decide)]
    exact (mul_le_of_le_one_left (Relay.loss_unit w _).1 (valid.left pos j cap)).trans
      (Relay.loss_unit w _).2
  | aux =>
    rw [q.single P .aux (by decide)]
    exact mul_nonpos_of_nonpos_of_nonneg (valid.auxiliary pos j cap) (Relay.loss_unit w _).1

theorem funded (prices : UnitPrices P) (ok : q.money.Good) (s : Role)
    (live : w ∈ stream.atDay n) :
    0 ≤ q.money.gross s + q.mark P s w (q.count P (n + 1)) := by
  have paid := ok.funded s ((q.paid prices ok).loss ok.fee_pos s (q.count P (n + 1))
    (min_le_left ..))
  have loss := mul_le_mul_of_nonneg_left (q.liability_le prices s live) (ok.scale_pos s).le
  unfold mark
  by_cases core : s = .aux
  · rw [ite_eq_left core] at loss
    linarith only [paid, loss, ok.pos s]
  rw [ite_eq_right core] at loss
  linarith only [paid, loss, ok.pos s, ok.core s core]

noncomputable def finish (P : Prices) := q.date (q.last P)

/-- At the stopping date, one of the two principal accounts witnesses
an advance by holding at least the target number of short units. -/
theorem peak (prices : UnitPrices P) (ok : q.money.Good) (up : q.advance P) :
    ∃ s : Role, s ≠ .aux ∧ q.money.scale s * stake q.stage ≤
      q.money.gross s + q.mark P s (Relay.downturn (q.finish P)) (q.last P + 1) := by
  have win : ∃ s : Role, s ≠ .aux ∧
      ∑ i ∈ range (q.last P + 1), q.liability P s (Relay.downturn (q.finish P)) i ≤
        -stake q.stage := by
    rcases (q.valid prices).peak (budget_pos _) up with right | left
    · refine ⟨.right, by decide, ?_⟩
      rw [q.earlier P (Relay.downturn_live (q.finish P)) le_rfl,
        finish, Relay.downturn_loss (le_refl (q.date (q.last P))), mul_one]
      exact right.le
    refine ⟨.left, by decide, ?_⟩
    rw [q.single P .left (by decide), finish,
      Relay.downturn_loss (q.endpoint (q.inside P)), mul_one]
    exact left
  obtain ⟨s, core, sale⟩ := win
  refine ⟨s, core, ?_⟩
  unfold mark
  have paid := ok.funded s ((q.paid prices ok).loss ok.fee_pos s (q.last P + 1) le_rfl)
  linarith only [paid, ok.pos s, mul_le_mul_of_nonneg_left sale (ok.scale_pos s).le]

end Block

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
