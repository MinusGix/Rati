/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOmissionMarket
import Rati.LogicalInduction.EffectiveHandoffOrders

/-!
# Stopping each block at the opening slot

Omitting the lead reader allows the distant purchase to earn cash.
Omitting the current reader allows a purchase on the current copy.
In each market the other accounts have nonpositive cash gains and
the same stage starts again.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Principals

open Existence Adaptive Reader Finset
open Relay (lot lot_pos stake stake_pos one_le_stake)

variable {h : ℕ → ℕ} {P : Prices} {q : Block h} {s : Bool}

def missing (s : Bool) : Person := if s then .current else .lead

/-- In the first case only the current copy is discounted. In the second,
a discount of one half on the distant copy makes a full sale too costly. -/
def Start (s : Bool) (v : Relay.Record) : Prop :=
  if s then v.discount true = 1 / 2 ∧ v.discount false = 0
  else 0 ≤ v.discount true ∧ v.discount false = 1 / 2 ∧
    -1 < v.quantity true ∧ v.quantity true < 0

theorem supply (s : Bool) (ok : q.money.Good) (prices : UnitPrices P) :
    ∃ V : Proposer.Quote Claim, Start s (q.tape (spliceMarket P (q.date 0) V.val) 0) := by
  have early : q.date 0 < q.target := by unfold Block.date Block.target; omega
  cases s
  · have hit : 0 < length q.stage := by unfold length; omega
    obtain ⟨d, l, u, lo, hi⟩ := Omission.small_sale ok hit prices (by norm_num) (le_refl (1/2))
    refine ⟨⟨_, Omission.legal (q.date 0) q.target (by norm_num) (le_refl (1/2)) l u⟩,
      ?_, ?_, lo, hi⟩
    · exact (Omission.current q 0 P (1/2) d).symm ▸ l
    change (q.tape (Omission.trial q 0 P (1/2) d) 0).discount false = _
    rw [Omission.later early]
    simp [factor]
  refine ⟨⟨_, Omission.legal (q.date 0) q.target (le_refl 0) (by norm_num)
    (by norm_num) (le_refl (1/2))⟩, Omission.current q 0 P 0 (1/2), ?_⟩
  change (q.tape (Omission.trial q 0 P 0 (1/2)) 0).discount false = _
  rw [Omission.later early, mul_zero]

private theorem first_small (ok : q.money.Good) : q.first ≤ lot q.stage := by
  have pos := stake_pos q.stage
  have large := Relay.large_ratio q.stage
  have denom : 128 ≤ Relay.ratio q.stage ^ (length q.stage - 0 - 1) := by
    refine large.trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (le_trans (by norm_num : (1 : ℚ) ≤ 128) large)
      (show 1 ≤ length q.stage - 0 - 1 by unfold length; omega)
  calc
    _ ≤ (1 / 4) / (4 * stake q.stage) / 128 :=
      (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (ok.fee_le.trans (Relay.fee_le _))
          (by positivity)) (le_trans (by norm_num) denom)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) denom)
    _ ≤ lot q.stage := by unfold lot; field_simp; norm_num

/-- A partial current sale at the opening and a sufficiently costly
distant sale force a full purchase on the distant copy. -/
theorem purchase (ok : q.money.Good) (prices : UnitPrices P)
    (gap : (q.tape P 0).discount false = 1 / 2)
    (lo : -1 < (q.tape P 0).quantity true) (hi : (q.tape P 0).quantity true < 0) :
    (q.tape P 0).quantity false = 1 := by
  have hit := q.paid prices ok 0 ((Nat.zero_le _).trans_lt (q.inside P))
  have unsold := (lt_of_le_of_lt (neg_le_neg (one_le_stake q.stage)) lo).ne'
  have options := (hit.fork.resolve_left unsold).resolve_left (by linarith only [hi])
  refine options.resolve_right fun sale => ?_
  have cost := hit.costLeft
  rw [gap, sale] at cost
  have small : level q.stage q.money.fee 0 ≤ lot q.stage := first_small ok
  linarith only [small, cost, lot_pos q.stage]

theorem lot_small (k : ℕ) : lot k ≤ 1 / 4 := by
  rw [Relay.lot, div_le_iff₀ (mul_pos (by norm_num) (stake_pos _))]
  linarith only [one_le_stake k]

structure Restart (s : Bool) (q : Block h) (P : Prices) : Prop where
  stop : q.last P = 0
  stay : ¬q.advance P
  cash : ∀ p : Person, p ≠ missing s → (q.tape P).cash q.stage 0 p.role ≤ 0

theorem restart (begin : Start s (q.tape P 0)) (prices : UnitPrices P)
    (ok : q.money.Good) : Restart s q P := by
  have hit := q.paid prices ok 0 ((Nat.zero_le _).trans_lt (q.inside P))
  let v := q.tape P 0
  have turn : v.quantity true ≠ -stake q.stage ∧
      (v.quantity true = 1 ∨ v.quantity false = 1) ∧
      ∀ p : Person, p ≠ missing s → (q.tape P).cash q.stage 0 p.role ≤ 0 := by
    cases s
    · obtain ⟨lo, gap, partialSale, neg⟩ := begin
      have unsold := (lt_of_le_of_lt (neg_le_neg (one_le_stake q.stage)) partialSale).ne'
      have buy := purchase ok prices gap partialSale neg
      refine ⟨unsold, .inr buy, fun p keep => ?_⟩
      cases p with
      | lead => exact (keep rfl).elim
      | current => exact mul_nonpos_of_nonpos_of_nonneg neg.le lo
      | helper k =>
        change min 0 ((q.tape P 0).quantity false) * (q.tape P 0).discount false ≤ 0
        simp [buy]
    obtain ⟨gap, zero⟩ := begin
    have small : level q.stage q.money.fee 0 ≤ 1 / 4 :=
      (first_small ok).trans (lot_small _)
    have buy := hit.high (by linarith only [gap, small])
    refine ⟨by unfold v; linarith only [buy, stake_pos q.stage], .inl buy, fun p keep => ?_⟩
    cases p with
    | current => exact (keep rfl).elim
    | lead | helper => simp [Tape.cash, Person.role, zero]
  have done : ¬(q.tape P).More q.stage 0 :=
    fun next => turn.2.1.elim next.2.1 next.2.2
  have stop : q.last P = 0 :=
    Nat.eq_zero_of_not_pos fun lt => done (Tape.before (u := q.tape P) (k := q.stage) lt).2
  refine ⟨stop, ?_, turn.2.2⟩
  change (q.tape P).stop q.stage = 0 at stop
  unfold Block.advance Tape.Advance
  rw [stop]
  exact not_or.mpr ⟨turn.1, done⟩

theorem opening_market (many : Long h) (s : Bool) :
    ∃ P : Prices, UnitPrices P ∧ ∀ r, let q := play many P r
                                     Start s (q.tape P 0) := by
  have fill {q : Block h} {i : ℕ} {P : Prices} (ok : q.money.Good)
      (_ : i < length q.stage) (prices : UnitPrices P) :
      ∃ V : Proposer.Quote Claim, i = 0 →
        Start s (q.tape (spliceMarket P (q.date i) V.val) i) := by
    by_cases first : i = 0
    · subst i
      obtain ⟨V, seed⟩ := supply s ok prices
      exact ⟨V, fun _ => seed⟩
    exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun eq => (first eq).elim⟩
  obtain ⟨P, prices, rule⟩ := Omission.prescribe many (fun _ i v => i = 0 → Start s v) fill
  exact ⟨P, prices, fun r => rule r 0 (Nat.zero_le _) rfl⟩

theorem market (many : Long h) (s : Bool) :
    ∃ P : Prices, UnitPrices P ∧ ∀ r, Restart s (play many P r) P := by
  obtain ⟨P, prices, rule⟩ := opening_market many s
  exact ⟨P, prices, fun r => restart (rule r) prices (good many prices r)⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Principals
