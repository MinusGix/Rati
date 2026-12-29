/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCeilingTerms
import Rati.LogicalInduction.EffectiveHandoffOmitOpening
import Rati.LogicalInduction.EffectiveHandoffOmissionStage

/-!
# Choosing which account to grow

Let H be the desired scale of the profit ceiling. Before the omitted
stage, allow gains for the lead account while it has less than H.
Once it reaches H, force an advance with a small discount on the
later copy. At the omitted stage only the omitted account can win.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable {many : Long h} {p : Person} {w : State} {H : ℚ}

def Move (q : Block h) (v : Relay.Record) : Prop :=
  v.discount true = 0 ∧ v.discount false = Relay.fee q.stage

def Plan (k : ℕ) (H : ℚ) (q : Block h) (P : Prices) : Prop :=
  (q.stage = k ∧ Omission.Held k q P) ∨
  (q.stage ≠ k ∧ q.money.gross .left < H ∧ Principals.Start false (q.tape P 0)) ∨
  (q.stage ≠ k ∧ H ≤ q.money.gross .left ∧ Move q (q.tape P 0))

def want (k : ℕ) (H : ℚ) (q : Block h) (i : ℕ) (v : Relay.Record) :=
  if q.stage = k then Omission.Desired k q i v
  else i = 0 → if q.money.gross .left < H then Principals.Start false v else Move q v

theorem choose (k : ℕ) (H : ℚ) (ok : q.money.Good) (hi : i < length q.stage)
    (prices : UnitPrices P) :
    ∃ V : Proposer.Quote Claim, want k H q i (q.tape (spliceMarket P (q.date i) V.val) i) := by
  by_cases eq : q.stage = k
  · simpa only [want, ite_eq_left eq] using Omission.supply k ok hi prices
  simp only [want, ite_eq_right eq]
  by_cases start : i = 0
  · subst i
    by_cases low : q.money.gross .left < H
    · obtain ⟨V, rule⟩ := Principals.supply false ok prices
      exact ⟨V, fun _ => by rw [ite_eq_left low]; exact rule⟩
    have pos := (Relay.fee_pos q.stage).le
    have up : Relay.fee q.stage ≤ 1 / 2 := (Relay.fee_le _).trans (by norm_num)
    have early : q.date 0 < q.target := by unfold Block.date Block.target; omega
    refine ⟨⟨_, Omission.legal (q.date 0) q.target pos up le_rfl (by norm_num)⟩, fun _ => ?_⟩
    rw [ite_eq_right low]
    exact ⟨Omission.current q 0 P _ 0, (Omission.later early P _ 0).trans (by simp [factor])⟩
  exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, fun yes => (start yes).elim⟩

theorem Plan.of_want (set : ∀ i ≤ q.last P, want k H q i (q.tape P i)) : Plan k H q P := by
  by_cases eq : q.stage = k
  · refine .inl ⟨eq, fun i hi => ?_⟩
    simpa only [want, ite_eq_left eq] using set i hi
  have rule := set 0 (Nat.zero_le _)
  rw [want, ite_eq_right eq] at rule
  by_cases low : q.money.gross .left < H
  · exact .inr (.inl ⟨eq, low, by simpa only [ite_eq_left low] using rule rfl⟩)
  exact .inr (.inr ⟨eq, le_of_not_gt low, by simpa only [ite_eq_right low] using rule rfl⟩)

theorem market (many : Long h) (k : ℕ) (H : ℚ) :
    ∃ P : Prices, UnitPrices P ∧ ∀ r, Plan k H (play many P r) P := by
  obtain ⟨P, prices, set⟩ := Omission.prescribe many (want k H)
    (fun ok hi prices => choose k H ok hi prices)
  exact ⟨P, prices, fun r => Plan.of_want (set r)⟩

theorem Move.out (act : Move q (q.tape P 0)) (prices : UnitPrices P) :
    q.last P = 0 ∧ q.advance P ∧ (q.tape P 0).quantity true = -stake q.stage := by
  have sell := (q.valid prices 0 ((Nat.zero_le _).trans_lt (q.inside P))).low
    (act.1.trans_le (Tape.level_pos q.stage (budget_pos _) _).le)
  have stop : q.last P = 0 :=
    Nat.eq_zero_of_not_pos fun lt => (Tape.before (u := q.tape P) (k := q.stage) lt).2.1 sell
  exact ⟨stop, .inl (by change (q.tape P (q.last P)).quantity true = _; rwa [stop]), sell⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Ceiling
