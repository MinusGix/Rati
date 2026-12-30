/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOmissionRow
import Rati.LogicalInduction.EffectiveHandoffAccounts

/-!
# Quoting against all but one helper

All earlier stages see zero prices. At stage k, the current copy
stays fixed while the reference quote induces a strictly partial sale.
The distant copy has no discount on the first day and half a unit of
discount on the second. These rules only use the current active slot.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable {q : Block h} {d e : ℚ}
variable (many : Long h)

theorem middle_large (k : ℕ) : 2 ≤ middle k := by
  unfold middle
  have base : 2 ≤ 512 * (k + 1) := by omega
  exact (show 2 ≤ 2 ^ 3 by decide).trans ((Nat.pow_le_pow_left base 3).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

def Desired (k : ℕ) (q : Block h) (i : ℕ) (v : Relay.Record) : Prop :=
  if q.stage = k then i ≤ 1 →
    0 ≤ v.discount true ∧ v.discount false = (if i = 0 then 0 else lot q.stage / 2) ∧
    -1 < v.quantity true ∧ v.quantity true < 0
  else v.discount true = 0 ∧ v.discount false = 0

def SetUp (k : ℕ) (P : Prices) : Prop :=
  ∀ r, let q := play many P r
       ∀ i ≤ q.last P, Desired k q i (q.tape P i)

theorem supply (k : ℕ) (ok : q.money.Good) (hi : i < length q.stage)
    (prices : UnitPrices P) :
    ∃ V : Proposer.Quote Claim, Desired k q i (q.tape (spliceMarket P (q.date i) V.val) i) := by
  by_cases same : q.stage = k
  · by_cases begin : i ≤ 1
    · let e : ℚ := if i = 0 then 0 else 1/2
      have lo : 0 ≤ e := by unfold e; split <;> norm_num
      have up : e ≤ 1 / 2 := by unfold e; split <;> norm_num
      obtain ⟨d, l, u, left, right⟩ := small_sale ok hi prices lo up
      have large := middle_large q.stage
      have lt : q.date i < q.target := by unfold Block.date Block.target; omega
      refine ⟨⟨_, legal (q.date i) q.target lo up l u⟩, ?_⟩
      rw [Desired, ite_eq_left same]
      refine fun _ => ⟨?_, ?_, left, right⟩
      · exact (current q i P e d).symm ▸ l
      change (q.tape (trial q i P e d) i).discount false = _
      rw [later lt]
      have ne : i ≠ middle q.stage + 1 := by omega
      unfold factor e
      split_ifs <;> ring
    exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, by simp [Desired, same, begin]⟩
  exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩, by
    simp [Desired, same, Block.tape, Relay.gap, spliceMarket_self]⟩

/-- All prescriptions at this date are met by the reference market. -/
def Matches (want : Block h → ℕ → Relay.Record → Prop) (P : Prices) (n : ℕ) :=
  ∀ x, Active many P n x →
    let q := play many P x.1
    want q x.2 (q.tape P x.2)

/-- Copy a reference history exactly for as long as it already meets
the prescription. When it ceases to do so, switch to the supplied rule. -/
theorem track (legal : UnitPrices Q) (want : Block h → ℕ → Relay.Record → Prop)
    (fill : ∀ {q : Block h} {i : ℕ} {P : Prices}, q.money.Good → i < length q.stage →
      UnitPrices P → ∃ V : Proposer.Quote Claim,
        want q i (q.tape (spliceMarket P (q.date i) V.val) i)) :
    ∃ P : Prices, UnitPrices P ∧
      (∀ n, (∀ j ≤ n, Matches many want Q j) → P n = Q n) ∧
      ∀ r, let q := play many P r
           ∀ i ≤ q.last P, want q i (q.tape P i) := by
  have post (n : ℕ) (hist : History Claim) :
      ∃ V : Proposer.Quote Claim,
        (((∀ j < n, hist.val j = Q j) ∧ Matches many want Q n) → V.val = Q n) ∧
        ∀ x, Active many hist.val n x →
          let q := play many hist.val x.1
          want q x.2 (q.tape (spliceMarket hist.val n V.val) x.2) := by
    by_cases bad : (∀ j < n, hist.val j = Q j) ∧ Matches many want Q n
    · refine ⟨⟨Q n, legal n⟩, fun _ => rfl, fun x act => ?_⟩
      obtain ⟨eq, yes⟩ := persists many act bad.1
      have past : ∀ j ≤ (play many hist.val x.1).date x.2,
          spliceMarket hist.val n (Q n) j = Q j := by
        rw [act.2]
        intro j le
        rcases le.eq_or_lt with rfl | lt
        · exact spliceMarket_self ..
        rw [spliceMarket_eq_of_lt _ _ _ lt, bad.1 j lt]
      dsimp only
      rw [Block.tape_agree _ past, eq]
      exact bad.2 x yes
    by_cases ex : ∃ x, Active many hist.val n x
    · obtain ⟨x, act⟩ := ex
      let q := play many hist.val x.1
      obtain ⟨V, ok⟩ := fill (good many hist.property x.1)
        (act.1.trans_lt (q.inside hist.val)) hist.property
      refine ⟨V, fun copy => (bad copy).elim, fun y yes => ?_⟩
      rw [active_eq many yes act, ← act.2]
      exact ok
    exact ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩,
      fun copy => (bad copy).elim, fun x yes => (ex ⟨x, yes⟩).elim⟩
  choose rule step using post
  let P := Rule.market rule
  refine ⟨P, Rule.unit rule, ?_, fun r i hi => ?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ok
      let hist := Rule.history rule n
      apply (Rule.market_eq rule n).trans
      exact (step n hist).1 ⟨fun j lt => (Rule.past rule n j lt).trans
        (ih j lt (fun i le => ok i (le.trans lt.le))), ok _ le_rfl⟩
  let n := (play many P r).date i
  let hist := Rule.history rule n
  have past : ∀ j < n, hist.val j = P j := Rule.past rule n
  have here : Active many P n (r, i) := ⟨hi, rfl⟩
  obtain ⟨eq, yes⟩ := persists many here fun j lt => (past j lt).symm
  have ok := (step n hist).2 (r, i) yes
  change play many P r = play many hist.val r at eq
  dsimp only at ok ⊢
  rw [← eq] at ok
  apply (show (play many P r).tape (spliceMarket hist.val n (rule n hist).val) i =
    (play many P r).tape P i from Block.tape_agree _ ?_) ▸ ok
  intro j le
  change j ≤ n at le
  rcases le.eq_or_lt with rfl | lt
  · rw [spliceMarket_self]
    exact (Rule.market_eq rule n).symm
  rw [spliceMarket_eq_of_lt _ _ _ lt, past j lt]

/-- Implement a prescription on every active slot, even though the
block schedule, the account balances and the menu all depend on the
price history being constructed. -/
theorem prescribe (want : Block h → ℕ → Relay.Record → Prop)
    (fill : ∀ {q : Block h} {i : ℕ} {P : Prices}, q.money.Good → i < length q.stage →
      UnitPrices P → ∃ V : Proposer.Quote Claim,
        want q i (q.tape (spliceMarket P (q.date i) V.val) i)) :
    ∃ P : Prices, UnitPrices P ∧ ∀ r, let q := play many P r
                                     ∀ i ≤ q.last P, want q i (q.tape P i) := by
  obtain ⟨P, prices, _, play⟩ := track many
    (Q := 0) (fun _ _ => ⟨le_rfl, zero_le_one⟩) want fill
  exact ⟨P, prices, play⟩

theorem build (k : ℕ) : ∃ P : Prices, UnitPrices P ∧ SetUp many k P :=
  prescribe many (Desired k) (fun ok hi prices => supply k ok hi prices)

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff.Omission
