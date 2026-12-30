/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffTrial

/-!
# Blocks scheduled from past prices

The next opening date is selected only after the current block
has finished. No current price can affect which block is traded
today, or whether the previous stop has already occurred.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)

namespace Block

variable (q : Block h)

noncomputable def last (P : Prices) := (q.tape P).stop q.stage
noncomputable def net (P : Prices) := (q.tape P).net q.stage
def advance (P : Prices) := (q.tape P).Advance q.stage

theorem inside (P : Prices) : q.last P < length q.stage := Tape.inside ..

theorem active_agree (past : ∀ j < q.date i, P j = Q j) :
    i ≤ q.last P ↔ i ≤ q.last Q :=
  Tape.active_congr fun _ lt => q.tape_agree fun _ le => past _ (le.trans_lt (q.order lt))

noncomputable def next (P : Prices) :=
  make many (q.money.close (q.net P) (q.advance P)) (q.target + 1)

theorem next_agree (past : ∀ j ≤ q.target, P j = Q j) : q.next many P = q.next many Q := by
  have same : ∀ i < length q.stage, q.tape P i = q.tape Q i :=
    fun _ lt => q.tape_agree fun _ le => past _ (le.trans (q.endpoint lt))
  obtain ⟨adv, money⟩ := Tape.close_congr same
  unfold next net advance
  rw [money, propext adv]

end Block

noncomputable def play (P : Prices) : ℕ → Block h
  | 0 => Block.make many Account.initial 0
  | r + 1 => (play P r).next many P

theorem next_money (P : Prices) (r : ℕ) :
    (play many P (r + 1)).money = (play many P r).money.close
      ((play many P r).net P) ((play many P r).advance P) := by rw [play]; rfl

theorem separated (P : Prices) (r : ℕ) :
    (play many P r).target < (play many P (r + 1)).day := by
  rw [play]
  exact Block.make_late ..

theorem growing (P : Prices) : StrictMono (fun r => (play many P r).day) := by
  apply strictMono_nat_of_lt_succ
  intro r
  exact (Nat.le_add_right ..).trans_lt (separated many P r)

theorem determined (past : ∀ j < (play many P r).day, P j = Q j) :
    play many P r = play many Q r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have earlier : ∀ j ≤ (play many P r).target, P j = Q j :=
      fun _ le => past _ (le.trans_lt (separated many P r))
    have same := ih (fun _ lt => past _ (lt.trans (growing many P (Nat.lt_succ_self r))))
    rw [play, play, ← same, Block.next_agree many _ earlier]

def Active (P : Prices) (n : ℕ) (x : ℕ × ℕ) : Prop :=
  let q := play many P x.1
  x.2 ≤ q.last P ∧ q.date x.2 = n

theorem active_eq {v w : ℕ × ℕ} (x : Active many P n v) (y : Active many P n w) : v = w := by
  have bounds {v : ℕ × ℕ} (ok : Active many P n v) :
      (play many P v.1).day ≤ n ∧ n < (play many P (v.1 + 1)).day := by
    let q := play many P v.1
    exact ⟨(q.later _).trans_eq ok.2, ok.2 ▸
      (q.endpoint (ok.1.trans_lt (q.inside P))).trans_lt (separated many P v.1)⟩
  obtain ⟨l, u⟩ := bounds x
  obtain ⟨l', u'⟩ := bounds y
  have eq : v.1 = w.1 :=
    le_antisymm (Nat.le_of_lt_succ ((growing many P).lt_iff_lt.mp (l.trans_lt u')))
      (Nat.le_of_lt_succ ((growing many P).lt_iff_lt.mp (l'.trans_lt u)))
  exact Prod.ext eq ((play many P v.1).order.injective
    (x.2.trans (y.2.symm.trans (congrArg (fun r => (play many P r).date w.2) eq.symm))))

theorem persists {v : ℕ × ℕ} (ok : Active many P n v) (past : ∀ j < n, P j = Q j) :
    play many P v.1 = play many Q v.1 ∧ Active many Q n v := by
  have le := ((play many P v.1).later v.2).trans_eq ok.2
  have same := determined many (r := v.1) (fun _ lt => past _ (lt.trans_le le))
  have yes := ((play many P v.1).active_agree (i := v.2) (Q := Q)
    (fun _ lt => past _ (lt.trans_eq ok.2))).mp ok.1
  refine ⟨same, ?_⟩
  simp only [Active, ← same]
  exact ⟨yes, ok.2⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
