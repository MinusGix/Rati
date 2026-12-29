/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayPlan
import Rati.LogicalInduction.EffectiveRelayChoice
import Rati.LogicalInduction.EffectiveRelayCapital

/-!
# Playing the trading blocks on the published tape

Use a calendar chosen in advance. It supports all possible stages
up to the block index. The initial stage and account balances depend
only on earlier blocks. The decision to try the next slot can be made
before seeing that slot's prices.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

noncomputable def need (k i : ℕ) : ℕ := Classical.choose (choice k (level_pos k i))

/-- Block r can start at any of the stages 0 through r. -/
noncomputable def mesh (r : ℕ) : ℕ :=
  (range (r+1)).sup fun k => (range (length k)).sup (need k)

abbrev Game (h a b : ℕ → ℕ) := Plan h a b mesh

variable {h a b : ℕ → ℕ} {P Q : Prices} {r k i n : ℕ}

def observe (a b : ℕ → ℕ) (P : Prices) (n : ℕ) (s : Bool) :=
  digit (if s then b n else a n) (P n (leg s n))

/-- The reference reader trades the future copy, the other reader the
current copy. Each order pairs this quantity with its opposite in B. -/
def dest (h : ℕ → ℕ) (n : ℕ) (s : Bool) := if s then n else h n

namespace Plan

variable (p : Game h a b)

theorem earlier (hi : i < length r) : p.date r i < p.start (r+1) :=
  (p.openAt r i i hi hi).trans_lt (p.closed r i hi)

noncomputable def select (hk : k ≤ r) (hi : i < length k) :
    Choice (p.date r i) (h (p.date r i)) k (level k i) (a (p.date r i)) (b (p.date r i)) :=
  let cap : need k i ≤ mesh r :=
    (le_sup (f := need k) (mem_range.mpr hi)).trans
      (le_sup (f := fun z => (range (length z)).sup (need z))
        (mem_range.mpr (Nat.lt_succ_of_le hk)))
  let f := p.fine r i (hi.trans_le (length_mono hk))
  Classical.choice ((Classical.choose_spec (choice k (level_pos k i))) _ _ _ _
    (cap.trans f.1) (cap.trans f.2))

noncomputable def orders (r k i : ℕ) (s z : Bool) : ExpressibleFeature Claim ℚ :=
  if ok : k ≤ r ∧ i < length k then
    let c := p.select ok.1 ok.2
    if s then c.right z else c.left z
  else .const 0

theorem rank (r k i : ℕ) (s z : Bool) : (p.orders r k i s z).rank ≤ p.date r i := by
  unfold orders
  split
  next ok =>
    cases s
    · exact (p.select ok.1 ok.2).rankLeft z
    exact (p.select ok.1 ok.2).rankRight z
  exact Nat.zero_le _

noncomputable def tape (P : Prices) (r k : ℕ) : Tape :=
  fun i => ⟨fun s => (p.orders r k i s (observe a b P (p.date r i) s)).eval P,
    fun s => gap P (p.date r i) (dest h (p.date r i) s)⟩

theorem valid (unit : UnitPrices P) (hk : k ≤ r) : (p.tape P r k).Valid k := by
  intro i hi
  simp only [tape, orders, dite_eq_left (And.intro hk hi)]
  exact (p.select hk hi).valid P unit

theorem tape_agree (same : ∀ j ≤ p.date r i, P j = Q j) :
    p.tape P r k i = p.tape Q r k i := by
  have eq (s) : observe a b P (p.date r i) s = observe a b Q (p.date r i) s := by
    simp only [observe, same _ le_rfl]
  unfold tape
  refine congrArg₂ Record.mk (funext fun s => ?_) (funext fun s => ?_)
  · rw [eq s]
    exact (p.orders ..).eval_causal fun j hj => same j (hj.trans (p.rank ..))
  simp only [gap, same _ le_rfl]

noncomputable def account (P : Prices) : ℕ → Account
  | 0 => Account.initial
  | r+1 => (account P r).close (p.tape P r (account P r).stage)

theorem stage_le (P : Prices) (r : ℕ) : (p.account P r).stage ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [account]
    exact (Account.stages ..).trans (Nat.succ_le_succ ih)

theorem good (unit : UnitPrices P) (r : ℕ) : (p.account P r).Good := by
  induction r with
  | zero => exact Account.start
  | succ r ih => exact ih.close (p.valid unit (p.stage_le P r))

theorem agree (same : ∀ n < p.start r, P n = Q n) : p.account P r = p.account Q r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have earlier := ih (fun j lt => same _ (lt.trans (p.inc (Nat.lt_succ_self _))))
    rw [account, account, earlier]
    obtain ⟨adv, net⟩ := Tape.close_congr (k := (p.account Q r).stage)
      (u := p.tape P r (p.account Q r).stage) (v := p.tape Q r (p.account Q r).stage)
      fun i hi => p.tape_agree fun j hj =>
        same _ (hj.trans_lt (p.earlier (hi.trans_le (length_mono (p.stage_le Q r)))))
    by_cases changeStage : (p.tape P r (p.account Q r).stage).Advance (p.account Q r).stage
    · simp only [Account.close, ite_eq_left changeStage, ite_eq_left (adv.mp changeStage),
        Tape.factor, net]
    simp only [Account.close, ite_eq_right changeStage, ite_eq_right (mt adv.mpr changeStage),
      Tape.factor, net]

noncomputable def last (P : Prices) (r : ℕ) :=
  (p.tape P r (p.account P r).stage).stop (p.account P r).stage

theorem last_lt (P : Prices) (r : ℕ) : p.last P r < length r :=
  (Tape.inside ..).trans_le (length_mono (p.stage_le P r))

theorem live_congr (same : ∀ n < p.date r i, P n = Q n) :
    i ≤ p.last P r ↔ i ≤ p.last Q r := by
  unfold last
  rw [p.agree (fun n lt => same n (lt.trans_le (p.early r i)))]
  exact Tape.active_congr (fun j hj => p.tape_agree fun n hn =>
    same n (hn.trans_lt (p.order r hj)))

end Plan
end Rati.LogicalInduction.Universal.Effective.Corner.Relay
