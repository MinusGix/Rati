/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffPolicy
import Rati.LogicalInduction.EffectiveRelayMarks

/-!
# The mark of an active block

A block has no trades before the selected opening. Each trade in a copy
is paired with an opposite trade in the reference. The only adjustment
to permanent cash profit is the net liability on copies that may fail.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}
variable (many : Long h)
variable {w : State} {p : Person}

namespace Block

variable (q : Block h)

noncomputable def liability (P : Prices) (s : Role) (w : State) (i : ℕ) :=
  (q.tape P).shares q.stage i s * Relay.loss w (q.copy s i)

/-- This expression includes only the current block. -/
noncomputable def mark (P : Prices) (s : Role) (w : State) (j : ℕ) :=
  q.money.scale s * ((∑ i ∈ range j, (q.tape P).cash q.stage i s) -
    ∑ i ∈ range j, q.liability P s w i)

theorem copy_le (s : Role) (hi : i < length q.stage) : q.copy s i ≤ q.target := by
  unfold copy
  split
  · exact q.endpoint hi
  exact le_rfl

theorem settled (s : Role) (P : Prices) (live : w ∈ stream.atDay n) (late : q.target < n) :
    q.mark P s w (q.last P + 1) = q.money.scale s * q.net P s := by
  have off (i : ℕ) (hi : i ∈ range (q.last P + 1)) : q.liability P s w i = 0 := by
    have inside := (Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt (q.inside P)
    rw [liability, Relay.resolved live ((q.copy_le s inside).trans_lt late), mul_zero]
  rw [mark, sum_eq_zero off, sub_zero]
  rfl

theorem cash_eq (s : Role) (i : ℕ) (P : Prices) :
    (q.tape P).cash q.stage i s =
      (q.tape P).shares q.stage i s * Relay.gap P (q.date i) (q.copy s i) := by
  rw [Tape.cash, Tape.shares]
  cases s <;> simp [mult, copy, tape] <;> ring

theorem order_pay (who : p.works q.stage) (i : ℕ) (P : Prices) (w : State) :
    portfolioProfit P payout ((q.post p i (q.observe P i p.side)).toPortfolio P) w (q.date i) =
      q.money.scale p.role *
        ((q.tape P).cash q.stage i p.role - q.liability P p.role w i) := by
  rw [q.cash_eq, post]
  by_cases use : q.boundary i p
  · rw [ite_eq_left (And.intro who use)]
    simp only [DayStrategy.toPortfolio, List.foldr_cons, List.foldr_nil, portfolioProfit_add,
      portfolioProfit_single, portfolioProfit_zero, ExpressibleFeature.eval_neg,
      ExpressibleFeature.eval, q.split_eval, liability, Tape.shares, Relay.gap, Relay.loss]
    ring
  rw [ite_eq_right (fun h => use h.2)]
  have off : (q.tape P).shares q.stage i p.role = 0 := by
    unfold boundary at use
    push Not at use
    obtain ⟨rfl, early, late⟩ := use
    simp [Tape.shares, Tape.part, assign, Person.role, early, late]
  simp [liability, off, DayStrategy.toPortfolio]

/-- Number of active slots before n. -/
noncomputable def count (P : Prices) (n : ℕ) := min (q.last P + 1) (n - q.day)

theorem count_iff : i < q.count P n ↔ i ≤ q.last P ∧ q.date i < n := by
  unfold count date
  omega

theorem count_full (late : q.date (q.last P) < n) : q.count P n = q.last P + 1 := by
  unfold count
  unfold date at late
  omega

end Block

theorem before_next (hi : i ≤ (play many P r).last P) :
    (play many P r).date i < (play many P (r + 1)).day :=
  ((play many P r).endpoint (hi.trans_lt ((play many P r).inside _))).trans_lt
    (separated many P r)

theorem day (who : p.works (play many P r).stage) (w : State)
    (hi : i ≤ (play many P r).last P) :
    let q := play many P r
    dayProfit P payout (run many p P) w (q.date i) =
      q.money.scale p.role * ((q.tape P).cash q.stage i p.role - q.liability P p.role w i) := by
  let q := play many P r
  have onDay : Active many P (q.date i) (r, i) := ⟨hi, rfl⟩
  dsimp only
  rw [dayProfit, run_eq, output_on _ _ onDay]
  exact q.order_pay who i P w

theorem idle (w : State) (off : ¬ ∃ v, Active many P n v) :
    dayProfit P payout (run many p P) w n = 0 := by
  simp [dayProfit, run_eq, output_off _ _ off, DayStrategy.toPortfolio]

theorem missed (no : ¬ p.works (play many P r).stage) (w : State)
    (hi : i ≤ (play many P r).last P) :
    dayProfit P payout (run many p P) w ((play many P r).date i) = 0 := by
  have onDay : Active many P ((play many P r).date i) (r, i) := ⟨hi, rfl⟩
  rw [dayProfit, run_eq, output_on _ _ onDay]
  simp [Block.post, no, DayStrategy.toPortfolio]


theorem contains (onDay : Active many P n (k, i)) (lo : (play many P r).day ≤ n)
    (hi : n < (play many P (r + 1)).day) : k = r := by
  have l := ((play many P k).later i).trans_eq onDay.2
  have u : n < (play many P (k + 1)).day :=
    onDay.2 ▸ before_next many (r := k) onDay.1
  exact le_antisymm (Nat.le_of_lt_succ ((growing many P).lt_iff_lt.mp (l.trans_lt hi)))
    (Nat.le_of_lt_succ ((growing many P).lt_iff_lt.mp (lo.trans_lt u)))

theorem interval (p : Person) (w : State) (hi : n ≤ (play many P (r + 1)).day) :
    let q := play many P r
    ∑ d ∈ Ico q.day n, dayProfit P payout (run many p P) w d =
      if p.works q.stage then q.mark P p.role w (q.count P n) else 0 := by
  let q := play many P r
  have sub : (range (q.count P n)).image q.date ⊆ Ico q.day n := by
    intro d hd
    obtain ⟨i, bound, rfl⟩ := mem_image.mp hd
    exact mem_Ico.mpr ⟨q.later _, (q.count_iff.mp (mem_range.mp bound)).2⟩
  dsimp only
  rw [← sum_subset sub ?_, sum_image q.order.injective.injOn]
  · split
    next yes =>
      rw [Block.mark, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun _ hi => day many yes w (q.count_iff.mp (mem_range.mp hi)).1
    next no =>
      exact sum_eq_zero fun _ hi => missed many no w (q.count_iff.mp (mem_range.mp hi)).1
  intro d hd miss
  obtain ⟨lo, lt⟩ := mem_Ico.mp hd
  apply idle
  rintro ⟨⟨k, i⟩, active⟩
  have eq := contains many active lo (lt.trans_le hi)
  subst k
  exact miss (mem_image.mpr ⟨i, mem_range.mpr
    (q.count_iff.mpr ⟨active.1, active.2.trans_lt lt⟩), active.2⟩)

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
