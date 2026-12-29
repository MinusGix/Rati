/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonalAccount

/-!
# Replaying a joint quote

The account dates and the inherited debit depend only on earlier
prices. Varying the other group's price then gives a single Lipschitz
constant for the finite sum of active responses.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos scale_le)

variable {i n : ℕ} {a b d : ℚ}
variable {P Q : Prices} {T : Trader Claim ℚ}

variable (s : Bool) (m : Team i)

private theorem history {k : ℕ} (past : ∀ j < n, P j = Q j) :
    ∑ j ∈ range n, trader s m P k j = ∑ j ∈ range n, trader s m Q k j := by
  let D := Calendar.Menu.desk s (restart m k)
  exact sum_congr rfl fun _ hj => D.causal fun _ le => past _ (le.trans_lt (mem_range.mp hj))

private theorem same_snapshot (k : ℕ) (same : ∀ j ≤ n, P j = Q j) :
    snapshot i P (trader s m P k) n = snapshot i Q (trader s m Q k) n := by
  let D := Calendar.Menu.desk s (restart m k)
  have first : start P (trader s m P k) n = start Q (trader s m Q k) n :=
    D.balances (fun j lt => same j lt.le)
  have last : start P (trader s m P k) (n + 1) = start Q (trader s m Q k) (n + 1) :=
    D.balances (fun j lt => same j (Nat.le_of_lt_succ lt))
  simp only [snapshot, first, last, Horizon.carry, Horizon.exposure, holdings,
    history s m (n := n) (fun _ lt => same _ lt.le),
    history s m (n := n + 1) (fun _ lt => same _ (Nat.le_of_lt_succ lt))]

theorem since_agree (past : ∀ j < n, P j = Q j) : since s m P n = since s m Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same : ∀ j ≤ n, P j = Q j := fun j le => past j (Nat.lt_succ_of_le le)
    have eq : gap P n = gap Q n := by rw [gap, gap, same _ le_rfl]
    simp only [since, ih (fun j lt => same j lt.le), same_snapshot s m _ same, eq]

variable (l r : Family)

theorem column_agree (same : ∀ j ≤ n, P j = Q j) : column s l P n = column s l Q n := by
  funext i
  rw [column, column, account, account, since_agree s (l i) (fun _ lt => same _ lt.le),
    same_snapshot s (l i) _ same]

theorem debit_agree (past : ∀ j < n, P j = Q j) :
    debit (column s l P n) n = debit (column s l Q n) n := by
  refine sum_congr rfl fun i _ => ?_
  simp only [column, account, Ticket.debit, snapshot, Horizon.carry,
    since_agree s (l i) past, history s (l i) past]

theorem sum_vertical {f : ℕ → ℚ → ℚ → ℚ} (n : ℕ) (vert : ∀ i, Vertical (f i)) :
    Vertical (fun a b => ∑ i ∈ range n, f i a b) := by
  unfold Vertical at vert
  choose K pos bound using vert
  refine ⟨∑ i ∈ range n, K i, sum_nonneg (fun i _ => pos i), fun a ha b hb c hc => ?_⟩
  rw [← sum_sub_distrib, sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => bound i a ha b hb c hc)

noncomputable def trial (s : Bool) (l : Family) (P : Prices) (n : ℕ) (a b : ℚ) :=
  column s l (spliceMarket P n (row n a b)) n

theorem continuous (prices : UnitPrices P) (n : ℕ) :
    Vertical (fun a b =>
      reaction (trial s l P n (if s then b else a) (if s then a else b)) n (a + b)) := by
  let t (i) := since s (l i) P n
  let f (i : ℕ) (a b : ℚ) :=
    weight i * fade i (a + b) * Horizon.exposure i
      ((Calendar.Menu.desk s (restart (l i) (t i))).trade
        (spliceMarket P n (if s then row n b a else row n a b))) n
  have v := sum_vertical (f := f) (n + 1) (fun i => vertical s (restart (l i) (t i)) prices n)
  convert v using 1
  funext a b
  refine sum_congr rfl fun i _ => ?_
  have change (V) : since s (l i) (spliceMarket P n V) n = t i :=
    since_agree s (l i) (fun _ lt => spliceMarket_eq_of_lt _ _ _ lt)
  cases s <;> simp only [Ticket.reaction, trial, column, account, change, snapshot, trader, f,
    Bool.false_eq_true, ite_false, ite_true]

theorem valid_trial (prices : UnitPrices P) (cap : debit (column s l P n) n ≤ 4096)
    (ha : Box a) (hb : Box b) : Valid (trial s l P n a b) n a b := by
  let Q := spliceMarket P n (row n a b)
  have past : ∀ i < n, Q i = P i := fun _ lt => spliceMarket_eq_of_lt _ _ _ lt
  have unit : UnitPrices Q := by
    intro i
    by_cases eq : i = n
    · subst i
      rw [show Q n = _ from spliceMarket_self P n (row n a b)]
      exact row_unit n ha hb
    simp only [Q, spliceMarket, ite_eq_right eq]
    exact prices i
  refine ⟨fun i hi => ?_, (debit_agree s l past).trans_le cap⟩
  let D := Calendar.Menu.desk s (restart (l i) (since s (l i) Q n))
  exact valid_snapshot (D.listed Q) (D.funded Q unit) hi ha hb (spliceMarket_self ..)
    (open_low s (l i) Q n)

theorem quote (prices : UnitPrices P) (left : debit (column false l P n) n ≤ 4096)
    (right : debit (column true r P n) n ≤ 4096) :
    ∃ a b, Cleared (trial false l P n a b) (trial true r P n a b) n a b := by
  have rev := continuous true r prices n
  exact clear _ _ _
    (fun _ ha _ hb => ⟨valid_trial _ _ prices left ha hb, valid_trial _ _ prices right ha hb⟩)
    (continuous false l prices n) (by simpa only [add_comm, ite_true] using rev)

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
