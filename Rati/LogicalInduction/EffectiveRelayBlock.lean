/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayThreshold

/-!
# Ending a block of advance trades

The first full current sale ends the block and advances the stage.
A purchase ends it without advancing, unless there was also a full
current sale. Otherwise the first account keeps selling small amounts
on later claims, all still open together at the end of the block.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

/-- The gap and the chosen number of shares in each account at a slot.
The account indexed by false trades ahead. -/
structure Record where
  quantity : Bool → ℚ
  discount : Bool → ℚ

def Record.cash (p : Record) (s : Bool) := p.quantity s * p.discount s

abbrev Tape := ℕ → Record

namespace Tape

variable {k i : ℕ} {u v : Tape}

def Valid (u : Tape) (k : ℕ) : Prop :=
  ∀ i < length k, Step k (level k i) ((u i).discount false) ((u i).discount true)
    ((u i).quantity false) ((u i).quantity true)

/-- Continue only if the current order lies between extremes and the
advance order is not a full purchase. -/
def More (u : Tape) (k i : ℕ) : Prop :=
  (u i).quantity true ≠ -stake k ∧ (u i).quantity true ≠ 1 ∧ (u i).quantity false ≠ 1

def End (u : Tape) (k i : ℕ) : Prop := length k ≤ i + 1 ∨ ¬ u.More k i

theorem terminal (u : Tape) (k : ℕ) : ∃ i, u.End k i :=
  ⟨length k - 1, .inl (by omega)⟩

open Classical in
noncomputable def stop (u : Tape) (k : ℕ) : ℕ :=
  Nat.find (terminal u k)

theorem ends (u : Tape) (k : ℕ) : u.End k (u.stop k) := by
  classical
  exact Nat.find_spec (terminal u k)

theorem before (lt : i < u.stop k) : i + 1 < length k ∧ u.More k i := by
  classical
  have early : ¬ u.End k i := Nat.find_min (terminal u k) lt
  exact ⟨lt_of_not_ge fun h => early (.inl h), Classical.byContradiction fun h => early (.inr h)⟩

theorem inside (u : Tape) (k : ℕ) : u.stop k < length k := by
  by_contra! h
  have := length_pos k
  have := (before (u := u) (k := k) (i := length k - 1) (by omega)).1
  omega

theorem active (u : Tape) (k i : ℕ) :
    i ≤ u.stop k ↔ i < length k ∧ ∀ j < i, u.More k j := by
  constructor
  · exact fun le => ⟨le.trans_lt (u.inside k), fun _ lt => (before (lt.trans_le le)).2⟩
  rintro ⟨hit, prev⟩
  by_contra! lt
  exact (u.ends k).elim (fun h => by omega) (fun h => h (prev _ lt))

theorem active_congr (same : ∀ j < i, u j = v j) : i ≤ u.stop k ↔ i ≤ v.stop k := by
  simp only [active, More]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun lt => by rw [same j lt]

theorem stop_congr (same : ∀ j < length k, u j = v j) : u.stop k = v.stop k := by
  apply le_antisymm
  · exact (active_congr (k := k)
      (fun i ih => same i (ih.trans (u.inside k)))).mp le_rfl
  exact (active_congr (k := k)
    (fun i ih => same i (ih.trans (v.inside k)))).mpr le_rfl

/-- Stages advance on a full current sale or a complete run of small sales. -/
def Advance (u : Tape) (k : ℕ) : Prop :=
  (u (u.stop k)).quantity true = -stake k ∨ u.More k (u.stop k)

noncomputable def net (u : Tape) (k : ℕ) (s : Bool) : ℚ :=
  ∑ i ∈ range (u.stop k + 1), (u i).cash s

theorem close_congr (same : ∀ j < length k, u j = v j) :
    (u.Advance k ↔ v.Advance k) ∧ u.net k = v.net k := by
  have eq := stop_congr same
  constructor
  · unfold Advance More
    rw [same _ (u.inside k), eq]
  funext s
  rw [net, net, eq]
  exact sum_congr rfl fun i hi => by
    rw [same i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt (v.inside k))]

theorem Valid.sale (ok : u.Valid k) (lt : i < length k) (next : u.More k i) :
    (u i).quantity false = -lot k :=
  (((ok i lt).fork.resolve_left next.1).resolve_left next.2.1).resolve_left next.2.2

theorem Valid.large (ok : u.Valid k) (up : u.Advance k) :
    (u (u.stop k)).quantity true = -stake k ∨
      (∑ i ∈ range (u.stop k + 1), (u i).quantity false) = -stake k := by
  refine up.imp_right fun more => ?_
  have size := (u.ends k).resolve_right (not_not.mpr more)
  have eq : u.stop k + 1 = length k := le_antisymm (u.inside k) size
  calc
    _ = ∑ _i ∈ range (u.stop k + 1), -lot k := by
      apply sum_congr rfl
      intro i hi
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      exact ok.sale (le.trans_lt (u.inside k)) (le.eq_or_lt.elim
        (fun e => e.symm ▸ more) (fun lt => (before lt).2))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, eq, mul_neg, full_lot]

theorem Valid.cost (ok : u.Valid k) (lt : i < length k) (s : Bool) :
    -(2 * stake k * level k i) ≤ (u i).cash s := by
  cases s
  · unfold Record.cash
    linarith only [(ok i lt).costLeft, level_pos k i,
      mul_le_mul_of_nonneg_right (one_le_stake k) (level_pos k i).le]
  exact (ok i lt).costRight

theorem Valid.loss (ok : u.Valid k) (s : Bool) (A : Finset ℕ)
    (subset : A ⊆ range (u.stop k + 1)) :
    -fee k ≤ ∑ i ∈ A, (u i).cash s := by
  have bound : ∑ i ∈ A, 2 * stake k * level k i ≤ fee k :=
    (sum_le_sum_of_subset_of_nonneg subset
      (fun j _ _ => mul_nonneg (mul_nonneg (by norm_num) (stake_pos k).le)
        (level_pos k j).le)).trans (total_cost (u.inside k))
  refine (neg_le_neg bound).trans ?_
  rw [← sum_neg_distrib]
  exact sum_le_sum fun i hi => ok.cost ((Nat.le_of_lt_succ
    (mem_range.mp (subset hi))).trans_lt (u.inside k)) s

theorem Valid.reserve (ok : u.Valid k) (s : Bool) : -fee k ≤ u.net k s :=
  ok.loss _ _ Subset.rfl

theorem Valid.last (ok : u.Valid k) (s : Bool) :
    (u (u.stop k)).cash s - level k (u.stop k) / 16 ≤ u.net k s := by
  rw [net, sum_range_succ, sub_eq_add_neg, add_comm]
  apply add_le_add_left
  refine (neg_le_neg (prior_cost (u.inside k))).trans ?_
  rw [← sum_neg_distrib]
  exact sum_le_sum fun i hi => ok.cost ((mem_range.mp hi).trans (u.inside k)) s

end Tape
end Rati.LogicalInduction.Universal.Effective.Corner.Relay
