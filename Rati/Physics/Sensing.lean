/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Experiment
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Paying for adaptive observations

A message leaves a set of possible contexts. We lower bound the prices actually
paid on one common context, both for separate queries and for full recovery.
-/

@[expose] public section

namespace Rati.Physics.Experiment

variable {I E A : Type} (X : Experiment I E Bool) (price : I → ℕ)

/-- Each visit to a sensor is charged, including repeated visits. -/
def spent (e : E) : Test I Bool A → ℕ
  | .done _ => 0
  | .ask i next => price i + spent e (next (X.run i e))

/-- The path on x must pay for a sensor separating x and y. -/
theorem different_cost {x y : E} (t : Test I Bool A)
    (h : X.conduct x t ≠ X.conduct y t) :
    ∃ i, X.run i x ≠ X.run i y ∧ price i ≤ X.spent price x t := by
  induction t with
  | done => exact False.elim (h rfl)
  | ask i next ih =>
    rw [spent]
    by_cases he : X.run i x = X.run i y
    · rw [conduct, conduct, ← he] at h
      obtain ⟨j, hj, hc⟩ := ih _ h
      exact ⟨j, hj, hc.trans (Nat.le_add_left _ _)⟩
    · exact ⟨i, he, Nat.le_add_right _ _⟩

def Varies (S : Finset E) (i : I) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, X.run i x ≠ X.run i y

/-- A Boolean reading always has a branch retaining at least half the contexts. -/
theorem majority (j : I) (F : Finset E) :
    ∃ B : Finset E, B ⊆ F ∧ F.card ≤ B.card * 2 ∧ ∃ a, ∀ x ∈ B, X.run j x = a := by
  let p := fun x => X.run j x = true
  have h := Finset.card_filter_add_card_filter_not (s := F) p
  by_cases big : F.card ≤ (F.filter p).card * 2
  · exact ⟨_, Finset.filter_subset p F, big, true, fun _ hx => (Finset.mem_filter.mp hx).2⟩
  · refine ⟨_, Finset.filter_subset (fun x => ¬ p x) F, by omega, false, fun x hx => ?_⟩
    exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2

private theorem split_sensor {S : Finset E} {k : ℕ} (large : 2 ^ (k + 1) ≤ S.card) (i : I) :
    ∃ B : Finset E, B ⊆ S ∧ 2 ^ k ≤ B.card ∧ ∃ b, ∀ x ∈ B, X.run i x = b := by
  obtain ⟨B, sub, big, fixed⟩ := X.majority i S
  rw [pow_succ] at large
  exact ⟨B, sub, by omega, fixed⟩

private theorem insert_varies [DecidableEq I] {S B : Finset E} {D : Finset I} {i : I} {b : Bool}
    (sub : B ⊆ S) (hi : X.Varies S i) (fixed : ∀ x ∈ B, X.run i x = b)
    (hd : ∀ j ∈ D, X.Varies B j) :
    i ∉ D ∧ ∀ j ∈ insert i D, X.Varies S j := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, ne⟩ := hd i h
    exact ne ((fixed x hx).trans (fixed y hy).symm)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hi
    obtain ⟨x, hx, y, hy, ne⟩ := hd j h
    exact ⟨x, sub hx, y, sub hy, ne⟩

private theorem two_le_pow (k : ℕ) : 1 < 2 ^ (k + 1) :=
  Nat.one_lt_two_pow (Nat.succ_ne_zero k)

/-- When the query comes first, one context forces at least k different queries
to cost at least their own sensor prices. A decoder may use any other sensors.
At each step fix a cheapest varying bit to its more common value. -/
theorem query_witness [Finite I] (inj : Function.Injective X.response)
    {S : Finset E} {k : ℕ} (large : 2 ^ k ≤ S.card) (read : I → Test I Bool Bool)
    (ok : ∀ x ∈ S, ∀ i, X.conduct x (read i) = X.run i x) :
    ∃ x ∈ S, ∃ D : Finset I, D.card = k ∧ (∀ i ∈ D, X.Varies S i) ∧
      ∀ i ∈ D, price i ≤ X.spent price x (read i) := by
  classical
  let := Fintype.ofFinite I
  induction k generalizing S with
  | zero =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) large)
    exact ⟨x, hx, ∅, by simp⟩
  | succ k ih =>
    have nonempty : (Finset.univ.filter (X.Varies S)).Nonempty := by
      obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp ((two_le_pow k).trans_le large)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (mt (@inj a b) ne)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, b, hb, hj⟩⟩
    obtain ⟨i, hi, cheapest⟩ := Finset.exists_min_image _ price nonempty
    obtain ⟨B, sub, big, b, fixed⟩ := X.split_sensor large i
    obtain ⟨x, hx, D, card, varies, cost⟩ := ih big (fun y hy => ok y (sub hy))
    have vi := (Finset.mem_filter.mp hi).2
    obtain ⟨fresh, all⟩ := X.insert_varies sub vi fixed varies
    refine ⟨x, sub hx, insert i D, by rw [Finset.card_insert_of_notMem fresh, card], all, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · obtain ⟨y, hy, ne⟩ : ∃ y ∈ S, X.run j x ≠ X.run j y := by
        by_contra! same
        obtain ⟨a, ha, c, hc, ne⟩ := vi
        exact ne ((same a ha).symm.trans (same c hc))
      obtain ⟨l, hl, paid⟩ := X.different_cost price (x := x) (y := y) (read j)
        (by rw [ok x (sub hx), ok y hy]; exact ne)
      apply le_trans _ paid
      exact cheapest l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, sub hx, y, hy, hl⟩)
    · exact cost j h

/-- If sensing must finish before the query, recovering the whole context
forces payment for at least k distinct sensors on one path. -/
theorem recovery_witness {S : Finset E} {k : ℕ} (large : 2 ^ k ≤ S.card)
    (t : Test I Bool E) (ok : ∀ x ∈ S, X.conduct x t = x) :
    ∃ x ∈ S, ∃ D : Finset I, D.card = k ∧ (∀ i ∈ D, X.Varies S i) ∧
      ∑ i ∈ D, price i ≤ X.spent price x t := by
  classical
  induction t generalizing S k with
  | done a =>
    cases k with
    | zero =>
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) large)
      exact ⟨x, hx, ∅, by simp⟩
    | succ k =>
      obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp ((two_le_pow k).trans_le large)
      exact False.elim (ne ((ok x hx).symm.trans (ok y hy)))
  | ask i next ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (by decide)) large)
    cases k with
    | zero => exact ⟨a, ha, ∅, by simp⟩
    | succ k =>
      by_cases vi : X.Varies S i
      · obtain ⟨B, sub, big, b, fixed⟩ := X.split_sensor large i
        obtain ⟨x, hx, D, card, varies, paid⟩ := ih b big (fun y hy => by
          rw [← fixed y hy]; exact ok y (sub hy))
        obtain ⟨fresh, all⟩ := X.insert_varies sub vi fixed varies
        refine ⟨x, sub hx, insert i D, by rw [Finset.card_insert_of_notMem fresh, card], all, ?_⟩
        rw [Finset.sum_insert fresh, spent, fixed x hx]
        exact Nat.add_le_add_left paid _
      · have fixed (y) (hy : y ∈ S) : X.run i y = X.run i a :=
          of_not_not fun h => vi ⟨y, hy, a, ha, h⟩
        obtain ⟨x, hx, D, card, varies, paid⟩ := ih (X.run i a) large (fun y hy => by
          rw [← fixed y hy]; exact ok y hy)
        refine ⟨x, hx, D, card, varies, ?_⟩
        rw [spent, fixed x hx]
        exact paid.trans (Nat.le_add_left _ _)

/-- A capacity bound gives a common message on a large set of contexts. -/
theorem large_message [Fintype E] {M : Type} [Fintype M] [Nonempty M]
    (store : E → M) {n : ℕ} (cap : Fintype.card M * n ≤ Fintype.card E) :
    ∃ m, ∃ B : Finset E, n ≤ B.card ∧ ∀ e ∈ B, store e = m := by
  classical
  obtain ⟨m, hm⟩ := Fintype.exists_le_card_fiber_of_mul_le_card store cap
  exact ⟨m, _, hm, fun e he => (Finset.mem_filter.mp he).2⟩

/-- Several lower bounds on the same path can be added if their combined
charge at each sensor fits within its price. -/
theorem spent_sum_le {J : Type} (D : Finset J) (fee : J → I → ℕ)
    (fits : ∀ i, (∑ j ∈ D, fee j i) ≤ price i) (e : E) (t : Test I Bool A) :
    ∑ j ∈ D, X.spent (fee j) e t ≤ X.spent price e t := by
  induction t with
  | done => simp [spent]
  | ask i next ih =>
    simp only [spent, Finset.sum_add_distrib]
    exact Nat.add_le_add (fits i) (ih _)

section Scan

variable [LinearOrder I]

def scanList (finish : Finset I → A) : List I → Finset I → Test I Bool A
  | [], acc => .done (finish acc)
  | i :: rest, acc => .ask i fun b => scanList finish rest (if b then insert i acc else acc)

/-- Inspect each selected wire once, then use the set of positive replies. -/
def scan (D : Finset I) (finish : Finset I → A) : Test I Bool A :=
  scanList finish (D.sort (· ≤ ·)) ∅

theorem conduct_scan (e : E) (D : Finset I) (finish : Finset I → A) :
    X.conduct e (scan D finish) = finish (D.filter fun i => X.run i e = true) := by
  have aux (l : List I) (acc : Finset I) :
      X.conduct e (scanList finish l acc) =
        finish (acc ∪ l.toFinset.filter fun i => X.run i e = true) := by
    induction l generalizing acc with
    | nil => simp [scanList, conduct]
    | cons i l ih =>
      rw [scanList, conduct, ih]
      congr 1
      ext j
      by_cases hj : j = i
      · subst j
        cases he : X.run i e <;> simp [he]
      · split <;> simp [hj]
  simp [scan, aux]

theorem spent_scan (e : E) (D : Finset I) (finish : Finset I → A) :
    X.spent price e (scan D finish) = ∑ i ∈ D, price i := by
  have aux (l : List I) (acc : Finset I) :
      X.spent price e (scanList finish l acc) = (l.map price).sum := by
    induction l generalizing acc with
    | nil => rfl
    | cons i l ih => simp [scanList, spent, ih]
  rw [scan, aux, ← List.sum_toFinset price (Finset.sort_nodup _ _), Finset.sort_toFinset]

end Scan

end Rati.Physics.Experiment
