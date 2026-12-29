/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderReserve

/-!
# Composing successive trading games

Each block trades at half size using only discounts observed within
that block. The all-true settlement retains at least half a unit.
The remaining half pays for the block premiums, whose unscaled total
is bounded by one. Both possible settlements in each round dominate
half of the corresponding settlement in the local game.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open Finset
open scoped Groups.Program

private def block (D : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => D k ≤ n) n

/-- Restart at each deadline. The newest quotes come first. -/
def series (D : ℕ → ℕ) (g : ℕ → Rule) : Rule := fun s d =>
  let k := block D s.length
  (1 / 2 : ℚ) * g k (s.take (s.length - D k)) d

variable {D : ℕ → ℕ} {g : ℕ → Rule} {cost target : ℕ → ℚ}

open Primrec in
private theorem input_prim (hd : Primrec D) :
    Primrec (fun x : List ℚ × ℚ =>
      let k := block D x.1.length
      (k, x.1.take (x.1.length - D k), x.2)) := by
  have test : PrimrecRel (fun n i => D i ≤ n) := nat_le.comp (hd.comp snd) fst
  have locate : Primrec (block D) := nat_findGreatest Primrec.id test
  have length : Primrec fun x : List ℚ × ℚ => x.1.length := list_length.comp fst
  have index := locate.comp length
  have history := list_take.comp (nat_sub.comp length (hd.comp index)) fst
  exact index.pair (history.pair snd)

theorem series_prim (hd : Primrec D)
    (hg : Primrec (fun x : ℕ × List ℚ × ℚ => g x.1 x.2.1 x.2.2)) :
    Primrec₂ (series D g) :=
  Groups.Program.mul_prim.comp (Primrec.const (1 / 2)) (hg.comp (input_prim hd))

theorem series_comp (hd : Primrec D)
    (hg : Computable (fun x : ℕ × List ℚ × ℚ => g x.1 x.2.1 x.2.2)) :
    Computable₂ (series D g) := by
  have act := hg.comp (input_prim hd).to_comp
  exact (Groups.Program.mul_prim.to_comp.comp (Computable.const (1 / 2)) act).to₂

private theorem cut {s : List ℚ} (valid : Valid s) {n : ℕ} (start : n ≤ s.length) :
    ∃ u v : List ℚ, Valid u ∧ Valid v ∧ v.length = n ∧ u.length = s.length - n ∧
      u ++ v = s := by
  let i := s.length - n
  refine ⟨s.take i, s.drop i, fun d h => valid d (List.mem_of_mem_take h),
    fun d h => valid d (List.mem_of_mem_drop h), ?_, List.length_take_of_le (Nat.sub_le _ _),
    List.take_append_drop ..⟩
  rw [List.length_drop, Nat.sub_sub_self start]

variable {k : ℕ} {u v : List ℚ}

private theorem trade (inc : StrictMono D) (start : v.length = D k)
    (time : u.length < D (k + 1) - D k) (d : ℚ) :
    series D g (u ++ v) d = (1 / 2 : ℚ) * g k u d := by
  have index : block D (u ++ v).length = k := by
    rw [List.length_append, start]
    refine Nat.findGreatest_eq_iff.mpr
      ⟨(inc.id_le k).trans (Nat.le_add_left ..), fun _ => Nat.le_add_left .., ?_⟩
    intro i more _ before
    have le := inc.monotone (show k + 1 ≤ i from more)
    omega
  simp only [series, index, show (u ++ v).length - D k = u.length by
    rw [List.length_append, start, Nat.add_sub_cancel], List.take_left]

private theorem capital_block (inc : StrictMono D) (start : v.length = D k)
    (time : u.length ≤ D (k + 1) - D k) (b : ℚ) :
    2 * capital 1 (series D g) (u ++ v) =
      2 * capital 1 (series D g) v - b + capital b (g k) u := by
  induction u with
  | nil => simp [capital]
  | cons d u ih =>
    have next := trade (g := g) inc start (show u.length < D (k + 1) - D k from time) d
    rw [List.cons_append, capital, capital, next]
    linarith only [ih (Nat.le_of_succ_le time)]

private theorem branch_block (inc : StrictMono D) (start : v.length = D k)
    (time : u.length < D (k + 1) - D k) (b d : ℚ) :
    2 * branch 1 (series D g) (u ++ v) d =
      2 * capital 1 (series D g) v - b + branch b (g k) u d := by
  have eq := capital_block (g := g) inc start
    (show (d :: u).length ≤ D (k + 1) - D k from time) b
  rw [List.cons_append] at eq
  rw [branch, branch, trade inc start time]
  linarith only [eq]

private theorem transfer (inc : StrictMono D) (start : v.length = D k)
    (time : u.length ≤ D (k + 1) - D k) {b H : ℚ}
    (funds : b ≤ 2 * capital 1 (series D g) v)
    (low : Below 1 (series D g) (H / 2) (u ++ v)) : Below b (g k) H u := by
  induction u with
  | nil =>
    have small : capital 1 (series D g) v < H / 2 := by
      cases v with
      | nil => exact low
      | cons _ _ => exact low.2.1
    rw [Below]
    linarith only [funds, small]
  | cons d u ih =>
    rw [List.cons_append, Below] at low
    rw [Below]
    refine ⟨ih (Nat.le_of_succ_le time) low.1, ?_, ?_⟩
    · have eq := capital_block (g := g) inc start time b
      rw [List.cons_append] at eq
      linarith only [eq, funds, low.2.1]
    have eq := branch_block (g := g) inc start
      (show u.length < D (k + 1) - D k from time) b d
    linarith only [eq, funds, low.2.2]

/-- At a new block all previous premiums may have been spent, but the
amount set aside for this block is still available. -/
private theorem available (inc : StrictMono D) (zero : D 0 = 0)
    (retain : ∀ k s, Valid s → 1 ≤ capital (1 + cost k) (g k) s)
    (budget : ∀ m, ∑ k ∈ range m, cost k ≤ 1)
    (valid : Valid v) (start : v.length = D k) :
    1 + cost k ≤ 2 * capital 1 (series D g) v := by
  have remain : 2 - ∑ i ∈ range k, cost i ≤ 2 * capital 1 (series D g) v := by
    induction k generalizing v with
    | zero =>
      have empty : v = [] := List.length_eq_zero_iff.mp (start.trans zero)
      simp [empty, capital]
    | succ k ih =>
      have le : D k ≤ v.length := (inc (Nat.lt_succ_self k)).le.trans_eq start.symm
      obtain ⟨u, p, hu, hp, first, time, rfl⟩ := cut valid le
      rw [start] at time
      have eq := capital_block (g := g) inc first time.le (1 + cost k)
      rw [sum_range_succ]
      linarith only [eq, ih hp first, retain k u hu]
  have room := budget (k + 1)
  rw [sum_range_succ] at room
  linarith only [remain, room]

private theorem active (inc : StrictMono D) (zero : D 0 = 0) (n : ℕ) :
    D (block D n) ≤ n ∧ n < D (block D n + 1) := by
  refine ⟨Nat.findGreatest_spec (P := fun i => D i ≤ n) (Nat.zero_le n) (zero.le.trans
    (Nat.zero_le _)), ?_⟩
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P := fun i => D i ≤ n)
    (Nat.lt_succ_self (block D n)) ((inc.id_le _).trans bad) bad

/-- Disjoint time windows reuse a single reserve. Each premium buys a
fresh local game. Half-size positions force half the local target at
the corresponding global deadline, on every valid history. -/
theorem series_spec (inc : StrictMono D) (zero : D 0 = 0)
    (safe : ∀ k, Solvent (1 + cost k) (g k))
    (retain : ∀ k s, Valid s → 1 ≤ capital (1 + cost k) (g k) s)
    (hit : ∀ k, Forces (1 + cost k) (g k) (target k) (D (k + 1) - D k))
    (budget : ∀ m, ∑ k ∈ range m, cost k ≤ 1) :
    Solvent 1 (series D g) ∧ ∀ k, Forces 1 (series D g) (target k / 2) (D (k + 1)) := by
  constructor
  · refine ⟨zero_le_one, fun s valid d nn unit => ?_⟩
    obtain ⟨k, le, lt⟩ : ∃ k, D k ≤ s.length ∧ s.length < D (k + 1) :=
      ⟨_, active inc zero s.length⟩
    obtain ⟨u, v, hu, hv, start, time, rfl⟩ := cut valid le
    have room : u.length < D (k + 1) - D k := by omega
    have funds := available inc zero retain budget hv start
    have localSafe := (safe k).2 u hu d nn unit
    have eq := capital_block (g := g) inc start
      (show (d :: u).length ≤ D (k + 1) - D k from room) (1 + cost k)
    rw [List.cons_append] at eq
    exact ⟨by linarith only [funds, localSafe.1, eq], by
      linarith only [funds, localSafe.2, branch_block (g := g) inc start room (1 + cost k) d]⟩
  intro k s valid length low
  have le : D k ≤ s.length := (inc (Nat.lt_succ_self k)).le.trans_eq length.symm
  obtain ⟨u, v, hu, hv, start, time, rfl⟩ := cut valid le
  rw [length] at time
  exact hit k u hu time (transfer inc start time.le (available inc zero retain budget hv start) low)

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
