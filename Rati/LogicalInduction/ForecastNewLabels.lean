/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastRecord

/-!
# Making the first observation of each concept predictable

Consider a fixed schedule of concepts. Replace the bit at each first
occurrence by true. A trader on one concept can gain at most one extra
doubling from this intervention, even with access to the entire history.
Replaying the overwritten history on the original path is efficient.
-/

namespace Rati.LogicalInduction.Forecast.Routing

open BitCost

def dated (l : ℕ → ℕ) : Router := fun w => l w.length

def visits (l : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, if l j = l n then 1 else 0

def fresh (l : ℕ → ℕ) (n : ℕ) : Bool := decide (visits l n = 0)

def overwrite (l : ℕ → ℕ) (x : Path) : Path := fun n => if fresh l n then true else x n

def replay (l : ℕ → ℕ) (w : Word) : Word := past (overwrite l (read w)) w.length

def pull (l : ℕ → ℕ) (i : ℕ) (f : Rule) : Rule := fun w =>
  if fresh l w.length then coin w else focus (dated l) i f (replay l w)

variable {l : ℕ → ℕ} {x : Path} {i : ℕ} {f : Rule}

theorem first_iff (l : ℕ → ℕ) (n : ℕ) :
    fresh l n = true ↔ ∀ j < n, l j ≠ l n := by
  unfold fresh visits
  rw [decide_eq_true_eq, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => by split <;> norm_num)]
  simp

theorem fast_visits (h : Fast (dated l)) : Fast (fun w : Word => visits l w.length) := by
  have a : Fast (fun z : Word × ℕ =>
      if dated l (z.1.take z.2) = dated l z.1 then (1 : ℚ) else 0) :=
    Fast.ite (P := fun z : Word × ℕ => dated l (z.1.take z.2) = dated l z.1)
      ((h.comp (Fast.fst.take Fast.snd)).eqNat (h.comp Fast.fst)) (Fast.const 1) (Fast.const 0)
  refine (Fast.id.range.map a).sum.congr fun w => ?_
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [dated, List.length_take, min_eq_left (Finset.mem_range.mp hj).le]

theorem fast_fresh (h : Fast (dated l)) : Fast (fun w : Word => fresh l w.length) := by
  refine ((fast_visits h).le (Fast.const 0)).congr fun w => ?_
  have hn : 0 ≤ visits l w.length := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  simp only [fresh, decide_eq_decide]
  exact ⟨fun e => le_antisymm e hn, fun e => e.le⟩

theorem fast_replay (h : Fast (dated l)) : Fast (replay l) := by
  have a := (fast_fresh h).comp (Fast.fst.take Fast.snd)
  refine (Fast.id.range.map (a.choose (Fast.const true) fast_read)).congr fun w => ?_
  refine List.map_congr_left fun j hj => ?_
  simp [overwrite, List.length_take, min_eq_left (List.mem_range.mp hj).le]

theorem fast_pull (h : Fast (dated l)) (i : ℕ) (hf : Fast f) : Fast (pull l i f) :=
  (fast_fresh h).choose fast_coin ((fast_focus h i hf).comp (fast_replay h))

theorem proper_pull (l : ℕ → ℕ) (i : ℕ) (hf : Proper f) : Proper (pull l i f) := by
  intro w
  by_cases h : fresh l w.length
  · norm_num [pull, h, coin]
  · simpa [pull, h] using proper_focus (dated l) i hf (replay l w)

theorem replay_past (l : ℕ → ℕ) (x : Path) (n : ℕ) :
    replay l (past x n) = past (overwrite l x) n := by
  rw [replay, past_length]
  refine List.map_congr_left fun j hj => ?_
  simp [overwrite, read_past x (List.mem_range.mp hj)]

theorem pull_past (l : ℕ → ℕ) (x : Path) (i : ℕ) (f : Rule) (n : ℕ) :
    pull l i f (past x n) =
      if fresh l n then 1 / 2 else focus (dated l) i f (past (overwrite l x) n) := by
  simp [pull, coin, replay_past]

theorem before_first (l : ℕ → ℕ) (x : Path) (i : ℕ) (f : Rule) {n : ℕ}
    (h : ∀ j < n, l j ≠ i) :
    capital coin (focus (dated l) i f) (past (overwrite l x) n) = 1 ∧
      capital coin (pull l i f) (past x n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have e : dated l (past (overwrite l x) n) ≠ i := by
      simpa [dated] using h n n.lt_succ_self
    have q : pull l i f (past x n) = coin (past x n) := by
      simp [pull_past, focus, e, coin]
    rw [past_succ, idle e, a, past_succ, capital_snoc, b, q,
      div_self (mass_pos coin_interior _ _).ne', mul_one]
    exact ⟨rfl, rfl⟩

theorem one_extra_double (l : ℕ → ℕ) (x : Path) (i : ℕ) (hf : Proper f) (n : ℕ) :
    capital coin (focus (dated l) i f) (past (overwrite l x) n) ≤
      2 * capital coin (pull l i f) (past x n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [past_succ, past_succ, capital_snoc, capital_snoc, pull_past]
    by_cases h : fresh l n
    · rw [ite_eq_left h, show overwrite l x n = true by simp [overwrite, h],
        show (1:ℚ) / 2 = coin (past x n) by rfl,
        div_self (mass_pos coin_interior _ _).ne', mul_one]
      by_cases e : l n = i
      · have p := (first_iff l n).mp h
        rw [e] at p
        obtain ⟨a, b⟩ := before_first l x i f p
        rw [a, b]
        norm_num [mass, coin]
        linarith [(proper_focus (dated l) i hf (past (overwrite l x) n)).2]
      · have eq : dated l (past (overwrite l x) n) ≠ i := by simpa [dated]
        rw [show focus (dated l) i f (past (overwrite l x) n) =
            coin (past (overwrite l x) n) by simp [focus, eq],
          div_self (mass_pos coin_interior _ _).ne', mul_one]
        exact ih
    · rw [ite_eq_right h, show overwrite l x n = x n by simp [overwrite, h], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (div_nonneg
        (mass_nonneg (proper_focus (dated l) i hf) _ _) (mass_pos coin_interior _ _).le)

theorem overwrite_shared (hl : Fast (dated l)) (hx : Safe x) (i : ℕ) :
    Shared (dated l) i (overwrite l x) := by
  intro f hf good wins
  apply safe_iff_prediction.mp hx _ (fast_pull hl i hf) (proper_pull l i good)
  intro M
  obtain ⟨n, hn⟩ := wins (2 * M)
  exact ⟨n, lt_of_mul_lt_mul_left (hn.trans_le (one_extra_double l x i good n)) (by norm_num)⟩

end Rati.LogicalInduction.Forecast.Routing
