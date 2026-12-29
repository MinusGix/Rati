/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.RepeatedQueries

/-! # A finite prefix vote for each occurrence of a query block

Count ones in the entire observed prefix. For a row with an eventual
answer, the votes at the ends of its blocks eventually return that
answer under arbitrary errors with upper rate below one half.
-/

@[expose] public section
namespace Rati.Learning.BinaryReports
open Set Filter DominantBlocks
open scoped Topology

variable {ι : Type*} {A : ι → ℕ → Bool} {X Y Z : ℕ → Bool} {z : ℕ → ι}
  {i : ι} {a n : ℕ} {p : ℝ} {b : Bool}

def ones (Z : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ones Z n + if Z n then 1 else 0

def majority (Z : ℕ → Bool) (n : ℕ) := decide (n < 2 * ones Z n)

theorem ones_errors (Z : ℕ → Bool) (n : ℕ) :
    errors Z (fun _ => false) n = ones Z n ∧
      errors Z (fun _ => true) n = n - (ones Z n : ℝ) := by
  induction n with
  | zero => simp [errors, ones]
  | succ n ih =>
    rw [errors_succ, errors_succ, ih.1, ih.2, ones, Nat.cast_add, Nat.cast_succ]
    cases Z n <;> norm_num [error]
    ring

theorem majority_of_errors (he : errors Z (fun _ => b) n < (n : ℝ) / 2) :
    majority Z n = b := by
  cases b
  · rw [(ones_errors Z n).1] at he
    have hh : 2 * ones Z n < n := by
      exact_mod_cast (show 2 * (ones Z n : ℝ) < n by linarith only [he])
    exact decide_eq_false hh.not_gt
  rw [(ones_errors Z n).2] at he
  have hh : n < 2 * ones Z n := by
    exact_mod_cast (show (n : ℝ) < 2 * (ones Z n : ℝ) by linarith only [he])
  exact decide_eq_true hh

theorem errors_le (X Y : ℕ → Bool) (n : ℕ) : errors X Y n ≤ n := by
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => error_le _ _
    _ = n := by simp

theorem errors_agree (ha : a ≤ n) (he : ∀ j ∈ Ico a n, X j = Y j) : errors X Y n ≤ a := by
  induction n, ha using Nat.le_induction with
  | base => exact errors_le X Y a
  | succ n hn ih =>
    rw [errors_succ, error, ite_eq_left (he n ⟨hn, Nat.lt_succ_self _⟩), add_zero]
    exact ih fun j hj => he j ⟨hj.1, hj.2.trans (Nat.lt_succ_self _)⟩

theorem errors_symm (X Y : ℕ → Bool) (n : ℕ) : errors X Y n = errors Y X n := by
  simp only [errors, error, eq_comm]

def vote (Z : ℕ → Bool) (k j : ℕ) := majority Z (start (Nat.pair k j + 1))

theorem vote_eventually {k : ℕ} (hf : Fits Z (transcript (schedule z) A) p)
    (hp : p < 1 / 2) (hh : ∀ᶠ n in atTop, A (z k) n = b) :
    ∀ᶠ j in atTop, vote Z k j = b := by
  obtain ⟨ε, h₁, h₂⟩ := exists_between hp
  obtain ⟨N, hn⟩ := eventually_atTop.mp hh
  obtain ⟨M, hm⟩ := eventually_atTop.mp (hf ε h₁)
  obtain ⟨B, hb⟩ := eventually_atTop.mp (start_ratio (sub_pos.mpr h₂))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M, eventually_ge_atTop B]
    with j hj hj' hj''
  let m := Nat.pair k j
  have hjm : j ≤ m := Nat.right_le_pair _ _
  have ha := hjm.trans ((Nat.le_succ m).trans (Nat.self_le_factorial (m + 1)))
  have hs := start_strict (Nat.lt_succ_self m)
  change j ≤ start m at ha
  have he := hm (start (m + 1)) ((hj'.trans ha).trans hs.le)
  have hg := hb m (hj''.trans hjm)
  have hc : errors (transcript (schedule z) A) (fun _ => b) (start (m + 1)) ≤ start m := by
    refine errors_agree hs.le fun l hl => ?_
    rw [transcript, schedule, blockIndex_eq hl, show m = Nat.pair k j from rfl, Nat.unpair_pair]
    exact hn l ((hj.trans ha).trans hl.1)
  apply majority_of_errors
  apply (errors_add Z _ (transcript (schedule z) A) _).trans_lt
  rw [errors_symm _ Z]
  change errors Z _ (start (m + 1)) + errors _ _ (start (m + 1)) < (start (m + 1) : ℝ) / 2
  linarith only [hc, hg, he]

end Rati.Learning.BinaryReports
