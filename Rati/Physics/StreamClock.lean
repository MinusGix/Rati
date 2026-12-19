/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.BlockReader

/-!
# What the clock and the update rule contribute

A summary at one chosen tick can assume access to the entire past.
A streaming reader must update its own summary. We also compare clocked
and stationary readers under the same requirement of lasting correctness.
-/

@[expose] public section

namespace Rati.Physics.Stream

variable {M : Type}

theorem Valid.parts {e f : ℕ} {b : Bool} {x y : Log} (h : Valid e f b (x ++ y)) :
    Valid e f b x ∧ Valid e f b y := by
  simp only [Valid, List.count_append] at *
  omega

theorem threshold {e f : ℕ} {x : Log} {b : Bool}
    (len : horizon e f ≤ x.length) (valid : Valid e f b x) :
    decide (f < x.count (some true)) = b := by
  have total := counts x
  unfold horizon at len
  cases b
  · exact decide_eq_false (Nat.not_lt.mpr valid.2)
  · apply decide_eq_true
    simp only [Valid, Bool.not_true] at valid
    omega

/-- A single handoff. Both the encoder before the cut and the decoder
after it have unrestricted workspace. -/
def AtCut (e f n t : ℕ) (store : Log → M) (read : M → Log → Bool) : Prop :=
  ∀ b (x y : Log), x.length = t → x.length + y.length = n →
    Valid e f b (x ++ y) → read (store x) y = b

/-- At each chosen cut one side has enough reports to decide by itself.
Two states can therefore suffice at every cut considered separately,
even though three_needed rules out a two-state sequence of updates. -/
theorem one_bit_at_each_cut {e f n : ℕ} (long : 2 * horizon e f ≤ n + 1) (t : ℕ) :
    ∃ store : Log → Bool, ∃ read, AtCut e f n t store read := by
  by_cases h : horizon e f ≤ t
  · exact ⟨fun x => decide (f < x.count (some true)), fun a _ => a,
      fun _ _ _ len _ ok => threshold (by omega) ok.parts.1⟩
  · exact ⟨fun _ => false, fun _ y => decide (f < y.count (some true)),
      fun _ _ _ len total ok => threshold (by omega) ok.parts.2⟩

namespace Reader

/-- Every stopping time from N onward must work with the same reader. -/
def Lasting (r : Reader M) (e f N : ℕ) : Prop := ∀ n, N ≤ n → r.Exact e f n

/-- The transition rule receives no time information. -/
def Stationary (r : Reader M) : Prop := ∀ t, r.step t = r.step 0

/-- A clocked reader can stop updating at a prescribed tick. -/
def freeze (r : Reader M) (N : ℕ) : Reader M :=
  { r with step := fun t s a => if t < N then r.step t s a else s }

theorem freeze_lasting {r : Reader M} {e f N : ℕ} (ok : r.Exact e f N) :
    (r.freeze N).Lasting e f N := by
  have before (t : ℕ) (s : M) (xs : Log) (h : t + xs.length ≤ N) :
      (r.freeze N).advance t s xs = r.advance t s xs := by
    induction xs generalizing t s with
    | nil => rfl
    | cons a xs ih =>
      rw [List.length_cons] at h
      rw [advance, advance, show (r.freeze N).step t s a = r.step t s a by
        simp [freeze, show t < N by omega]]
      exact ih _ _ (by omega)
  have after (t : ℕ) (s : M) (ys : Log) (h : N ≤ t) : (r.freeze N).advance t s ys = s := by
    induction ys generalizing t with
    | nil => rfl
    | cons a ys ih =>
      rw [advance, show (r.freeze N).step t s a = s by simp [freeze, Nat.not_lt.mpr h]]
      exact ih _ (by omega)
  intro n large b xs len valid
  have first := List.length_take_of_le (show N ≤ xs.length by omega)
  rw [← List.take_append_drop N xs] at valid ⊢
  rw [state_append, after _ _ _ first.ge, state, before _ _ _ (by omega)]
  exact ok b _ first valid.parts.1

/-- Under repeated identical input every visited state has a first visit
before the number of available states. -/
theorem short_run [Fintype M] (g : M → M) (s : M) (n : ℕ) :
    ∃ i < Fintype.card M, g^[i] s = g^[n] s := by
  classical
  have found : ∃ i, g^[i] s = g^[n] s := ⟨n, rfl⟩
  let k := Nat.find found
  have hit : g^[k] s = g^[n] s := Nat.find_spec found
  let visit (i : Fin (k + 1)) := g^[i.val] s
  have distinct (i j : Fin (k + 1)) (lt : i < j) : visit i ≠ visit j := by
    intro eq
    have earlier := congrArg (g^[k - j.val]) (show g^[i.val] s = g^[j.val] s from eq)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (show j.val ≤ k by omega)] at earlier
    have smaller : k - j.val + i.val < k := by omega
    exact Nat.find_min found smaller (earlier.trans hit)
  have inj : Function.Injective visit := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => distinct j i h eq.symm)
      (le_of_not_gt fun h => distinct i j h eq)
  exact ⟨k, (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_injective visit inj), hit⟩

private theorem repeated {r : Reader M} (fixed : r.Stationary) (s : M) (a : Report) (t n : ℕ) :
    r.advance t s (List.replicate n a) = (fun m => r.step 0 m a)^[n] s := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, advance, fixed t, ih, Function.iterate_succ_apply]

/-- With no clock, even an arbitrarily late guarantee needs f+2 states.
Shorten the initial zeros or the final ones of the very same run. -/
theorem stationary_lower [Fintype M] {r : Reader M} {e f N : ℕ}
    (fixed : r.Stationary) (ok : r.Lasting e f N) : f + 2 ≤ Fintype.card M := by
  by_contra! small
  let zero := fun s => r.step 0 s (some false)
  let one := fun s => r.step 0 s (some true)
  obtain ⟨i, hi, first⟩ := short_run zero r.start N
  obtain ⟨j, hj, last⟩ := short_run one (zero^[N] r.start) N
  let word := fun x y => List.replicate x (some false) ++ List.replicate y (some true)
  have state_word (x y) : r.state (word x y) = one^[y] (zero^[x] r.start) := by
    unfold word
    rw [state_append, state, repeated fixed, repeated fixed]
  have yes := ok (i + N) (by omega) true (word i N) (by simp [word])
    (by simp [word, Valid, List.count_replicate]; omega)
  have no := ok (N + j) (by omega) false (word N j) (by simp [word])
    (by simp [word, Valid, List.count_replicate]; omega)
  rw [state_word, first] at yes
  rw [state_word, last, yes] at no
  contradiction

end Reader

/-- Count positives until f+1. This works even without the clock. -/
def tally (f : ℕ) : Reader (Fin (f + 2)) where
  start := 0
  step _ s a := ⟨min (f + 1) (s.val + if a == some true then 1 else 0),
    Nat.lt_succ_of_le (min_le_left _ _)⟩
  finish s := decide (s.val = f + 1)

theorem tally_stationary (f : ℕ) : (tally f).Stationary := fun _ => rfl

theorem tally_lasting (e f : ℕ) : (tally f).Lasting e f (horizon e f) := by
  have invariant (xs : Log) : ((tally f).state xs).val = min (f + 1) (xs.count (some true)) := by
    induction xs using List.reverseRecOn with
    | nil => simp [Reader.state, Reader.advance, tally]
    | append_singleton xs a ih =>
      rw [Reader.state_step]
      change min _ (((tally f).state xs).val + _) = _
      rw [ih, List.count_append, List.count_singleton]
      split <;> omega
  intro n large b xs len valid
  change decide (((tally f).state xs).val = f + 1) = b
  rw [invariant]
  exact (decide_eq_decide.mpr (by omega)).trans (threshold (large.trans len.ge) valid)

end Rati.Physics.Stream
