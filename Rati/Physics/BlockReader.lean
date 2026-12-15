/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.PulseMemory

/-!
# Spending more observations to reduce live memory

A two-state clocked reader cannot tolerate even one wrong report at any
horizon. Three states suffice for any finite fault allowance given enough
distinct sources and a schedule marking the block boundaries.
-/

@[expose] public section

namespace Rati.Physics.Stream

/-- A two-state reader would already have to be correct before its final
observation. Each of the two clean prefixes must tolerate either last bit,
so together they exhaust the states and make that bit irrelevant. -/
private theorem shorten {M : Type} [Fintype M] {e f n : ℕ} (small : Fintype.card M ≤ 2)
    (fault : 1 ≤ f) (r : Reader M) (ok : r.Exact e f (n + 1)) :
    ∃ q : Reader M, q.Exact e f n := by
  let clean := fun b : Bool => r.state (List.replicate n (some b))
  have last (b a : Bool) : r.finish (r.step n (clean b) (some a)) = b := by
    have allowed : Valid e f b (List.replicate n (some b) ++ [some a]) := by
      cases b <;> cases a <;> simp [Valid, List.count_replicate, fault]
    have h := ok b _ (by simp) allowed
    simpa only [Reader.state_step, List.length_replicate] using h
  have inj : Function.Injective clean := by
    intro b c same
    exact (last b false).symm.trans (by rw [same, last])
  have onto : Function.Surjective clean :=
    ((Fintype.bijective_iff_injective_and_card clean).mpr
      ⟨inj, le_antisymm (Fintype.card_le_of_injective clean inj)
        (by simpa only [Fintype.card_bool] using small)⟩).2
  let q := { r with finish := fun m => r.finish (r.step n m (some false)) }
  have same (t : ℕ) (s : M) (ys : Log) : q.advance t s ys = r.advance t s ys := by
    induction ys generalizing t s with
    | nil => rfl
    | cons a ys ih => exact ih _ _
  refine ⟨q, ?_⟩
  intro b xs len valid
  have allowed : Valid e f b (xs ++ [some b]) := by
    cases b <;> simpa [Valid] using valid
  have out := ok b _ (by simp [len]) allowed
  rw [Reader.state_step, len] at out
  rw [Reader.state, same]
  change r.finish (r.step n (r.state xs) (some false)) = b
  obtain ⟨a, eq⟩ := onto (r.state xs)
  rw [← eq, last] at out ⊢
  exact out

theorem three_needed {M : Type} [Fintype M] {e f n : ℕ} (fault : 1 ≤ f)
    (r : Reader M) (ok : r.Exact e f n) : 3 ≤ Fintype.card M := by
  induction n generalizing r with
  | zero =>
    have no := ok false [] rfl (by simp [Valid])
    have yes := ok true [] rfl (by simp [Valid])
    exact False.elim (Bool.false_ne_true (no.symm.trans yes))
  | succ n ih =>
    by_contra! small
    obtain ⟨q, good⟩ := shorten (by omega) fault r ok
    exact small.not_ge (ih q good)

/-- Clean so far in this block, a missed positive in this block, or a
completed all-positive block somewhere in the past. -/
inductive Phase where
  | clean
  | missed
  | won
  deriving DecidableEq, Repr

open Phase

instance : Fintype Phase := ⟨{clean, missed, won}, by intro s; cases s <;> simp⟩

theorem phase_card : Fintype.card Phase = 3 := by decide

/-- A missing report spoils the block just as a negative report does. -/
def blocks (m : ℕ) : Reader Phase where
  start := clean
  step t s a :=
    if s = won then won
    else if t % m + 1 = m then
      if s = clean ∧ a = some true then won else clean
    else if s = clean ∧ a = some true then clean else missed
  finish s := decide (s = won)

private theorem won_stays (m t : ℕ) (xs : Log) : (blocks m).advance t won xs = won := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    rw [Reader.advance, show (blocks m).step t won a = won by simp [blocks]]
    exact ih _

/-- Finish the current block. The start of the next block needs no
information about how an unsuccessful block failed. -/
private theorem finish_block {m t : ℕ} {xs : Log} (endAt : t % m + xs.length = m)
    (nonempty : 0 < xs.length) (s : Phase) :
    (blocks m).advance t s xs =
      if s = won ∨ (s = clean ∧ xs.count (some true) = xs.length) then won else clean := by
  induction xs generalizing t s with
  | nil => simp at nonempty
  | cons a xs ih =>
    rw [List.length_cons] at endAt
    rw [Reader.advance]
    by_cases h : xs = []
    · subst xs
      have last : t % m + 1 = m := by simpa using endAt
      cases s <;> rcases a with _ | (_ | _) <;> simp [Reader.advance, blocks, last]
    · have pos := List.length_pos_iff.mpr h
      have more : t % m + 1 < m := by omega
      have next : (t + 1) % m + xs.length = m := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt more]
        omega
      rw [ih next pos]
      have := List.count_le_length (a := some true) (l := xs)
      cases s <;> rcases a with _ | (_ | _) <;> simp [blocks, more.ne] <;> omega

/-- Acceptance requires at least one block's worth of positives.
Rejection requires at least one missing or negative report per block. -/
private theorem block_bounds {m : ℕ} (pos : 0 < m) (k : ℕ) (t : ℕ) (aligned : t % m = 0)
    (xs : Log) (len : xs.length = k * m) :
    ((blocks m).advance t clean xs = won → m ≤ xs.count (some true)) ∧
    ((blocks m).advance t clean xs ≠ won → k ≤ xs.length - xs.count (some true)) := by
  induction k generalizing t xs with
  | zero =>
    have empty : xs = [] := by simpa using len
    simp [empty, Reader.advance]
  | succ k ih =>
    rw [Nat.succ_mul] at len
    let x := xs.take m
    let y := xs.drop m
    have eq : xs = x ++ y := (List.take_append_drop m xs).symm
    have lx : x.length = m := List.length_take_of_le (by omega)
    have ly : y.length = k * m := by simp [y, len]
    have next := ih (t + m) (by rw [Nat.add_mod_right, aligned]) y ly
    have done := finish_block (m := m) (t := t) (xs := x)
      (by rw [lx, aligned, Nat.zero_add]) (by omega) clean
    rw [eq, Reader.advance_append, done, lx, List.count_append, List.length_append, lx]
    by_cases all : x.count (some true) = m
    · simp [all, won_stays]
    · have few := List.count_le_length (a := some true) (l := x)
      have fewY := List.count_le_length (a := some true) (l := y)
      rw [ite_eq_right (by simp [all])]
      constructor
      · intro accept
        have := next.1 accept
        omega
      · intro reject
        have := next.2 reject
        omega

def blockHorizon (e f : ℕ) := (f + e + 1) * (f + 1)

theorem blocks_exact (e f : ℕ) :
    (blocks (f + 1)).Exact e f (blockHorizon e f) := by
  intro b xs len valid
  have h := block_bounds (m := f + 1) (by omega) (f + e + 1) 0 (by simp) xs len
  change decide ((blocks (f + 1)).advance 0 clean xs = won) = b
  have total := counts xs
  cases b
  · apply decide_eq_false
    intro yes
    have := h.1 yes
    simp only [Valid, Bool.not_false] at valid
    omega
  · apply decide_eq_true
    by_contra no
    have := h.2 no
    simp only [Valid, Bool.not_true] at valid
    omega

end Rati.Physics.Stream
