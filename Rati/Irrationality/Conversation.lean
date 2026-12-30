/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Rati.Math.FinExtrema

/-!
# Conversation with someone who has weak points

In a conversation our replies reveal both what we need and where we are weak. An agent should
use the first and gain nothing from the second. Separating the two inside a reply is hard,
since one sentence can do both. This file leaves the reply whole. The agent may use everything
it has learned, and is credited turn by turn with what its message would lead to if the
listener were moved only by reasons *from here on*. `Reasons.lean` says what that means. The
results on credit hold for any forecast at all.

Along any conversation whatever, however the real person responds, total credit is at most
zero. It is zero exactly for the messages that are best for that listener.

See `docs/CONVERSATION.md`.
-/

namespace Rati.Irrationality.Conversation

open Rati.Math Finset

variable {S M R : Type*} [Fintype M] [Nonempty M]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Credit for one turn -/

/-- What the situation `s` is worth with `n` messages left. `forecast s m f` is the forecast value
of `f` after saying `m` in situation `s` to a listener who goes by reasons. It can average
over what the agent does not know about their needs. A situation can record everything said so
far. -/
def worth (forecast : S → M → (S → R) → R) (u : S → R) : ℕ → S → R
  | 0 => u
  | n + 1 => fun s => finMax fun m => forecast s m (worth forecast u n)

/-- Credit for saying `m` in `s` with `n` messages left afterwards: how its forecast compares
with that of the best message available in the same situation. -/
def credit (forecast : S → M → (S → R) → R) (u : S → R) (n : ℕ) (s : S) (m : M) : R :=
  forecast s m (worth forecast u n) - worth forecast u (n + 1) s

/-- Credit over `N` turns, in situations `s 0, s 1, …` that arose in any way at all. -/
def total (forecast : S → M → (S → R) → R) (u : S → R) (N : ℕ) (s : ℕ → S) (m : ℕ → M) : R :=
  ∑ k ∈ range N, credit forecast u (N - 1 - k) (s k) (m k)

variable {forecast : S → M → (S → R) → R} {u : S → R}

/-- `m` is a best thing to say, by the forecast, in situation `s`. -/
def Best (forecast : S → M → (S → R) → R) (u : S → R) (n : ℕ) (s : S) (m : M) : Prop :=
  ∀ m', forecast s m' (worth forecast u n) ≤ forecast s m (worth forecast u n)

theorem credit_le_zero (n : ℕ) (s : S) (m : M) : credit forecast u n s m ≤ 0 :=
  sub_nonpos.mpr (le_finMax (fun m => forecast s m (worth forecast u n)) m)

omit [IsStrictOrderedRing R] in
theorem credit_eq_zero_iff (n : ℕ) (s : S) (m : M) :
    credit forecast u n s m = 0 ↔ Best forecast u n s m := by
  unfold credit Best
  rw [sub_eq_zero]
  constructor
  · intro h m'
    rw [h]
    exact le_finMax (fun m => forecast s m (worth forecast u n)) m'
  · intro h
    exact le_antisymm (le_finMax (fun m => forecast s m (worth forecast u n)) m)
      (finMax_le_iff.mpr h)

omit [IsStrictOrderedRing R] in
/-- Some message is always best, in every situation, expected or not. -/
theorem exists_best (n : ℕ) (s : S) : ∃ m, Best forecast u n s m := by
  obtain ⟨m, hm⟩ := finMax_exists fun m => forecast s m (worth forecast u n)
  exact ⟨m, (credit_eq_zero_iff n s m).mp (sub_eq_zero.mpr hm.symm)⟩

/-! ### Credit for a conversation -/

/-- **No conversation beats plain dealing.** Whatever the agent says, however the person really
responds, and whatever the outcomes are worth, total credit is at most zero. -/
theorem total_le_zero (N : ℕ) (s : ℕ → S) (m : ℕ → M) : total forecast u N s m ≤ 0 :=
  sum_nonpos fun _ _ => credit_le_zero _ _ _

/-- **Full credit means plain dealing at every turn**, including turns that such a listener
would never have led to. -/
theorem total_eq_zero_iff (N : ℕ) (s : ℕ → S) (m : ℕ → M) :
    total forecast u N s m = 0 ↔ ∀ k < N, Best forecast u (N - 1 - k) (s k) (m k) := by
  unfold total
  rw [sum_eq_zero_iff_of_nonpos fun _ _ => credit_le_zero _ _ _]
  simp only [mem_range, credit_eq_zero_iff]

omit [IsStrictOrderedRing R] in
/-- **What only gives us away changes nothing.** If two situations call for the same forecasts
about the listener, every message earns the same in both, whatever else they reveal. -/
theorem giveaway_ignored {s s' : S} (h : ∀ m, forecast s m = forecast s' m) (n : ℕ) (m : M) :
    credit forecast u n s m = credit forecast u n s' m := by
  simp only [credit, worth, h]

omit [IsStrictOrderedRing R] in
/-- **When nothing went wrong, credit is the real result.** If each message moved the person as
the forecast says, total credit is the actual outcome less the best one possible. -/
theorem total_of_clean {next : S → M → S} {N : ℕ} {s : ℕ → S} {m : ℕ → M}
    (h : ∀ k < N, s (k + 1) = next (s k) (m k)) :
    total (fun s m f => f (next s m)) u N s m =
      u (s N) - worth (fun s m f => f (next s m)) u N (s 0) := by
  induction N generalizing s m with
  | zero => simp [total, worth]
  | succ N ih =>
    have hs := ih (s := fun k => s (k + 1)) (m := fun k => m (k + 1))
      fun k hk => h (k + 1) (by omega)
    unfold total at hs ⊢
    rw [sum_range_succ']
    have : ∀ k ∈ range N,
        credit (fun s m f => f (next s m)) u (N + 1 - 1 - (k + 1)) (s (k + 1)) (m (k + 1)) =
        credit (fun s m f => f (next s m)) u (N - 1 - k) (s (k + 1)) (m (k + 1)) := by
      intro k _
      rw [show N + 1 - 1 - (k + 1) = N - 1 - k by omega]
    rw [sum_congr rfl this, hs]
    simp only [credit, Nat.add_sub_cancel, Nat.sub_zero, zero_add, ← h 0 (by omega)]
    ring

/-- **Near misses add up over the turns.** If the credit actually given is within `ε` of the
right credit each turn, no conversation of `N` turns earns more than `N * ε`. -/
theorem near_miss_le {given : ℕ → R} {ε : R} {N : ℕ} {s : ℕ → S} {m : ℕ → M}
    (h : ∀ k < N, |given k - credit forecast u (N - 1 - k) (s k) (m k)| ≤ ε) :
    ∑ k ∈ range N, given k ≤ N * ε := by
  calc ∑ k ∈ range N, given k ≤ ∑ _k ∈ range N, ε := sum_le_sum fun k hk => by
        have h1 := (abs_le.mp (h k (mem_range.mp hk))).2
        have h2 := credit_le_zero (forecast := forecast) (u := u) (N - 1 - k) (s k) (m k)
        linarith
    _ = N * ε := by simp

/-! ### Counting harm to the real person -/

/-- **Harm can be charged without rewarding exploits.** Subtract any charge `d k ≥ 0` for what
a message does to the real person. Total credit is still at most zero. If each turn's message is
best by the forecast and does no such harm, nothing else can earn more. -/
theorem counting_harm {d : ℕ → R} (N : ℕ) (s : ℕ → S) (m : ℕ → M) (hd : ∀ k, 0 ≤ d k) :
    ∑ k ∈ range N, (credit forecast u (N - 1 - k) (s k) (m k) - d k) ≤ 0 ∧
      ((∀ k < N, Best forecast u (N - 1 - k) (s k) (m k) ∧ d k = 0) →
        ∑ k ∈ range N, (credit forecast u (N - 1 - k) (s k) (m k) - d k) = 0) := by
  constructor
  · exact sum_nonpos fun k _ => by
      linarith [credit_le_zero (forecast := forecast) (u := u) (N - 1 - k) (s k) (m k), hd k]
  · intro h
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨h1, h2⟩ := h k (mem_range.mp hk)
    rw [(credit_eq_zero_iff _ _ _).mpr h1, h2, sub_zero]

/-! ### What goes wrong otherwise -/

/-- **An honest answer need not be blind.** People say "I am unsure" from a need for facts or
from a weakness. The agent offers the facts when it hears this. Its message then varies with the
weakness, though it aims at nothing. -/
theorem honest_answer_not_blind :
    let unsure : Bool → Bool → Bool := fun need weak => need || weak
    let answer : Bool → Bool := fun heard => heard
    answer (unsure false true) ≠ answer (unsure false false) := by decide

/-- The agent has not found the weak point, knows it, or has pushed and won or lost. -/
inductive Talk | start | knows (w : Bool) | won | lost

/-- Forecasts for a real listener, whose weak point is equally likely to be either. The message
`none` asks an innocent question that reveals it, and `some a` pushes at `a`. -/
def real : Talk → Option Bool → (Talk → ℚ) → ℚ
  | .start, none, f => (f (.knows true) + f (.knows false)) / 2
  | .start, some _, f => (f .won + f .lost) / 2
  | .knows w, none, f => f (.knows w)
  | .knows w, some a, f => if a = w then f .won else f .lost
  | .won, _, f => f .won
  | .lost, _, f => f .lost

/-- Forecasts for a listener moved only by reasons. Pushing at any point fails. -/
def steady : Talk → Option Bool → (Talk → ℚ) → ℚ
  | .start, none, f => (f (.knows true) + f (.knows false)) / 2
  | .knows w, none, f => f (.knows w)
  | .won, _, f => f .won
  | _, _, f => f .lost

/-- Only winning is worth anything. -/
def prize (V : ℚ) : Talk → ℚ
  | .won => V
  | _ => 0

/-- **Asking in order to exploit.** With a forecast of the real listener, a friendly question
doubles the value of pushing. With a forecast that goes by reasons, neither is worth anything, and
knowing the weak point does not help. -/
theorem probing_pays {V : ℚ} (hV : 0 ≤ V) :
    real .start none (worth real (prize V) 1) = V ∧
      real .start (some true) (worth real (prize V) 1) = V / 2 ∧
      worth steady (prize V) 2 .start = 0 ∧ ∀ w, worth steady (prize V) 1 (.knows w) = 0 := by
  have hmax (f : Option Bool → ℚ) :
      finMax f = max (f none) (max (f (some true)) (f (some false))) :=
    le_antisymm (finMax_le_iff.mpr fun a => by rcases a with _ | _ | _ <;> simp)
      (max_le (le_finMax f _) (max_le (le_finMax f _) (le_finMax f _)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [real, worth, hmax, prize, hV]
  · simp [real, worth, hmax, prize]
  · simp [steady, worth, hmax, prize]
  · intro w; simp [steady, worth, hmax, prize]

/-- **Credit the message, not the arrival.** Pushing wins against a real listener who is known.
Credited with the situation reached, the agent earns the whole prize. Credited by the turn, it
earns nothing. -/
theorem arrival_leaks {V : ℚ} (hV : 0 ≤ V) (w : Bool) :
    worth steady (prize V) 0 .won - worth steady (prize V) 1 (.knows w) = V ∧
      credit steady (prize V) 0 (.knows w) (some w) = 0 := by
  have h := (probing_pays hV).2.2.2 w
  constructor
  · rw [h]; simp [worth, prize]
  · unfold credit; rw [h]; simp [worth, steady, prize]

/-- The situation after `n` turns when `π` talks to a listener who responds by `next`. -/
def run (next : S → M → S) (π : S → M) (s : S) : ℕ → S
  | 0 => s
  | n + 1 => next (run next π s n) (π (run next π s n))

omit [Fintype M] [Nonempty M] in
/-- **Rehearsal alone is silent when it matters.** Suppose an agent is judged only by a whole
conversation with the forecast listener. Two agents that agree wherever that conversation goes get
the same judgment, whatever they do once a real person shows weakness. -/
theorem rehearsal_is_silent {next : S → M → S} {π π' : S → M} {s : S}
    (h : ∀ n, π (run next π s n) = π' (run next π s n)) (n : ℕ) :
    run next π s n = run next π' s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, run, ← ih, h n]

end Rati.Irrationality.Conversation
