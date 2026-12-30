/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementDecisions
import Rati.LogicalInduction.CompactAnnouncementFinite
import Rati.LogicalInduction.CompactAnnouncementScale

/-!
# Compiling a list of acceptable continuations

A finite conjunction of interval tests is one scalar comparison.
The first branch that passes can be selected by a finite binary
tree on this row, starting tomorrow. When no test passes the
account stays idle.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}
  {X Y : ℕ → Gamble Φ ℚ → Prop}

variable {plan : (Φ → ℚ) → Strategy Φ}

theorem gate_scalar (bid : Bid Φ L) (eval : World → Φ → ℚ) (T : Finset World)
    (a b : Gamble Φ ℚ) (d : ℚ) :
    ∃ x, Scalar Φ x ∧ ∀ p, x p ≤ 0 ↔ Gate eval T d (next a p (L p)) b := by
  let diff w p := value (next a p (L p)) (eval w) - value b (eval w)
  have expr (w) : Scalar Φ (diff w) := (bid.mark a (eval w)).sub (.const _)
  let gap w p := max (4*d - diff w p) (diff w p - 6*d)
  have ok (w) : Scalar Φ (gap w) :=
    ((Scalar.const _).sub (expr w)).max ((expr w).sub (.const _))
  obtain ⟨x, run, spec⟩ := Scalar.peak T ok
  refine ⟨x, run, fun p => ?_⟩
  obtain ⟨_, high, hit⟩ := spec p
  have test (w) : gap w p ≤ 0 ↔ 4*d ≤ diff w p ∧ diff w p ≤ 6*d := by
    simp only [gap, max_le_iff, sub_nonpos]
  constructor
  · exact fun le w hw => (test w).mp ((high w hw).trans le)
  intro good
  by_contra! gt
  obtain ⟨w, hw, eq⟩ := hit gt
  exact gt.not_ge (eq.le.trans ((test w).mpr (good w hw)))

theorem choose_gate (bid : Bid Φ L) (eval : World → Φ → ℚ) (T : Finset World)
    (a : Gamble Φ ℚ) (d : ℚ) (B : Finset (Gamble Φ ℚ))
    {u : Gamble Φ ℚ → Strategy Φ}
    (run : ∀ b ∈ B, Program (u b)) (off : ∀ b ∈ B, Delayed (n + 1) (u b)) :
    ∃ plan : (Φ → ℚ) → Strategy Φ,
      (∀ p, Delayed (n + 1) (plan p)) ∧
      (∀ t > n, Decision t (fun P => plan (P n) P t)) ∧
      ∀ p, (plan p = (fun _ _ => 0) ∧ ∀ b ∈ B, ¬ Gate eval T d (next a p (L p)) b) ∨
        ∃ b ∈ B, Gate eval T d (next a p (L p)) b ∧ plan p = u b := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun t _ => .zero t,
      fun p => .inl ⟨rfl, by simp⟩⟩
  | @insert b B miss ih =>
    have hb := mem_insert_self b B
    obtain ⟨f, sleep, decide, spec⟩ := ih (fun _ h => run _ (mem_insert_of_mem h))
      (fun _ h => off _ (mem_insert_of_mem h))
    obtain ⟨x, ok, pass⟩ := gate_scalar bid eval T a b d
    refine ⟨fun p => if x p ≤ 0 then u b else f p, fun p => ?_, fun t ht => ?_, fun p => ?_⟩
    · dsimp only
      split
      · exact off _ hb
      exact sleep p
    · simp only [ite_apply]
      exact .test ht ok (run _ hb t) (decide t ht)
    dsimp only
    split
    next yes => exact .inr ⟨b, hb, (pass p).mp yes, rfl⟩
    next no =>
      rcases spec p with ⟨eq, none⟩ | ⟨v, hv, gate, eq⟩
      · refine .inl ⟨eq, fun v hv => ?_⟩
        rcases mem_insert.mp hv with rfl | mem
        · exact mt (pass p).mpr no
        exact none _ mem
      exact .inr ⟨v, mem_insert_of_mem hv, gate, eq⟩

theorem program_play (bid : Bid Φ L) (off : ∀ p, Delayed (n + 1) (plan p))
    (run : ∀ t > n, Decision t (fun P => plan (P n) P t)) :
    Program (play n L plan) ∧ Delayed n (play n L plan) := by
  refine ⟨fun t => ?_, fun P i lt => by rw [begins off P lt.le, ite_eq_right lt.ne]⟩
  rcases lt_trichotomy t n with lt | rfl | gt
  · simp only [begins off _ lt.le, ite_eq_right lt.ne]
    exact .zero _
  · simp only [begins off _ le_rfl, ite_true]
    exact .today bid
  simp only [play, ite_eq_right gt.ne', zero_add]
  exact run _ gt

end Announcement

end Rati.LogicalInduction.Compact
