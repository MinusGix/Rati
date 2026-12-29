/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCausal
import Rati.LogicalInduction.UniversalVanishing

/-!
# Replaying a family at different prices

Simulate a family on permitted rows while trading its actual
orders in a second market. It suffices to match the cost of
today's finitely many active orders up to summable error.

The proof never compares two different portfolios. A change in
the worlds' payoffs, even an unbounded payoff, therefore contributes
no error to this comparison.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

namespace Replay

open Universal (FiniteCost value_congr)

abbrev Request (Φ : Type*) := (Φ → ℚ) → Portfolio Φ ℚ
abbrev Board (Φ : Type*) (n : ℕ) := Fin (n + 1) → Request Φ

def request (z : Strategy Φ) (n : ℕ) (H : Market Φ ℚ) : Request Φ :=
  fun r => z (Function.update H n r) n

def board (f : Family Φ) (n : ℕ) (H : Market Φ ℚ) : Board Φ n :=
  fun i => request (f i.val) n H

def Matches (p r : Φ → ℚ) (L : Board Φ n) :=
  ∀ i, |Universal.value p (L i r) - Universal.value r (L i r)| ≤
    (1 / 2 : ℚ) ^ (n + 1)

def CanReplay (D E : ℕ → Set (Φ → ℚ)) (f : Family Φ) :=
  ∀ n, ∀ p ∈ E n, ∀ H, ∃ r ∈ D n, Matches p r (board f n H)

abbrev Picker (Φ : Type*) := (n : ℕ) → (Φ → ℚ) → Board Φ n → (Φ → ℚ)

def Picks (D : ℕ → Set (Φ → ℚ)) (pick : Picker Φ) :=
  ∀ n p (L : Board Φ n), (∃ r ∈ D n, Matches p r L) →
    pick n p L ∈ D n ∧ Matches p (pick n p L) L

theorem picker (D : ℕ → Set (Φ → ℚ)) : ∃ pick, Picks D pick := by
  have per (n p) (L : Board Φ n) : ∃ q, (∃ r ∈ D n, Matches p r L) →
      q ∈ D n ∧ Matches p q L := by
    by_cases h : ∃ r ∈ D n, Matches p r L
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    exact ⟨0, fun hit => (h hit).elim⟩
  choose pick ok using per
  exact ⟨pick, ok⟩

variable (pick : Picker Φ) (team : Family Φ) (guide : Market Φ ℚ)

def tape : ℕ → Market Φ ℚ
  | 0 => 0
  | n + 1 =>
    let H := tape n
    Function.update H n (pick n (guide n) (board team n H))

def actual (n : ℕ) := tape pick team guide (n + 1) n

theorem price (n) :
    actual pick team guide n = pick n (guide n) (board team n (tape pick team guide n)) := by
  rw [actual, tape, Function.update_self]

theorem earlier (lt : i < n) : tape pick team guide n i = actual pick team guide i := by
  induction n, lt using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    rw [tape, Function.update_of_ne (Nat.ne_of_lt le)]
    exact ih

theorem same (act : IsCausal z) (n) :
    z (actual pick team guide) n =
    request z n (tape pick team guide n) (actual pick team guide n) := by
  apply act
  intro j hj
  rcases hj.eq_or_lt with rfl | lt
  · rw [Function.update_self]
  rw [Function.update_of_ne lt.ne, earlier pick team guide lt]

theorem before (agree : ∀ i ≤ n, P i = guide i) :
    tape pick team P (n + 1) = tape pick team guide (n + 1) := by
  induction n with
  | zero => simp only [tape, agree 0 le_rfl]
  | succ n ih =>
    rw [tape, ih (fun i l => agree i (Nat.le_succ_of_le l)), agree _ le_rfl]
    rfl

def simulate : Family Φ := fun k P => team k (actual pick team P)

theorem simulate_causal (act : ∀ k, IsCausal (team k)) (k) :
    IsCausal (simulate pick team k) := by
  intro P R t agree
  apply act
  intro j hj
  unfold actual
  rw [before pick team R (n := j) (fun i hi => agree i (hi.trans hj))]

end Replay

end Game

end Rati.LogicalInduction.Compact
