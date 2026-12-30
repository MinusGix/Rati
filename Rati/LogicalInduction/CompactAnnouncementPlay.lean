/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementTranscript

/-!
# Compiling a winning announcement tree

After execution the quote becomes part of the past, so it can
choose any continuation from the next day onwards. Every policy
constructed here stays funded even when the history leaves the
permitted menus.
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

open Game (capital Success)

variable {plan : (Φ → ℚ) → Strategy Φ}

/-- The branch matters only from the next day. -/
noncomputable def play (n : ℕ) (L : Request Φ) (plan : (Φ → ℚ) → Strategy Φ) :
    Strategy Φ := fun P t =>
  (if t = n then L (P n) else 0) + plan (P n) P t

theorem begins (off : ∀ p, Delayed (n + 1) (plan p)) (P : Market Φ ℚ) (le : i ≤ n) :
    play n L plan P i = if i = n then L (P n) else 0 := by
  rw [play, off _ P i (Nat.lt_succ_of_le le), add_zero]

theorem play_script (a : Gamble Φ ℚ) (bid : Bid Φ L)
    {later : Gamble Φ ℚ → Strategy Φ} (ok : ∀ b, Script (later b))
    (off : ∀ b, Delayed (n + 1) (later b)) :
    Script (play n L fun p => later (next a p (L p))) ∧
      Delayed n (play n L fun p => later (next a p (L p))) := by
  have asleep (p) := off (next a p (L p))
  refine ⟨fun t => ?_, fun P i early => by rw [begins asleep P early.le, ite_eq_right early.ne]⟩
  rcases lt_trichotomy t n with early | rfl | late
  · refine ⟨.emit .zero (Nat.zero_le _), fun P => ?_⟩
    rw [begins asleep P early.le, ite_eq_right early.ne]
    rfl
  · obtain ⟨s, rank, run⟩ := bid.compile t
    exact ⟨.emit s rank, fun P => by rw [begins asleep P le_rfl, ite_eq_left rfl]; exact run P⟩
  obtain ⟨s, eq⟩ := branch (bid.record a) ok late
  exact ⟨s, fun P => by rw [play, ite_eq_right late.ne', zero_add]; exact eq P⟩

theorem play_value (a : Gamble Φ ℚ) (P : Market Φ ℚ) (late : n ≤ i) (w : World) :
    capital eval a (play n L plan) P i w =
      capital eval (next a (P n) (L (P n))) (plan (P n)) P i w := by
  have one : worldProfit P eval
      (fun t => if t = n then L (P n) else 0) w i =
      Universal.value (eval w) (L (P n)) - Universal.value (P n) (L (P n)) := by
    unfold worldProfit
    rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le late))]
    · simp only [dayProfit, ite_true, Universal.profit_value]
    intro t _ ne
    simp [dayProfit, ne]
  unfold capital play
  simp only [worldProfit_add, one, mark_next, add_assoc]

def Targets (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) (a : Gamble Φ ℚ) :=
  ∃ z, Script z ∧ Delayed n z ∧
    (∀ P, ∀ t ≥ n, ∀ w ∈ W.atDay t, 0 ≤ capital eval a z P t w) ∧
    ∀ P, Panel.Fits D P → Success W eval n a z P

theorem continuation (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n) (b : Gamble Φ ℚ) :
    ∃ z, Script z ∧ Delayed (n + 1) z ∧
      (Solvent W eval n b → ∀ P, ∀ t ≥ n, ∀ w ∈ W.atDay t, 0 ≤ capital eval b z P t w) ∧
      (High W eval n b ∨ Targets W eval D (n + 1) b →
        ∀ P, Panel.Fits D P → Success W eval n b z P) := by
  by_cases later : Targets W eval D (n + 1) b
  · obtain ⟨z, run, off, low, high⟩ := later
    refine ⟨z, run, off, ?_, fun _ P fit => ?_⟩
    · intro ok P t le w hw
      rcases le.eq_or_lt with rfl | late
      · rw [capital, Universal.quiet (off P) (Nat.lt_succ_self _), add_zero]
        exact ok w hw
      exact low P t late w hw
    obtain ⟨t, late, win⟩ := high P fit
    exact ⟨t, (Nat.le_succ _).trans late, win⟩
  refine ⟨_, Script.zero, fun _ _ _ => rfl, fun ok _ t late w hw => ?_, fun hit P _ => ?_⟩
  · simpa [capital, worldProfit, dayProfit] using ok.later late w hw
  obtain ⟨w, hw, high⟩ := hit.resolve_right later
  exact ⟨n, le_rfl, w, hw, by simpa [capital, worldProfit, dayProfit] using high⟩

theorem Wins.playable (h : Wins W eval D n a) : Targets W eval D n a := by
  apply h (Targets W eval D)
  rintro i x ⟨L, bid, sol, hit⟩
  choose plan run off low high using continuation W eval D i
  obtain ⟨script, start⟩ := play_script x bid run off
  refine ⟨_, script, start, fun P t ht w hw => ?_, fun P fit => ?_⟩
  · rw [play_value _ _ ht]
    exact low _ (sol (P i)) P t ht w hw
  obtain ⟨t, late, w, hw, win⟩ := high _ (hit (P i) (fit i)) P fit
  exact ⟨t, late, w, hw, by rw [play_value _ _ late]; exact win⟩

end Announcement

end Rati.LogicalInduction.Compact
