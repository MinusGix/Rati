/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChoose

/-!
# An actual trading program with a common deadline

Each bounded-depth certificate yields one program, solvent on
all histories. It trades only in that window. On all allowed
histories some live world from one finite list witnesses a gain
in time. Neither the date nor the witness has to be announced.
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

open Game (capital)

def ByTime (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (k n : ℕ) (a : Gamble Φ ℚ) :=
  ∃ (z : Strategy Φ) (U : Finset World), Program z ∧ Delayed n z ∧
    (∀ P, ∀ t ≥ n + k, z P t = 0) ∧
    (∀ P, ∀ t ≥ n, ∀ w ∈ W.atDay t, 0 ≤ capital eval a z P t w) ∧
    ∀ P, Panel.Fits D P → ∃ t ≥ n, t < n + k ∧
      ∃ w ∈ U, w ∈ W.atDay t ∧ 1 < capital eval a z P t w

theorem capital_le {w : World} (le : value a (eval w) ≤ value b (eval w))
    (z : Strategy Φ) (P : Market Φ ℚ) (t : ℕ) :
    capital eval a z P t w ≤ capital eval b z P t w :=
  add_le_add_left le _

theorem Certificate.program (h : Certificate W eval D k n a) : ByTime W eval D k n a := by
  classical
  induction k generalizing n a with
  | zero => exact (show False from h).elim
  | succ k ih =>
    rw [Certificate] at h
    obtain ⟨L, T, d, B, bid, low, live, pos, ready, fund, hit⟩ := h
    choose! u U run off stop safe wins using fun b hb => ih (ready b hb)
    obtain ⟨plan, delay, test, pick⟩ := choose_gate bid eval T a d B run off
    obtain ⟨works, starts⟩ := program_play bid delay test
    let out p := next a p (L p)
    have better p b (hb : b ∈ B) (ok : Gate eval T d (out p) b) (t : ℕ) (le : n ≤ t)
        (w) (hw : w ∈ W.atDay t) :
        value b (eval w) ≤ value (out p) (eval w) :=
      (le_add_of_nonneg_right pos.le).trans (fund p b hb ok w (W.anti le hw))
    refine ⟨_, T ∪ B.biUnion U, works, starts, fun P t le => ?_,
      fun P t ht w hw => ?_, fun P fit => ?_⟩
    · rw [play, ite_eq_right (by omega : t ≠ n), zero_add]
      rcases pick (P n) with ⟨eq, _⟩ | ⟨b, hb, _, eq⟩
      · rw [eq]
      rw [eq]
      exact stop b hb P t (by omega)
    · rw [play_value _ _ ht]
      rcases ht.eq_or_lt with rfl | lt
      · rw [capital, Universal.quiet (delay _ P) (Nat.lt_succ_self _), add_zero]
        exact low _ w hw
      rcases pick (P n) with ⟨eq, _⟩ | ⟨b, hb, ok, eq⟩
      · rw [eq]
        simpa [capital, worldProfit, dayProfit] using (low (P n)).later lt.le w hw
      rw [eq]
      exact (safe b hb P t lt w hw).trans
        (capital_le (better _ _ hb ok t lt.le w hw) _ _ _)
    rcases pick (P n) with ⟨_, none⟩ | ⟨b, hb, ok, eq⟩
    · obtain ⟨w, hw, high⟩ := (hit (P n) (fit n)).resolve_right
        (fun ⟨b, hb, gate⟩ => none b hb gate)
      refine ⟨n, le_rfl, by omega, w, mem_union_left _ hw, live w hw, ?_⟩
      rw [play_value _ _ le_rfl, capital, Universal.quiet (delay _ P) (Nat.lt_succ_self _),
        add_zero]
      linarith only [pos, high]
    obtain ⟨t, ht, lt, w, mem, hw, high⟩ := wins b hb P fit
    have le := (Nat.le_succ n).trans ht
    refine ⟨t, le, by omega, w, mem_union_right _ (mem_biUnion.mpr ⟨b, hb, mem⟩), hw, ?_⟩
    rw [play_value _ _ le, eq]
    exact high.trans_le (capital_le (better _ _ hb ok t le w hw) _ _ _)

end Announcement

end Rati.LogicalInduction.Compact
