/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCost

/-!
# Selecting prices for described families under replay

At each fixed past history ask for a description of the entire
response to today's quote. In particular, a day strategy describing
the order suffices. Each whole row of the replay uses only a finite
part of that description.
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

variable {E : ℕ → Set (Φ → ℚ)} {pick : Picker Φ} {e : (C → V) → Family Φ}

def Described (e : (C → V) → Family Φ) :=
  ∀ k n H, Reads fun u => request (e u k) n H

variable {guide : (C → V) → Market Φ ℚ}

theorem Described.board (visible : Described e) (n) (H : Market Φ ℚ) :
    Reads fun u => Replay.board (e u) n H := by
  intro u
  obtain ⟨F, hit⟩ := Reads.finite (u := fun k : Fin (n + 1) => fun v =>
    request (e v k.val) n H) (fun k => visible _ _ _) univ u
  exact ⟨F, fun v agree => funext fun k => hit v agree k (mem_univ _)⟩

theorem Described.tape (visible : Described e) (pick : Picker Φ)
    (known : ∀ n, Reads fun u => guide u n) (n) :
    Reads fun u => Replay.tape pick (e u) (guide u) n := by
  induction n with
  | zero => exact Reads.const _
  | succ n ih =>
    simp only [Replay.tape]
    exact ih.bind (u := fun H v => Function.update H n
      (pick n (guide v n) (Replay.board (e v) n H))) fun H =>
        ((known n).pair (visible.board n H)).map fun t => Function.update H n (pick n t.1 t.2)

theorem Described.actual (visible : Described e) (pick : Picker Φ)
    (known : ∀ n, Reads fun u => guide u n) (n) :
    Reads fun u => Replay.actual pick (e u) (guide u) n :=
  (visible.tape pick known (n + 1)).map (fun H => H n)

theorem Described.simulation (visible : Described e) (pick : Picker Φ)
    (act : ∀ u i, IsCausal (e u i)) :
    Barrier.Visible (fun u => simulate pick (e u)) := by
  intro k P n
  have fixed : ∀ i, Reads fun _ : C → V => P i := fun i => Reads.const _
  have read := (visible.tape (guide := fun _ => P) pick fixed n).bind
    (u := fun H u => request (e u k) n H) (visible k n)
  have eq : (fun u => simulate pick (e u) k P n) =
      fun u => request (e u k) n (Replay.tape pick (e u) P n)
        (Replay.actual pick (e u) P n) :=
    funext fun u => same pick (e u) P (act u k) n
  rw [eq]
  exact (read.pair (visible.actual (guide := fun _ => P) pick fixed n)).map
    fun t => t.1 t.2

theorem select (viable : Viable W eval E) (act : ∀ u k, IsCausal (e u k))
    (visible : Described e) (link : ∀ u, CanReplay D E (e u)) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Panel.Fits D (P u)) ∧ ∀ u, Protects W eval (e u) (P u) := by
  obtain ⟨pick, picks⟩ := picker D
  obtain ⟨Q, known, fit, safe⟩ := viable.choose
    (fun u => simulate_causal pick (e u) (act u)) (visible.simulation pick act)
  have works (u) := transfer picks (link u) (act u) (fit u) (safe u)
  exact ⟨fun u => actual pick (e u) (Q u), visible.actual pick known,
    fun u => (works u).1, fun u => (works u).2⟩

end Replay

end Game

end Rati.LogicalInduction.Compact
