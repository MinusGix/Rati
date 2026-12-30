/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameToday

/-!
# The exact price game for finite observations

On countable languages allow arbitrary menus. On arbitrary languages
allow eventually finite menus coordinate by coordinate, without
closedness. In either case the completed game is exact for traders
allowed finitely many exact observations of today's prices.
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

open Filter
open Adaptive (Policy)

theorem policy_order (s : Policy Φ) (n) (H : Market Φ ℚ) :
    Replay.request s.toTrader n H = fun p =>
      ((s.freeze H).day n).toPortfolio (Function.update H n p) := by
  funext p
  exact (s.trader_replay (fun j lt => (Function.update_of_ne lt.ne p H).symm) n le_rfl).symm

theorem policy_today (s : Policy Φ) : Today s.toTrader := by
  intro n H
  rw [policy_order]
  apply (day_reads _).comp (u := fun p => Function.uncurry (Function.update H n p))
  rintro ⟨t, j⟩
  by_cases eq : t = n
  · subst t
    simpa only [Function.uncurry_apply_pair, Function.update_self] using (Reads.get (V := ℚ) j)
  simp only [Function.uncurry_apply_pair, Function.update_of_ne eq]
  exact Reads.const _

theorem described {e : (C → V) → ℕ → Policy Φ} (d : Uniform.Described e) :
    Replay.Described (fun u k => (e u k).toTrader) := by
  intro k n H
  simp only [policy_order]
  exact (d k n H).map fun L p => L.toPortfolio (Function.update H n p)

theorem Informed.select (ok : Informed C V W eval D) : Panel.Selects C V W eval D :=
  fun e d => ok (fun u k => (e u k).toTrader) (fun _ _ => Policy.isCausal _)
    (fun _ _ => policy_today _) (described d)

theorem local_criterion [Countable Φ] [Nonempty (C → V)] :
    (Answers .exact W eval D ↔ Viable W eval (complete D)) ∧
    (Observers W eval D ↔ Viable W eval (complete D)) ∧
    (Informed C V W eval D ↔ Viable W eval (complete D)) ∧
    ((∃ z, Legal .exact z ∧ Funded W eval z ∧ Defeats W eval D z) ↔
      ¬ Viable W eval (complete D)) := by
  have need (ok : Answers .exact W eval D) : Viable W eval (complete D) := by
    by_contra bad
    obtain ⟨_, legal, low, high⟩ := local_attack bad
    exact ok.reject legal low high
  exact ⟨⟨need, fun ok => (observers ok).answers⟩,
    ⟨fun ok => need ok.answers, observers⟩,
    ⟨fun ok => need ok.observers.answers, informed⟩,
    ⟨fun ⟨_, legal, low, high⟩ ok => (observers ok).answers.reject legal low high,
      local_attack⟩⟩

theorem observers_iff [Countable Φ] :
    Observers W eval D ↔ Viable W eval (complete D) :=
  (local_criterion (C := ℕ) (V := Bool)).2.1

def FiniteQuotes (D : ℕ → Set (Φ → ℚ)) :=
  ∀ᶠ n in atTop, ∀ j, ((fun p : Φ → ℚ => p j) '' D n).Finite

theorem FiniteQuotes.grids (h : FiniteQuotes D) :
    ∀ᶠ n in atTop, Panel.Grid (complete D n) := h.mono fun _ => hull_grid

/-- Failure on the completion also defeats every actual path. -/
theorem FiniteQuotes.attack (h : FiniteQuotes D) (bad : ¬ Viable W eval (complete D)) :
    ∃ s, Risk.Backed W eval s ∧ Panel.Forces W eval D s := by
  obtain ⟨s, low, high⟩ := Game.attack h.grids bad
  refine ⟨s, low, fun B => ?_⟩
  obtain ⟨N, hit⟩ := high B
  exact ⟨N, fun P fit => hit P (on_completion fit)⟩

theorem FiniteQuotes.criterion [Nonempty (C → V)] (h : FiniteQuotes D) :
    (Panel.Individual W eval D ↔ Viable W eval (complete D)) ∧
    (Panel.Joint W eval D ↔ Viable W eval (complete D)) ∧
    (Panel.Selects C V W eval D ↔ Viable W eval (complete D)) ∧
    (Observers W eval D ↔ Viable W eval (complete D)) ∧
    (Informed C V W eval D ↔ Viable W eval (complete D)) ∧
    ((∃ s, Risk.Backed W eval s ∧ Panel.Forces W eval D s) ↔
      ¬ Viable W eval (complete D)) := by
  have need (ok : Panel.Individual W eval D) : Viable W eval (complete D) := by
    by_contra bad
    obtain ⟨_, low, high⟩ := h.attack bad
    exact ok.reject low high
  have one (ok : Viable W eval (complete D)) : Panel.Individual W eval D :=
    (observers ok).answers.individual
  exact ⟨⟨need, one⟩,
    ⟨fun ok => need ok.individual, fun ok =>
      (informed (C := ℕ) (V := Bool) ok).select.joint⟩,
    ⟨fun ok => need ok.joint.individual, fun ok => (informed ok).select⟩,
    ⟨fun ok => need ok.answers.individual, observers⟩,
    ⟨fun ok => need ok.observers.answers.individual, informed⟩,
    ⟨fun ⟨_, low, high⟩ ok => (one ok).reject low high, h.attack⟩⟩

theorem FiniteQuotes.joint (h : FiniteQuotes D) :
    Panel.Joint W eval D ↔ Viable W eval (complete D) :=
  (h.criterion (C := ℕ) (V := Bool)).2.1

end Game

end Rati.LogicalInduction.Compact
