/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameGuards
import Rati.LogicalInduction.CompactGameObservers

/-!
# A price game relative to named observations

Replay only checks cash discrepancies on the submitted orders.
Consequently the positive result admits arbitrary discontinuities
and unrestricted use of history subject to this single condition.
The negative result on countable languages needs just one funded
trader, using finitely many exact entries at every history.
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

open Filter

variable {I X : Type*} {A : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)}

namespace Reports

variable {R : Reports Φ I X} {S : Finset (Fact Φ I X)} {x : Fact Φ I X}

def Joint (R : Reports Φ I X) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ f : Family Φ, (∀ k, IsCausal (f k)) → (∀ k, Controlled R.view (f k)) →
    ∃ P, Panel.Fits D P ∧ Protects W eval f P

def Selects (R : Reports Φ I X) (C V : Type*) (W : WorldStream World)
    (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  ∀ e : (C → V) → Family Φ, (∀ u k, IsCausal (e u k)) →
    (∀ u k, Controlled R.view (e u k)) → Replay.Described e →
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Panel.Fits D (P u)) ∧ ∀ u, Protects W eval (e u) (P u)

theorem replay (ok : ∀ k, Controlled R.view (f k)) : Replay.CanReplay D (R.rows D) f := by
  intro n p fit H
  obtain ⟨v, lim, inside⟩ := closure_iff.mp fit
  have step : ∀ᶠ r in v, Replay.Matches p r (Replay.board f n H) := by
    have holds : ∀ᶠ r in v, ∀ k ∈ (univ : Finset (Fin (n + 1))),
        |Universal.value p (Replay.board f n H k r) -
          Universal.value r (Replay.board f n H k r)| ≤ (1 / 2 : ℚ) ^ (n + 1) :=
      (eventually_all_finset _).mpr fun k _ => ok k.val n H p v lim _ (by positivity)
    exact holds.mono fun r h k => h k (mem_univ _)
  exact (inside.and step).exists

theorem select (ok : Viable W eval (R.rows D)) : R.Selects C V W eval D :=
  fun _ act control seen => Replay.select ok act seen fun u => replay (control u)

theorem joint (ok : Viable W eval (R.rows D)) : R.Joint W eval D :=
  fun _ act control => Replay.protect ok act (replay control)

theorem Selects.joint [Nonempty (C → V)] (ok : R.Selects C V W eval D) : R.Joint W eval D := by
  intro f act control
  obtain ⟨u⟩ := ‹Nonempty (C → V)›
  obtain ⟨P, _, fit, safe⟩ := ok (fun _ => f) (fun _ => act) (fun _ => control)
    (fun _ _ _ => Reads.const _)
  exact ⟨P u, fit u, safe u⟩

theorem Joint.answers (ok : R.Joint W eval D) : Answers R.view W eval D := by
  intro z legal _
  obtain ⟨P, fit, safe⟩ := ok (fun _ => z) (fun _ => legal.causal) (fun _ => legal.control)
  exact ⟨P, fit, protects_iff.mp safe 0⟩

theorem policy (R : Reports Φ I X) (s : Adaptive.Policy Φ) : Controlled R.view s.toTrader := by
  intro n H p v lim
  change CloseCost p v (Replay.request s.toTrader n H)
  rw [policy_order]
  exact lim.2.order H n _

theorem Selects.adaptive (ok : R.Selects C V W eval D) : Panel.Selects C V W eval D :=
  fun e d => ok (fun u k => (e u k).toTrader) (fun _ _ => Adaptive.Policy.isCausal _)
    (fun _ _ => policy _ _) (described d)

variable [Countable Φ]

theorem attack (bad : ¬ Viable W eval (R.rows D)) :
    ∃ z, Legal R.view z ∧ Funded W eval z ∧ Defeats W eval D z := by
  obtain ⟨z, legal, low, high⟩ := attack_of_pick
    (Eventually.of_forall fun i => R.can_pick (D i)) bad
  exact ⟨z, legal, low, fun P fit => high P (fun i => R.include_rows (fit i))⟩

theorem answers_iff : Answers R.view W eval D ↔ Viable W eval (R.rows D) := by
  refine ⟨fun ok => ?_, fun ok => (joint ok).answers⟩
  by_contra bad
  obtain ⟨z, legal, low, high⟩ := attack bad
  exact ok.reject legal low high

theorem joint_iff : R.Joint W eval D ↔ Viable W eval (R.rows D) :=
  ⟨fun ok => answers_iff.mp ok.answers, joint⟩

theorem selects_iff [Nonempty (C → V)] :
    R.Selects C V W eval D ↔ Viable W eval (R.rows D) :=
  ⟨fun ok => joint_iff.mp ok.joint, select⟩

theorem defeat_iff :
    (∃ z, Legal R.view z ∧ Funded W eval z ∧ Defeats W eval D z) ↔
    ¬ Viable W eval (R.rows D) :=
  ⟨fun ⟨_, legal, low, high⟩ ok => (answers_iff.mpr ok).reject legal low high, attack⟩

end Reports

end Game

end Rati.LogicalInduction.Compact
