/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameDefense

/-!
# A winning defense selects prices from the menus

The price on day n uses only the book carried over from day n−1.
This gives protection against arbitrary countable causal families
and a finite-read selector for families presented by finite reads.
No finiteness of the menus is needed in this direction.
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

open Barrier (weight pool account share book)

variable {r : Rule Φ}

noncomputable section

def beginAt (r : Rule Φ) (m : ℕ) (c : ℚ) (Q : Market Φ ℚ) (i : ℕ) :=
  if i = m then r m (c, 0) else Q i

def respond (r : Rule Φ) (m : ℕ) (c : ℚ) (Q : Market Φ ℚ) : Barrier.Rule Φ :=
  fun n _ a => if m ≤ n then r (n + 1) (carry c n a) else beginAt r m c Q (n + 1)

def path (W : WorldStream World) (eval : World → Φ → ℚ)
    (r : Rule Φ) (m : ℕ) (c : ℚ) (Q : Market Φ ℚ) (f : Family Φ) :=
  Barrier.path W eval (delay m f) (beginAt r m c Q 0) (respond r m c Q)

theorem run (live : ∀ n, (W.atDay n).Nonempty)
    (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (cover : Panel.Fits D Q) (defense : Defense W eval D r)
    (cp : 0 < c) (ok : ¬ Wins W eval D m (c, 0)) (causal : ∀ k, IsCausal (f k)) :
    let P := path W eval r m c Q f
    Panel.Fits D P ∧ Protects W eval f P := by
  intro P
  have acts (k) : IsCausal (delay m f k) := by
    unfold delay
    split
    · exact fun _ _ _ _ => rfl
    exact causal _
  have step (n) : P (n + 1) = respond r m c Q n (P n) (Barrier.pool W eval (delay m f) P n) :=
    Barrier.next_row W eval (delay m f) (beginAt r m c Q 0) (respond r m c Q) acts n
  have before (n) (hn : n ≤ m) : P n = beginAt r m c Q n := by
    cases n with
    | zero => rfl
    | succ n => rw [step, respond, ite_eq_right (Nat.not_le_of_gt hn)]
  have start : P m = r m (c, 0) := by rw [before _ le_rfl, beginAt, ite_eq_left rfl]
  have good : ∀ n ≥ m, Holds W eval D (delay m f) P c n := by
    apply holds live defense cp ok start
    intro n late
    rw [step n, respond, ite_eq_left late]
  refine ⟨fun n => ?_, protect cap cp good⟩
  rcases lt_or_ge n m with early | late
  · rw [before n early.le, beginAt, ite_eq_right early.ne]
    exact cover n
  exact (good n late).1

theorem Viable.choose (ok : Viable W eval D) {e : (C → V) → Family Φ}
    (causal : ∀ u k, IsCausal (e u k)) (seen : Barrier.Visible e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Panel.Fits D (P u)) ∧ ∀ u, Protects W eval (e u) (P u) := by
  obtain ⟨filled, cap, m, c, cp, safe⟩ := ok
  choose Q fit using filled
  by_cases live : ∀ n, (W.atDay n).Nonempty
  case neg =>
    obtain ⟨P, inside, all⟩ := (Panel.stopped (D := D) (eval := eval) live).mpr
      ⟨fun n => ⟨Q n, fit n⟩, cap⟩
    exact ⟨fun _ => P, fun _ => Reads.const _, fun _ => inside,
      fun _ => protects_iff.mpr fun _ => all _ trivial⟩
  obtain ⟨r, defense⟩ := exists_defense W eval D
  have works (u) := run live cap (Q := Q) fit defense cp safe (causal u)
  have visible : Barrier.Visible (fun u => delay m (e u)) := by
    intro k P n
    by_cases early : k < m
    · simp only [delay, ite_eq_left early]
      exact Reads.const _
    simp only [delay, ite_eq_right early]
    exact seen _ P n
  refine ⟨fun u => path W eval r m c Q (e u), fun n => ?_,
    fun u => (works u).1, fun u => (works u).2⟩
  exact (Barrier.reads W eval (beginAt r m c Q 0) (respond r m c Q) visible n).map fun H => H n

theorem Viable.select (ok : Viable W eval D) :
    Panel.Selects C V W eval D := by
  intro e visible
  exact ok.choose (e := fun u k => (e u k).toTrader) (fun u k => (e u k).isCausal)
    fun k P n => (visible k n P).map fun book => book.toPortfolio P

end

end Game

end Rati.LogicalInduction.Compact
