/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameReplay

/-!
# Transferring protection under replay

Only finitely many orders are matched at each date. Each trader
therefore has a different cost bound, covering an initial period
of arbitrary but finite price discrepancies.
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

theorem preserve (tail : ∀ n ≥ i,
    |Universal.value (Q n) (T n) - Universal.value (P n) (T n)| ≤
      (1 / 2 : ℚ) ^ (n + 1)) (safe : ¬ ExploitsStream W eval Q T) :
    ¬ ExploitsStream W eval P T := by
  let g (n) := |Universal.value (Q n) (T n) - Universal.value (P n) (T n)|
  have cost : Universal.FiniteCost g :=
    Universal.half_cost.of_eventually_le (fun _ => abs_nonneg _) ⟨i, tail⟩
  obtain ⟨M, bound⟩ := cost.2
  intro bad
  apply safe
  refine Universal.Effective.Reader.exploits_of_gap (M := M) bad fun n w _ => ?_
  rw [worldProfit, worldProfit, ← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) (bound (n + 1))
  intro j _
  rw [dayProfit, dayProfit, Universal.profit_value, Universal.profit_value,
    sub_sub_sub_cancel_left]
  exact le_abs_self _

theorem transfer (picks : Picks D pick) (link : CanReplay D E f)
    (act : ∀ k, IsCausal (f k)) (inside : Panel.Fits E Q)
    (safe : Protects W eval (simulate pick f) Q) :
    Panel.Fits D (actual pick f Q) ∧ Protects W eval f (actual pick f Q) := by
  let P := actual pick f Q
  have ok (n) : P n ∈ D n ∧ Matches (Q n) (P n) (board f n (tape pick f Q n)) := by
    unfold P
    rw [price]
    exact picks _ _ _ (link n _ (inside n) _)
  refine ⟨fun n => (ok n).1, protects_iff.mpr fun i =>
    preserve (i := i) (Q := Q) ?_ (protects_iff.mp safe i)⟩
  intro n le
  rw [same pick f Q (act i) n]
  exact (ok n).2 ⟨i, Nat.lt_succ_of_le le⟩

theorem protect (viable : Viable W eval E) (act : ∀ k, IsCausal (f k))
    (link : CanReplay D E f) : ∃ P, Panel.Fits D P ∧ Protects W eval f P := by
  obtain ⟨pick, picks⟩ := picker D
  obtain ⟨Q, fit, safe⟩ := viable.causal (simulate pick f) (simulate_causal pick f act)
  exact ⟨_, transfer picks link act fit safe⟩

end Replay

end Game

end Rati.LogicalInduction.Compact
