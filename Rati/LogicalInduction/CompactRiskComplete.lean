/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskCriterion

/-!
# Removing liveness and boundedness assumptions

If the stream stops, any fixed trader makes only finitely many
relevant trades. With each claim bounded, their marks are uniformly
bounded as well. A claim unbounded below on day zero gives an
obstruction even on a stream that stops the next day.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}


open Uniform (Selects)

variable {C V : Type*}

def Priceable (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  BoundedLoss W eval ∧ (∀ n j, (D n j).Nonempty) ∧
    ((∀ n, (W.atDay n).Nonempty) → Precise W eval D ∧ Affordable W eval D)

theorem finite_safe (bounded : ∀ j, ∃ K : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ K)
    (stops : ¬ ∀ n, (W.atDay n).Nonempty) (P : Market Φ ℚ) (T : Trader Φ ℚ) :
    ¬ ExploitsStream W eval P T := by
  obtain ⟨m, empty⟩ := not_forall.mp stops
  have late (n) (hn : m ≤ n) (w) (hw : w ∈ W.atDay n) : False :=
    empty ⟨w, W.anti hn hw⟩
  obtain ⟨M, _, bound⟩ := Reader.close_of_tail (P := P) (Q := P) (T' := T)
    (T := fun _ => 0) bounded Moving.mesh_cost
      ⟨m, fun n hn w hw => (late n hn w hw).elim⟩
  intro win
  obtain ⟨n, w, hw, high⟩ := win.2 M
  exact high.not_ge (by simpa [worldProfit, dayProfit] using
    (le_abs_self _).trans (bound n w hw))

theorem Priceable.select (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (face : (∀ n, (W.atDay n).Nonempty) → Face W eval)
    (renew : Renews W eval D) (ok : Priceable W eval D) :
    Selects C V W eval D := by
  obtain ⟨bounded, filled, tail⟩ := ok
  by_cases live : ∀ n, (W.atDay n).Nonempty
  · exact Admissible.select_of_renewal ⟨top, bounded, live⟩ (face live) renew ⟨filled, tail live⟩
  have cap (j : Φ) : ∃ K : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ K := by
    obtain ⟨b, hb⟩ := bounded j
    exact ⟨max 1 b, fun w hw => abs_le.mpr
      ⟨by linarith only [hb w hw, le_max_right (1 : ℚ) b], (top w hw j).trans (le_max_left ..)⟩⟩
  choose P fit using filled
  exact fun _ _ => ⟨fun _ => P, fun _ => Reads.const _, fun _ => fit,
    fun _ => protects_iff.mpr fun _ => finite_safe cap live P _⟩

/-- The failure direction needs no convergence or risk recovery. -/
theorem not_priceable (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (bad : ¬ Priceable W eval D) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q := by
  by_cases bounded : BoundedLoss W eval
  · by_cases filled : ∀ n j, (D n j).Nonempty
    · have live : ∀ n, (W.atDay n).Nonempty :=
        of_not_not (fun stops => bad ⟨bounded, filled, fun h => (stops h).elim⟩)
      exact obstruction ⟨top, bounded, live⟩
        (fun ok => bad ⟨bounded, filled, fun _ => ok.2⟩)
    let idle : ExprStrategy Φ ℚ := ⟨fun _ => ⟨[]⟩, fun _ => Nat.zero_le _⟩
    refine ⟨idle, ?_, fun _ => ⟨0, fun P fit => (filled (fun n j => ⟨P n j, fit n j⟩)).elim⟩⟩
    intro P n w _
    simp [worldProfit, dayProfit, idle, ExprStrategy.toTrader, DayStrategy.toPortfolio]
  exact unbounded_forces top bounded

/-- One test for individual safety, joint safety, finite-observation
selection and the opposite outcome with one funded trader. -/
def Classifies (C V : Type*) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Φ → Set ℚ) (test : Prop) :=
    (Individual W eval D ↔ test) ∧
    (Joint W eval D ↔ test) ∧
    (Selects C V W eval D ↔ test) ∧
    ((∃ q, Backed W eval q ∧ Forces W eval D q) ↔ ¬ test)

theorem classify [Nonempty (C → V)] {test : Prop}
    (rule : test → Selects C V W eval D)
    (counter : ¬ test → ∃ q, Backed W eval q ∧ Forces W eval D q) :
    Classifies C V W eval D test := by
  have single (ok : Individual W eval D) (q) (fund : Backed W eval q)
      (force : Forces W eval D q) : False := by
    obtain ⟨P, fit, safe⟩ := ok q fund
    exact safe (force.wins fund fit)
  have necessary (ok : Individual W eval D) : test := by
    by_contra bad
    obtain ⟨q, fund, force⟩ := counter bad
    exact single ok q fund force
  exact ⟨⟨necessary, fun ok => (joint (rule ok)).individual⟩,
    ⟨fun ok => necessary ok.individual, fun ok => joint (rule ok)⟩,
    ⟨fun ok => necessary (joint ok).individual, rule⟩,
    ⟨fun ⟨q, fund, force⟩ ok => single (joint (rule ok)).individual q fund force,
      counter⟩⟩

/-- A simultaneous reference value and recovery of some fixed share
of capital on eligible positions suffice. Neither condition asks every
claim to settle, even approximately. -/
theorem complete_of_renewal (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (face : (∀ n, (W.atDay n).Nonempty) → Face W eval)
    (renew : Renews W eval D) [Nonempty (C → V)] :
    Classifies C V W eval D (Priceable W eval D) :=
  classify (Priceable.select top face renew) (not_priceable top)

/-- No decision date, no rate and no shared survivor are needed. -/
theorem complete_of_fades (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (fade : Fades W eval) [Nonempty (C → V)] :
    Classifies C V W eval D (Priceable W eval D) :=
  complete_of_renewal top fade.face fade.renews

/-- Complete classification with only an upper bound and eventual
confirmation. In particular the possible absence of surviving worlds
requires no convention about a limiting truth assignment. -/
theorem complete (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (done : ∀ j, ∃ n, ∀ w ∈ W.atDay n, eval w j = 1) [Nonempty (C → V)] :
    (Individual W eval D ↔ Priceable W eval D) ∧
    (Joint W eval D ↔ Priceable W eval D) ∧
    (Selects C V W eval D ↔ Priceable W eval D) ∧
    ((∃ q, Backed W eval q ∧ Forces W eval D q) ↔ ¬ Priceable W eval D) :=
  complete_of_fades top (fades_of_final done)

end Risk

end Rati.LogicalInduction.Compact
