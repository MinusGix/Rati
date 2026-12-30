/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDaily
import Rati.LogicalInduction.UniversalSlippage
import Rati.LogicalInduction.CompactRiskComplete

/-!
# Finite portfolio tests for a whole row of prices

Each date can constrain its entire quote vector jointly. No product,
closedness, finiteness or convexity of the allowed set is assumed.
A test compares a finite panel of unit-spread portfolios to a reference
row, with simultaneous compliance required within that panel.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

/-- The test is one-sided because a portfolio and its negative may
both be requested. In particular, all multiples of a constant-payoff
portfolio are legal tests. -/
def Test (s : Set World) (eval : World → Φ → ℚ) (r : Φ → ℚ)
    (A : Set (Φ → ℚ)) (a : ℚ) :=
  ∀ F : Finset (Portfolio Φ ℚ), ∃ p ∈ A, ∀ q ∈ F,
    Spread s eval q 1 → value r q - value p q ≤ a

def Budget (W : WorldStream World) (eval : World → Φ → ℚ)
    (Q : Market Φ ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ ∃ m e, FiniteCost e ∧
    ∀ n ≥ m, Test (W.atDay n) eval (Q n) (D n) (e n)

def Fits (D : ℕ → Set (Φ → ℚ)) (P : Market Φ ℚ) := ∀ n, P n ∈ D n

def Forces (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (q : ExprStrategy Φ ℚ) :=
  ∀ B : ℚ, ∃ N : ℕ, ∀ P : Market Φ ℚ, Fits D P →
    ∃ n < N, ∃ w ∈ W.atDay n, B < worldProfit P eval (q.toTrader P) w n

def Individual (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ q, Risk.Backed W eval q → ∃ P, Fits D P ∧ ¬ ExploitsStream W eval P (q.toTrader P)

def Joint (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ e : ℕ → Policy Φ, ∃ P, Fits D P ∧ Protects W eval (fun k => (e k).toTrader) P

def Selects (C V : Type*) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ e : (C → V) → ℕ → Policy Φ, Uniform.Described e →
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Fits D (P u)) ∧ ∀ u, Protects W eval (fun k => (e u k).toTrader) (P u)

def Bounded (s : Set World) (eval : World → Φ → ℚ) :=
  ∀ j, ∃ K, ∀ w ∈ s, |eval w j| ≤ K

theorem Test.mono (h : Test s eval r A a) (le : a ≤ b) : Test s eval r A b := by
  intro F
  obtain ⟨p, ok, pass⟩ := h F
  exact ⟨p, ok, fun q hq wide => (pass q hq wide).trans le⟩

theorem Test.of_within (fit : p ∈ A) (near : Within s eval r p a) : Test s eval r A a := by
  refine fun _ => ⟨p, fit, fun q _ wide => (le_abs_self _).trans ?_⟩
  simpa using near q 1 zero_le_one wide

theorem Budget.of_close (fit : Fits D P) (near : Close W eval Q P) :
    Budget W eval Q D := by
  obtain ⟨m, e, cost, ok⟩ := near
  exact ⟨fun n => ⟨P n, fit n⟩, m, e, cost, fun n hn => Test.of_within (fit n) (ok n hn)⟩

end Panel

end Rati.LogicalInduction.Compact
