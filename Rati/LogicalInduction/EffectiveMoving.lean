/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSignal
import Rati.LogicalInduction.EffectiveReaderFresh

/-!
# Day-dependent observations and changing payoff ranges

A safe window permits one dense answer on a common interval after
removing a left piece whose size has finite total cost over the dates.
Each date may have a different signal and a different dense answer.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive Reader

variable {σ Φ World : Type*} {s : ℕ → ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}

def Windows (s : ℕ → ℚ → σ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∃ a : ℕ → ℚ, FiniteCost a ∧
    ∀ n, ∃ b, Signal.DenseAnswer (s n) (a n) c b

noncomputable def execute (s : ℕ → ℚ → σ) (claim : ℕ → Φ)
    (r : σ → Policy Φ) (P : Market Φ ℚ) : Trader Φ ℚ :=
  fun n => (r (s n (1 - P n (claim n)))).toTrader P n

def Protects (W : WorldStream World) (eval : World → Φ → ℚ)
    (s : ℕ → ℚ → σ) (claim : ℕ → Φ) : Prop :=
  ∀ C : Set (σ → Policy Φ), C.Countable → ∃ P : Market Φ ℚ, UnitPrices P ∧
    IsLogicalInductorStream W eval ((fun r => execute s claim r P) '' C) P

/-- The observed outcome can still lose exactly this much on each date. -/
structure Width (W : WorldStream World) (eval : World → Φ → ℚ)
    (claim : ℕ → Φ) (u : ℕ → ℚ) : Prop where
  pos : ∀ n, 0 < u n
  le : ∀ n, u n ≤ 1
  bound : ∀ n, ∀ w ∈ W.atDay n, 1 - u n ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1
  bottom : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 1 - u n

def scale (s : ℕ → ℚ → σ) (u : ℕ → ℚ) (n : ℕ) (x : ℚ) := s n (u n * x)

end Rati.LogicalInduction.Universal.Effective.Moving
