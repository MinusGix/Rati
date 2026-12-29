/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMoving

/-!
# A pair of securities sharing a permanent risk

Add a world where everything fails and a common claim paying one
in every original world. A reader receives one exact price, chosen
by a fixed daily schedule, and a signal about the price difference.
Every original discount is represented by the difference between
two prices in the enlarged market.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

def worlds (W : WorldStream World) : WorldStream (Option World) where
  atDay n := {w | ∀ v, w = some v → v ∈ W.atDay n}
  anti _ _ le _ hw v eq := W.anti le (hw v eq)

def pay (eval : World → Φ → ℚ) : Option World → Option Φ → ℚ
  | none, _ => 0
  | some _, none => 1
  | some w, some j => eval w j

theorem bottom_mem (W : WorldStream World) (n : ℕ) : none ∈ (worlds W).atDay n :=
  fun _ eq => by cases eq

theorem some_mem {n : ℕ} {w : World} : some w ∈ (worlds W).atDay n ↔ w ∈ W.atDay n :=
  ⟨fun h => h _ rfl, fun h _ eq => (Option.some.inj eq) ▸ h⟩

def answer (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ) (n : ℕ) (p : Option Φ → ℚ) :
    ℚ × σ :=
  (p (if pin n then some (claim n) else none), s n (p none - p (some (claim n))))

abbrev Rule (σ Φ : Type*) := (ℚ × σ) → Policy (Option Φ)

noncomputable def execute (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ)
    (r : Rule σ Φ) (P : Market (Option Φ) ℚ) : Trader (Option Φ) ℚ :=
  fun n => (r (answer s pin claim n (P n))).toTrader P n

def Protects (W : WorldStream World) (eval : World → Φ → ℚ)
    (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ) : Prop :=
  ∀ C : Set (Rule σ Φ), C.Countable → ∃ P : Market (Option Φ) ℚ, Reader.UnitPrices P ∧
    IsLogicalInductorStream (worlds W) (pay eval) ((fun r => execute s pin claim r P) '' C) P

def offset (pin : ℕ → Bool) (claim : ℕ → Φ) (n : ℕ) (p : Φ → ℚ) : ℚ :=
  if pin n then 1/8 * (1 - p (claim n)) else 0

def quote (pin : ℕ → Bool) (claim : ℕ → Φ) (n : ℕ) (p : Φ → ℚ) : Option Φ → ℚ
  | none => 1/2 + offset pin claim n p
  | some j => 1/2 + offset pin claim n p - 1/8 * (1 - p j)

def publish (pin : ℕ → Bool) (claim : ℕ → Φ) (P : Market Φ ℚ) : Market (Option Φ) ℚ :=
  fun i => quote pin claim i (P i)

def view (P : Market (Option Φ) ℚ) : Market Φ ℚ :=
  fun n j => 1 - (P n none - P n (some j))

theorem quote_answer (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ) (n : ℕ) (p : Φ → ℚ) :
    answer s pin claim n (quote pin claim n p) =
      (1/2, Moving.scale s (fun _ => 1/8) n (1 - p (claim n))) := by
  unfold answer
  split <;> simp [quote, offset, *, Moving.scale]

end Rati.LogicalInduction.Universal.Effective.Spread
